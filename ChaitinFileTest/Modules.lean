import Lean
import Chaitin.Cli

/-!
# Every module belongs to a library

Like Mathlib's `mk_all --check`: every `.lean` file that git tracks must be a module that some
library or executable of `lakefile.toml` builds, so that no file sits in the tree unbuilt. It reads
`lakefile.toml` while it is built (the library `ChaitinModules` depends on it): the roots and
globs of each `[[lean_lib]]` (the root is the library's name when it has no `roots`) and the root
of each `[[lean_exe]]`, and closes them under the `import`s of the files. A glob `X.+` takes the
modules below `X`, and `X.*` also `X`. The list of files comes from `git ls-files`, so a new file
is seen when this module is next built: in CI, or after `lakefile.toml` changes.
-/

namespace Chaitin.ModulesTests

open Lean

/-- The quoted strings of `s`. -/
def quoted (s : String) : List String :=
  let parts := s.splitOn "\""
  (List.range (parts.length / 2)).map fun i => parts[2 * i + 1]!

/-- The value of the list `key = [...]` of a block of `lakefile.toml`, if any. -/
def listOf (block key : String) : Option (List String) := do
  let rest ← (block.splitOn s!"\n{key} = [")[1]?
  return quoted ((rest.splitOn "]").headD "")

/-- The string `key = "..."` of a block of `lakefile.toml`, if any. -/
def stringOf (block key : String) : Option String := do
  let rest ← (block.splitOn s!"\n{key} = \"")[1]?
  (rest.splitOn "\"").head?

/-- The roots and the globs of the libraries and executables of `lakefile.toml`. -/
def targets (toml : String) : List String × List String := Id.run do
  let text := "\n".intercalate ((toml.splitOn "\n").filter (!·.trimAscii.toString.startsWith "#"))
  let mut roots := []
  let mut globs := []
  for b in text.splitOn "[[" do
    let block := "\n" ++ b
    if b.startsWith "lean_lib]]" then
      let some name := stringOf block "name" | continue
      roots := roots ++ (listOf block "roots").getD [name]
      globs := globs ++ (listOf block "globs").getD []
    else if b.startsWith "lean_exe]]" then
      if let some r := stringOf block "root" then roots := roots ++ [r]
  return (roots, globs)

/-- Whether the module `m` matches the glob `g`. -/
def globMatches (g m : String) : Bool :=
  if let some p := g.dropSuffix? ".+" then m.startsWith (p.toString ++ ".")
  else if let some p := g.dropSuffix? ".*" then
    m == p.toString || m.startsWith (p.toString ++ ".")
  else m == g

/-- The modules that the header of a file imports. -/
def importsOf (src : String) : List String := Id.run do
  let mut out := []
  for l in src.splitOn "\n" do
    let ws := (l.splitOn " ").filter (· ≠ "")
    match ws with
    | [] => continue
    | w :: _ =>
      if w.startsWith "--" || w == "module" || w == "prelude" then continue
      let ws := ws.dropWhile (["public", "meta", "private"].contains ·)
      match ws with
      | "import" :: m :: _ => out := out ++ [m]
      | _ => break
  return out

-- The header ends at the first line that is neither an import nor a comment.
#guard importsOf
    "module\n\npublic import A.B\nmeta import C\n-- x\nimport D\n/-! doc\nimport E -/" ==
  ["A.B", "C", "D"]
#guard globMatches "ChaitinTest.+" "ChaitinTest.U2.Cli" &&
  !globMatches "ChaitinTest.+" "ChaitinTest" && globMatches "A.*" "A"
#guard targets ("[[lean_lib]]\nname = \"A\"\n# roots = [\"Z\"]\n[[lean_lib]]\nname = \"B\"\n" ++
    "roots = [\"B.X\",\n  \"B.Y\"]\nglobs = [\"B.+\"]\n" ++
    "[[lean_exe]]\nname = \"e\"\nroot = \"Main\"\n") ==
  (["A", "B.X", "B.Y", "Main"], ["B.+"])

/-- The module of a path `A/B.lean`. -/
def moduleOf (path : String) : String :=
  ".".intercalate ((path.dropSuffix? ".lean").map (·.toString) |>.getD path |>.splitOn "/")

open Elab Command in
run_cmd do
  let root ← Chaitin.Cli.repoRoot (← getFileName)
  let out ← IO.Process.output { cmd := "git", args := #["ls-files", "*.lean"], cwd := root }
  unless out.exitCode == 0 do throwError "git ls-files failed: {out.stderr}"
  let files := (out.stdout.splitOn "\n").filter (· ≠ "")
  let mods := files.map moduleOf
  let (roots, globs) := targets (← IO.FS.readFile (root / "lakefile.toml"))
  unless roots.contains "Chaitin" && roots.contains "Main" && globs.contains "ChaitinTest.+" do
    throwError "lakefile.toml: cannot read the roots {roots} and globs {globs}"
  let mut seen : Std.HashSet String := {}
  let mut todo := roots ++ mods.filter fun m => globs.any (globMatches · m)
  while true do
    match todo with
    | [] => break
    | m :: rest =>
      todo := rest
      if seen.contains m then continue
      seen := seen.insert m
      let f := root / (System.mkFilePath (m.splitOn ".") |>.addExtension "lean")
      if mods.contains m then todo := importsOf (← IO.FS.readFile f) ++ todo
  let lost := mods.filter (!seen.contains ·)
  unless lost.isEmpty do
    throwError "modules that no library or executable of lakefile.toml builds: {lost}"
  unless mods.length > 100 do throwError "only {mods.length} modules"

end Chaitin.ModulesTests
