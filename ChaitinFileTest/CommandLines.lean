import ChaitinFileTest.DocText
import Main

/-!
# The command lines in the docs

Each command line of `omega` in `README.md`, `docs/` (but `docs/HISTORY.md`, whose commands are
those of its tags), the `# Command:` lines of the recorded runs and the comments and docstrings
of `Chaitin/` must fit the command table `omegaCommands` of `Main.lean`, from which `omega help`
prints the usage. A command line is a code span (or a line of a code block, without its `#`
comment) that starts with a command name, or has one after `omega`. Its arguments must be, in
order, those of the table: the parameter's name (bracketed, as `[t]` or `[t=R]`, only when it is
optional), a placeholder `<…>` or `{…}`, or a value (a number for a numeric parameter); an option
`--name value`, `--name=value` or `[--name …]` must be one of the command's. A `…` ends the
arguments checked. After `omega`, a command line with arguments gives every required one.

The library `ChaitinCommandLines` depends on `README.md`, `docs/` and the sources of `Chaitin/`,
so a change to one of them reruns this check.
-/

namespace Chaitin.CommandLineTests

open Lean Chaitin.DocText

/-- The words of a command line, with each bracketed group `[--cache DIR]` as one word. -/
def argWords (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur : Option String := none
  for w in words s do
    match cur with
    | some c =>
      if w.endsWith "]" then
        out := out.push (c ++ " " ++ w)
        cur := none
      else cur := some (c ++ " " ++ w)
    | none =>
      if w.startsWith "[" && !w.endsWith "]" then cur := some w else out := out.push w
  if let some c := cur then out := out.push c
  return out.toList

/-- Whether `w` looks like a command name of `omega`: `u2-` and letters and dashes. -/
def isCommandWord (w : String) : Bool :=
  w.startsWith "u2-" && w.length > 3 && (w.drop 3).all fun c => c.isLower || c == '-'

/-- The problems of the command line `line`, or `none` when it is not a command line. -/
def checkLine (cmds : List Chaitin.Cli.Command) (line : String) : Option String := do
  let ws := argWords line
  let (name, args, full) ← match ws.findIdx? (fun w => w == "omega" || w.endsWith "/omega") with
    | some i => match ws.drop (i + 1) with
      | n :: as => if n == "help" then none else some (n, as, true)
      | [] => none
    | none => match ws with
      | n :: as =>
        if isCommandWord n || cmds.any (·.names.contains n) then some (n, as, false) else none
      | [] => none
  let some c := cmds.find? (·.names.contains name) | return s!"unknown command {name}"
  let bad (msg : String) := some s!"{msg} (usage: {c.synopsis})"
  let mut pos := 0
  let mut open_ := false
  let mut flagValue := false
  for a in args do
    if flagValue then
      flagValue := false
      continue
    if a == "…" || a == "..." then
      open_ := true
      break
    let bracketed := a.startsWith "[" && a.endsWith "]"
    let inner := if bracketed then ((a.drop 1).dropEnd 1).toString else a
    if inner.startsWith "--" then
      let key := ((inner.drop 2).takeWhile fun ch => ch != '=' && ch != ' ').toString
      unless c.flags.any (·.name == key) do return (bad s!"no option --{key}").get!
      -- `--name value`: the next word is the value.
      flagValue := !bracketed && !inner.contains '='
      continue
    let some p := c.params[pos]? | return (bad s!"too many arguments at {a}").get!
    pos := pos + 1
    if bracketed then
      let (nm, d) := match inner.splitOn "=" with
        | [nm] => (nm, none)
        | nm :: d => (nm, some ("=".intercalate d))
        | [] => ("", none)
      unless nm == p.name && p.dflt.isSome && (d.isNone || d == p.dflt) do
        return (bad s!"{a} is not the optional argument {p.show}").get!
    else
      let ok := inner == p.name || inner.startsWith "<" || inner.startsWith "{" ||
        match p.kind with
        | .nat => inner.toNat?.isSome
        | .str => true
      unless ok do return (bad s!"{a} is not a value of {p.name}").get!
  -- A command line after `omega` gives every required argument; a mention such as
  -- `u2-chunks-best R t td` may name only the ones that matter.
  if full && !open_ && !args.isEmpty then
    if let some p := (c.params.drop pos).find? (·.dflt.isNone) then
      return (bad s!"no argument {p.name}").get!
  none

/-- The code spans of a Markdown text, and the lines of its code blocks without `#` comments. -/
def mdSpans (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut prose : Array String := #[]
  let mut inBlock := false
  for l in s.splitOn "\n" do
    if l.trimAscii.toString.startsWith "```" then
      inBlock := !inBlock
      prose := prose.push ""
    else if inBlock then
      out := out.push ((l.splitOn "#").headD "")
    else prose := prose.push l
  let parts := ("\n".intercalate prose.toList).splitOn "`"
  for i in [0:parts.length] do
    if i % 2 == 1 then out := out.push parts[i]!
  return out.toList

/-- The texts of the comments of a Lean file, `/- … -/` and `-- …`. Approximate: it does not skip
strings, which is enough for the sources here. -/
def leanComments (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  let blocks := s.splitOn "/-"
  for b in blocks.drop 1 do
    out := out.push ((b.splitOn "-/").headD "")
  for l in s.splitOn "\n" do
    if let some c := (l.splitOn "-- ")[1]? then out := out.push c
  return out.toList

/-- The code spans of the comments of a Lean file. -/
def leanSpans (s : String) : List String :=
  (leanComments s).flatMap fun c =>
    let parts := c.splitOn "`"
    (List.range parts.length).filterMap fun i => if i % 2 == 1 then parts[i]? else none

/-- The `.lean` files under `dir` (relative to the repository root). -/
partial def leanFiles (root dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for e in ← (root / dir).readDir do
    let rel := dir / e.fileName
    if ← e.path.isDir then out := out ++ (← leanFiles root rel)
    else if e.fileName.endsWith ".lean" then out := out.push rel
  return out

/-- Fails unless every command line of the docs fits the command table. -/
def checkCommandLines : MetaM Unit := do
  let root ← Cli.repoRoot (← getFileName)
  let cmds := omegaCommands
  let mut srcs : Array (String × List String) := #[]
  for f in ["README.md", "docs/RESULTS.md", "docs/TRUST.md"] do
    srcs := srcs.push (f, mdSpans (← readRel f))
  for e in ← (root / "docs" / "runs").readDir do
    let s ← IO.FS.readFile e.path
    let ls := (s.splitOn "\n").filterMap fun l =>
      (l.dropPrefix? "# Command: ").map fun r => ((r.toString.splitOn "  (").headD "")
    srcs := srcs.push (s!"docs/runs/{e.fileName}", ls)
  for f in (← leanFiles root "Chaitin").qsort (·.toString < ·.toString) do
    srcs := srcs.push (f.toString, leanSpans (← IO.FS.readFile (root / f)))
  let mut bad := #[]
  let mut nLines : Nat := 0
  for (f, spans) in srcs do
    for sp in spans do
      if let some e := checkLine cmds sp then bad := bad.push s!"{f}: `{flat sp}`: {e}"
      if (checkLine cmds sp).isNone && (argWords sp).length > 1 then nLines := nLines + 1
  unless bad.isEmpty do
    throwError "command lines that do not fit the table of omega:\n{"\n".intercalate bad.toList}"
  unless nLines > 20 do throwError "only {nLines} command lines found"

#eval checkCommandLines

-- The check rejects lines that do not fit the table.
#guard (checkLine omegaCommands "u2-study-time R [target]").isSome
#guard (checkLine omegaCommands "omega u2-run 40 --threads 4").isSome
#guard (checkLine omegaCommands "lake exe omega u2-table N").isSome
#guard (checkLine omegaCommands "omega u2-chunks-best 72 72 0 .").isSome
#guard (checkLine omegaCommands "omega u2-compare 76 default").isSome
#guard (checkLine omegaCommands "u2-run R [t] [td] [fuel] [slices]").isSome
#guard (checkLine omegaCommands "omega u2-nothing 4").isSome
#guard (checkLine omegaCommands "u2-run R [t] [td] [fuel] [--slices k] [--cache DIR] [--seconds S]")
  |>.isNone
#guard (checkLine omegaCommands "lake exe omega u2-chunks-best 72 --root .").isNone
#guard (checkLine omegaCommands "the explorer").isNone

end Chaitin.CommandLineTests
