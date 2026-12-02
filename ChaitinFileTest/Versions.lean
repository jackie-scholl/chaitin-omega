import ChaitinFileTest.DocText

/-!
# The versions of Lean and Mathlib

The docs name no other Lean or Mathlib version than those of `lean-toolchain` and of the `rev` of
Mathlib in `lakefile.toml`, which `lake update` bumps. The recorded runs in `docs/runs/` keep the
versions they were run with, and `docs/HISTORY.md` those of its tags, so they are not read here.

The library `ChaitinVersions` depends on `README.md`, `docs/`, `lean-toolchain` and
`lakefile.toml`, so a change to one of them reruns this check.
-/

namespace Chaitin.VersionsTests

open Lean Chaitin.DocText

/-- The Lean version of `lean-toolchain` (`4.36.0` of `leanprover/lean4:v4.36.0`). -/
def toolchainVersion : MetaM String := do
  let s := (← readRel "lean-toolchain").trimAscii.toString
  let some v := (s.splitOn ":v")[1]? | throwError "lean-toolchain: {s}"
  return v

/-- The `rev` of the requirement `mathlib` in `lakefile.toml`. -/
def mathlibRev : MetaM String := do
  let toml ← readRel "lakefile.toml"
  let some req := (toml.splitOn "[[require]]").find? (has · "name = \"mathlib\"")
    | throwError "lakefile.toml: no mathlib"
  let some rest := (req.splitOn "rev = \"")[1]? | throwError "lakefile.toml: no rev for mathlib"
  return ((rest.splitOn "\"").headD "")

/-- `w` without the punctuation that may follow it in prose. -/
def trimWord (w : String) : String :=
  (w.toList.reverse.dropWhile (",.;:)`'\"".contains ·)).reverse |> String.ofList

/-- Whether `w` is a version number such as `4.36` or `4.36.0`. -/
def isVersion (w : String) : Bool :=
  w.length ≥ 3 && w.front.isDigit && w.contains '.' && w.all fun c => c.isDigit || c == '.'

/-- The versions that `s` gives Lean (`Lean 4.36`) and Mathlib (`Mathlib v4.36.0`). -/
def versionsIn (s : String) : List (String × String) :=
  let ws := words s
  (ws.zip (ws.drop 1)).filterMap fun (a, b) =>
    let b := trimWord b
    if a == "Lean" && isVersion b then some ("Lean", b)
    else if a == "Mathlib" && b.startsWith "v" && isVersion (b.drop 1).toString then
      some ("Mathlib", b)
    else none

/-- Fails if a doc names a Lean or Mathlib version other than the ones the build uses. -/
def checkVersions : MetaM Unit := do
  let lean ← toolchainVersion
  unless Lean.versionString == lean do
    throwError "lean-toolchain gives {lean}, but this is Lean {Lean.versionString}"
  let mathlib ← mathlibRev
  let short := ".".intercalate ((lean.splitOn ".").take 2)
  let mut bad := #[]
  for f in ["README.md", "docs/RESULTS.md", "docs/TRUST.md"] do
    for (what, v) in versionsIn (← readRel f) do
      let ok := if what == "Lean" then v == lean || v == short else v == mathlib
      unless ok do bad := bad.push s!"{f}: {what} {v}"
  unless bad.isEmpty do
    throwError "versions other than Lean {lean} and Mathlib {mathlib}:\n\
      {"\n".intercalate bad.toList}"

#eval checkVersions

#guard versionsIn "with Lean 4.35, and Mathlib v4.35.0." ==
  [("Lean", "4.35"), ("Mathlib", "v4.35.0")]
#guard versionsIn "the Lean 4 compiler" == []

end Chaitin.VersionsTests
