import Lean
import Chaitin.Cli
import Chaitin.U2.Asm

/-!
# The example programs assemble

Every `.u2a` file in `examples/u2/` must assemble (`Chaitin.U2.Asm.assemble`). The four examples
there also have their text and length in bits pinned (derived by hand from their sources), and
halt on their data. The library `ChaitinExamples` depends on `examples/`, so a change to an example
reruns this check.
-/

namespace Chaitin.U2.ExamplesTests

open Lean Chaitin.U2 Chaitin.U2.Asm

/-- The pinned examples: file, text, bits. -/
def pinned : List (String × String × Nat) := [
  ("until-one.u2a", "!a=a,0,a%", 39),
  ("equal-bits.u2a", "!a!b&c,101=a,b,c!a%", 78),
  ("count.u2a", "&a,11&b,110&c,11=d,a,b+d,1=d,d,c%", 132),
  ("sum.u2a", "&a,0&b,0&c,100&d,1000=b,100,d+b,1+a,b=a,a,c%", 176)]

run_cmd do
  let dir := (← Chaitin.Cli.repoRoot (← getFileName)) / "examples" / "u2"
  let files := (← dir.readDir).filter (·.path.extension == some "u2a")
  unless files.size ≥ pinned.length do throwError "only {files.size} examples in {dir}"
  for f in files do
    match assemble (← IO.FS.readFile f.path) with
    | .error e => throwError "{f.fileName}:{e.message}"
    | .ok a =>
      if let some (_, t, b) := pinned.find? (·.1 == f.fileName) then
        unless Text.toString a.text == t && a.bits == b do
          throwError "{f.fileName}: text {Text.toString a.text}, {a.bits} bits; expected {t}, {b}"
        unless haltsWithin 100 a.word do throwError "{f.fileName} does not halt within 100 steps"
  for (n, _) in pinned do
    unless files.any (·.fileName == n) do throwError "no example {n}"

end Chaitin.U2.ExamplesTests
