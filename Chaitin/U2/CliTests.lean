import Chaitin.U2.Compare
import Chaitin.U2.BestSound

/-!
Tests of `omega`'s argument parser and of the certificate text of `u2-chunks-best`: the parsers
read back what the templates write, and the test certificate `Chaitin.U2.ChunksTest.B32T32D0`
(written by `omega u2-chunks-best 32 32 0 . 3 1000 Chaitin.U2.ChunksTest`, built by
`ChaitinTests`) is what the templates write now. Also the call that `omega u2-run 40` prints,
as a theorem.
-/

open scoped ENNReal

namespace Chaitin.U2.CliTests

open Chaitin.Cli Chaitin.U2.ChunkGen Chaitin.U2.Cli

/-! ### Arguments -/

def cmd (name : String) : Command :=
  (commands.find? (·.names.contains name)).getD ⟨[], [], "", fun _ => pure 1⟩

def parsed (name : String) (args : List String) : Option (List String) :=
  (parseArgs (cmd name) args).toOption.map (·.vals.toList)

#guard parsed "u2-run" ["76"] == some ["76", "76", "0", "1000", "300"]
#guard parsed "u2-run" ["76", "70", "4"] == some ["76", "70", "4", "1000", "300"]
#guard parsed "u2-run" ["76x"] == none
#guard parsed "u2-run" [] == none
#guard parsed "u2-run" ["1", "2", "3", "4", "5", "6"] == none
#guard parsed "bounds" ["48"] == some ["48", "48", "0", "1000"]
#guard parsed "u2-chunks-best" ["32", "32", "0", "."] ==
  some ["32", "32", "0", ".", "32", "1000", "Chaitin.U2.Chunks"]
#guard parsed "u2-chunks-best" ["32", "32", "0"] == none
#guard parsed "table" [] == some ["50", "10000"]

/-! ### Certificate text -/

#guard numsOf "a12 b3,4" == [12, 3, 4]
#guard numsOf "" == []

def mode : ChunkMode Tally := u2BestMode "Chaitin.U2.ChunksTest" 1000 32 32 0 3

#guard parseJobs mode (jobsFile mode [[], [3, 12]] #[(0, 5), (5, 7)]) ==
  some ([[], [3, 12]], #[(0, 5), (5, 7)])
#guard parseJobs mode (jobsFile mode [] #[(0, 1)]) == some ([], #[(0, 1)])
-- Other settings do not resume.
#guard parseJobs (u2BestMode "Chaitin.U2.ChunksTest" 1000 32 32 0 4)
  (jobsFile mode [[]] #[(0, 1)]) == none

def big : Tally := ⟨2 ^ 100, 2 ^ 90, 2 ^ 110, 2 ^ 120, 2 ^ 121, 12345678, 87654321⟩

#guard mode.read (sliceFile mode "C000" 0 3 10 20 big) == some (10, 20, big)
#guard (u2BestMode "Chaitin.U2.ChunksTest" 999 32 32 0 3).read
  (sliceFile mode "C000" 0 3 10 20 big) == none

-- Every generated line fits in 100 columns.
#guard ((sliceFile mode "C000" 0 3 10 20 big).splitOn "\n").all (·.length ≤ 100)
#guard ((mode.top (sliceNames 3) #[big, big, big] #[(0, 1), (1, 1), (2, 1)] 3).splitOn "\n").all
  (·.length ≤ 100)
#guard ((jobsFile mode ((List.range 200).map fun i => [i % 16, 15, 15, 15, 15, 15])
  ((Array.range 300).map fun i => (1000 * i, 1000))).splitOn "\n").all (·.length ≤ 100)

-- The test certificate is what the templates write from its frontier, cuts and slice values.
open Lean Elab Command in
run_cmd do
  let root := ((← getFileName) : System.FilePath).parent.bind (·.parent) |>.bind (·.parent)
    |>.getD "."
  let rd (p : System.FilePath) : CommandElabM String := IO.FS.readFile (root / p)
  let some (splits, cuts) := parseJobs mode (← rd (mode.dir / "Jobs.lean"))
    | throwError "cannot read the frontier of {mode.full}"
  let names := sliceNames cuts.size
  let mut vals : Array Tally := #[]
  for i in [0:cuts.size] do
    let some (a, n, v) := mode.read (← rd (mode.dir / s!"{names[i]!}.lean"))
      | throwError "cannot read slice {i} of {mode.full}"
    unless (a, n) == cuts[i]! do throwError "slice {i} of {mode.full} has other cuts"
    vals := vals.push v
  for (p, s) in certFiles mode splits cuts vals do
    unless (← rd p) == s do
      throwError "{p} differs from what `omega u2-chunks-best 32 32 0 . 3 1000 Chaitin.U2.ChunksTest` writes"

/-! ### `u2-compare` -/

section Compare

open Chaitin.U2.Compare

def cfg (s : String) : Option Compare.Config := (parseConfig s).toOption

#guard (cfg "default").isSome
#guard ((cfg "nolow").map (·.low)) == some false
#guard ((cfg "notext,tcap=4").map fun c => (c.text, c.tcap)) == some (false, 4)
#guard ((cfg "dbbudget=500,nodata").map fun c => (c.db.budget, c.data)) == some (500, false)
#guard ((cfg "t=70").map (·.t)) == some (some 70)
#guard (cfg "nolo").isNone
#guard (cfg "dcap=x").isNone
#guard (cfg "dcap=1=2").isNone
#guard allocate #[100, 100, 100, 100] 40 == #[10, 10, 10, 10]
#guard allocate #[1, 3, 100, 100] 40 == #[1, 3, 18, 18]
#guard allocate #[1, 2, 3] 40 == #[1, 2, 3]
#guard allocate #[50, 50, 50] 3 == #[2, 2, 2]

-- `default` is the job value of the certificates.
example : (u2Jobs (runSplits 36 100) 36).map (({} : Compare.Config).val 36) =
    (u2Jobs (runSplits 36 100) 36).map (u2JobVal 1000 (u2Thresh 36 36) (u2Thresh 36 0)) := by
  native_decide

end Compare

/-! ### `u2-run` -/

/-- The call that `omega u2-run 40` prints, with its bounds. -/
theorem omega2_bounds_run_40 :
    (68998885614 : ℝ≥0∞) / 2 ^ 40 ≤ Ω_U2 ∧ Ω_U2 ≤ 68998885642 / 2 ^ 40 :=
  omega2_bounds_jobs
    (t := u2JobsFrom 1000 (u2Thresh 40 40) (u2Thresh 40 0) 40 (runSplits 40 300) 0) rfl
    (by native_decide) (by native_decide)

end Chaitin.U2.CliTests
