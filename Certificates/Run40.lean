import Chaitin.U2.BestSound
import Chaitin.U2.Frontier

/-!
# The bounds of `omega u2-run 40`

The call of the proved bounds function `u2JobsFrom` that `omega u2-run 40` prints, as a theorem
with its bounds: CI compares the run's output with `docs/runs/u2-run-40.txt`, and
`lake comparator` checks this statement.
-/

open scoped ENNReal

namespace Chaitin.U2

/-- The call that `omega u2-run 40` prints, with its bounds. -/
theorem Ω_U2_bounds_run_40 :
    (68998885624 : ℝ≥0∞) / 2 ^ 40 ≤ Ω_U2 ∧ Ω_U2 ≤ 68998885642 / 2 ^ 40 :=
  Ω_U2_bounds_jobs
    (t := u2JobsFrom 1000 (u2Thresh 40 40) (u2Thresh 40 0) 40 (u2ChunkSplits 1000 40 40 0 32) 0) rfl
    (by native_decide) (by native_decide)

/--
info: 'Chaitin.U2.Ω_U2_bounds_run_40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Ω_U2_bounds_run_40._native.native_decide.ax_1_1,
 Ω_U2_bounds_run_40._native.native_decide.ax_1_2]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_run_40

end Chaitin.U2
