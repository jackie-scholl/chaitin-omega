import Chaitin.U2.BestSound
import Chaitin.U2.Digits
import Chaitin.U2.Frontier
import Chaitin.U2.Paper

/-!
# The bounds of `omega u2-run 60`

The call of the proved bounds function `u2JobsFrom` that `omega u2-run 60` prints
(`docs/runs/u2-run-60.txt`), as a theorem with its bounds, and the 49 bits it fixes. Its interval
lies inside the final interval of §6, `Ω^84_U2(lb) ≤ Ω_U2 ≤ Ω^85_U2(ub)` (`paperLower`,
`paperUpper`); `Certificates.Examples` proves that interval from shallower certificates.
-/

open scoped ENNReal

namespace Chaitin.U2

/-- The call that `omega u2-run 60` prints, with its bounds at depth 60. Fixes 49 bits
(46 significant):
`0.0001000000010000101001110111000011111010010110111`. -/
theorem Ω_U2_bounds_run_60 :
    (72350575494543739 : ℝ≥0∞) / 2 ^ 60 ≤ Ω_U2 ∧ Ω_U2 ≤ 72350575494545356 / 2 ^ 60 :=
  Ω_U2_bounds_jobs
    (t := u2JobsFrom 1000 (u2Thresh 60 60) (u2Thresh 60 0) 60 (u2ChunkSplits 1000 60 60 0 32) 0) rfl
    (by native_decide) (by native_decide)

/-- The 49 bits fixed by `Ω_U2_bounds_run_60`. -/
theorem Ω_U2_pre_49 :
    binPrefix Ω_U2 49 = numeral 49 0b0001000000010000101001110111000011111010010110111 :=
  binPrefix_Ω_U2_of_bounds (by decide) Ω_U2_bounds_run_60 (by decide) (by decide)

/--
info: 'Chaitin.U2.Ω_U2_bounds_run_60' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Ω_U2_bounds_run_60._native.native_decide.ax_1_1,
 Ω_U2_bounds_run_60._native.native_decide.ax_1_2]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_run_60

end Chaitin.U2
