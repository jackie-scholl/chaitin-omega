import Chaitin.U2.BestSound
import Chaitin.U2.Digits
import Chaitin.U2.Frontier
import Chaitin.U2.Paper

/-!
# The bounds of `omega u2-run 60`, and the final interval of §6 of Calude & Dinneen (2007)

The call of the proved bounds function `u2JobsFrom` that `omega u2-run 60` prints
(`docs/runs/u2-run-60.txt`), as a theorem with its bounds, and the 49 bits it fixes. Its interval
lies inside the final interval of §6, `Ω^84_U2(lb) ≤ Ω_U2 ≤ Ω^85_U2(ub)` (`paperLower`,
`paperUpper`), so it proves the paper's lower bound (`paper_lower_bound`) and both bounds
(`paper_bounds`).
-/

open scoped ENNReal

namespace Chaitin.U2

/-- The call that `omega u2-run 60` prints, with its bounds at depth 60. Fixes 49 bits
(46 significant):
`0.0001000000010000101001110111000011111010010110111`. -/
theorem Ω_U2_bounds_run_60 :
    (72350575494543672 : ℝ≥0∞) / 2 ^ 60 ≤ Ω_U2 ∧ Ω_U2 ≤ 72350575494545356 / 2 ^ 60 :=
  Ω_U2_bounds_jobs
    (t := u2JobsFrom 1000 (u2Thresh 60 60) (u2Thresh 60 0) 60 (u2ChunkSplits 1000 60 60 0 32) 0) rfl
    (by native_decide) (by native_decide)

/-- The 49 bits fixed by `Ω_U2_bounds_run_60`. -/
theorem Ω_U2_pre_49 :
    binPrefix Ω_U2 49 = numeral 49 0b0001000000010000101001110111000011111010010110111 :=
  binPrefix_Ω_U2_of_bounds (by decide) Ω_U2_bounds_run_60 (by decide) (by decide)

/-- **The lower bound of §6**: `Ω_U2` is at least the paper's `Ω^84_U2(lb)`. -/
theorem paper_lower_bound : binValue paperLower.toList ≤ Ω_U2.toReal := by
  have hq : binValue paperLower.toList = 1213841232796215342368656 / 2 ^ 84 := by decide +kernel
  have h : ((72350575494543672 : ℝ≥0∞) / 2 ^ 60).toReal ≤ Ω_U2.toReal :=
    ENNReal.toReal_mono Ω_U2_lt_one.ne_top Ω_U2_bounds_run_60.1
  refine le_trans ?_ h
  rw [hq, ENNReal.toReal_div]
  norm_num

/-- **The final interval of §6**: `Ω^84_U2(lb) ≤ Ω_U2 ≤ Ω^85_U2(ub)`. -/
theorem paper_bounds :
    binValue paperLower.toList ≤ Ω_U2.toReal ∧ Ω_U2.toReal ≤ binValue paperUpper.toList := by
  refine ⟨paper_lower_bound, ?_⟩
  have hq : binValue paperUpper.toList = 2427682465598577471340664 / 2 ^ 85 := by decide +kernel
  have h : Ω_U2.toReal ≤ ((72350575494545356 : ℝ≥0∞) / 2 ^ 60).toReal :=
    ENNReal.toReal_mono (ENNReal.div_ne_top (by simp) (by simp)) Ω_U2_bounds_run_60.2
  refine h.trans ?_
  rw [hq, ENNReal.toReal_div]
  norm_num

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
