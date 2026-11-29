import Chaitin.U2.BestSound

/-!
# Certificates and tests of the combined explorer

The thresholds are in units of `2^{-R} / potD = 2^{-(R+32)}`: `E = 2^(R + 32 - t)` stops a text
prefix whose open mass is below `2^{-t}` (`omega u2-best R t td`); with both thresholds `0` every
word of at most `R` bits is walked.
-/

open scoped ENNReal

namespace Chaitin.U2

/-- Depth at most 44, text stopping below `2^{-44}` and data below `2^{-48}`. -/
theorem omega2_bounds_best_44 :
    (1103982169995 : ℝ≥0∞) / 2 ^ 44 ≤ Ω_U2 ∧ Ω_U2 ≤ (1103982170030 : ℝ≥0∞) / 2 ^ 44 :=
  omega2_bounds_best 1000 44 (2 ^ 32) (2 ^ 28) _ _ (by native_decide)

/-- The same without the lower bound on open text: the same upper bound, a lower one below. -/
theorem omega2_bounds_best0_44 :
    (1103982169677 : ℝ≥0∞) / 2 ^ 44 ≤ Ω_U2 ∧ Ω_U2 ≤ (1103982170030 : ℝ≥0∞) / 2 ^ 44 :=
  omega2_bounds_best0 1000 44 (2 ^ 32) (2 ^ 28) _ _ (by native_decide)

/-- The bounds of `u2BoundsBest 1000 48 (2 ^ 34) (2 ^ 28)` from 5 jobs, split at the root and
below `!`. -/
theorem omega2_bounds_best_48_jobs :
    (17663714719924 : ℝ≥0∞) / 2 ^ 48 ≤ Ω_U2 ∧ Ω_U2 ≤ (17663714720475 : ℝ≥0∞) / 2 ^ 48 :=
  omega2_bounds_jobsBest (t := u2JobsFromBest 1000 (2 ^ 34) (2 ^ 28) 48 [[], [12]] 0) rfl
    (by native_decide) (by native_decide)

example : u2BoundsBest 1000 48 (2 ^ 34) (2 ^ 28) = (17663714719924, 17663714720475) := by
  native_decide

/-- The same jobs without the lower bound on open text. -/
theorem omega2_bounds_best0_48_jobs :
    (17663714714839 : ℝ≥0∞) / 2 ^ 48 ≤ Ω_U2 ∧ Ω_U2 ≤ (17663714720475 : ℝ≥0∞) / 2 ^ 48 :=
  omega2_bounds_jobsBest0 (t := u2JobsFromBest0 1000 (2 ^ 34) (2 ^ 28) 48 [[], [12]] 0) rfl
    (by native_decide) (by native_decide)

/-! Without the lower potential the combined explorer is `u2TallyBest0`; the cached default is
`exploreTB` with `potLo` (`u2TallyBest_eq`), which leaves the upper bound as it is. -/

example (fuel R E Ed : Nat) :
    u2TallyBest0 fuel R E Ed = u2TallyBestWith textCheck u2Charger u2Pot (fun _ => 0) fuel R E Ed :=
  rfl

example (fuel R E Ed : Nat) :
    u2TallyBest fuel R E Ed = u2TallyBestWith textCheck u2Charger u2Pot potLo fuel R E Ed :=
  u2TallyBest_eq fuel R E Ed

example : u2BoundsBest 1000 36 0 0 = (4312430349, 4312430353) ∧
    u2BoundsBest0 1000 36 0 0 = (4312430314, 4312430353) := by native_decide

/-- Every word of at most 36 bits. -/
theorem omega2_bounds_best_36 :
    (4312430349 : ℝ≥0∞) / 2 ^ 36 ≤ Ω_U2 ∧ Ω_U2 ≤ (4312430353 : ℝ≥0∞) / 2 ^ 36 :=
  omega2_bounds_best 1000 36 0 0 _ _ (by native_decide)

/-- info: 'Chaitin.U2.omega2_bounds_best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms omega2_bounds_best

/--
info: 'Chaitin.U2.omega2_bounds_best_with' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega2_bounds_best_with

/--
info: 'Chaitin.U2.omega2_bounds_jobsBest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega2_bounds_jobsBest

/--
info: 'Chaitin.U2.omega2_bounds_best0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega2_bounds_best0

/--
info: 'Chaitin.U2.omega2_bounds_jobsBest0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega2_bounds_jobsBest0

/--
info: 'Chaitin.U2.exploreTBC_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms exploreTBC_eq

/--
info: 'Chaitin.U2.chargeData_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms chargeData_sound

/--
info: 'Chaitin.U2.omega2_bounds_best_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_best_44._native.native_decide.ax_1_1]
-/
#guard_msgs in #print axioms omega2_bounds_best_44

end Chaitin.U2
