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
theorem omega2_bounds_44_thresh :
    (1103982169995 : ℝ≥0∞) / 2 ^ 44 ≤ Ω_U2 ∧ Ω_U2 ≤ (1103982170031 : ℝ≥0∞) / 2 ^ 44 :=
  omega2_bounds 1000 44 (2 ^ 32) (2 ^ 28) _ _ (by native_decide)

/-- The bounds of `u2Bounds 1000 48 (2 ^ 34) (2 ^ 28)` from 5 jobs, split at the root and
below `!`. -/
theorem omega2_bounds_48_jobs :
    (17663714719923 : ℝ≥0∞) / 2 ^ 48 ≤ Ω_U2 ∧ Ω_U2 ≤ (17663714720475 : ℝ≥0∞) / 2 ^ 48 :=
  omega2_bounds_jobs (t := u2JobsFrom 1000 (2 ^ 34) (2 ^ 28) 48 [[], [12]] 0) rfl
    (by native_decide) (by native_decide)

example : u2Bounds 1000 48 (2 ^ 34) (2 ^ 28) = (17663714719923, 17663714720475) := by
  native_decide

/-! The cached default gives the bounds of `exploreText` with `potLo`. -/

example : u2Tally 1000 36 (2 ^ 30) (2 ^ 28) =
    u2TallyWith u2Parts 1000 36 (2 ^ 30) (2 ^ 28) := by native_decide

example : u2Bounds 1000 36 0 0 = (4312430349, 4312430353) := by native_decide

/-- Every word of at most 36 bits. -/
theorem omega2_bounds_36 :
    (4312430349 : ℝ≥0∞) / 2 ^ 36 ≤ Ω_U2 ∧ Ω_U2 ≤ (4312430353 : ℝ≥0∞) / 2 ^ 36 :=
  omega2_bounds 1000 36 0 0 _ _ (by native_decide)

/-- info: 'Chaitin.U2.omega2_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms omega2_bounds

/--
info: 'Chaitin.U2.omega2_bounds_with' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms omega2_bounds_with

/--
info: 'Chaitin.U2.omega2_bounds_jobs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms omega2_bounds_jobs

/--
info: 'Chaitin.U2.walkText_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms walkText_bounds

/--
info: 'Chaitin.U2.exploreTextS_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exploreTextS_eq

/--
info: 'Chaitin.U2.omega2_bounds_44_thresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_44_thresh._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms omega2_bounds_44_thresh

/--
info: 'Chaitin.U2.omega2_bounds_48_jobs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_48_jobs._native.native_decide.ax_1_1,
 omega2_bounds_48_jobs._native.native_decide.ax_1_2]
-/
#guard_msgs in
#print axioms omega2_bounds_48_jobs

/--
info: 'Chaitin.U2.omega2_bounds_36' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_36._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms omega2_bounds_36

end Chaitin.U2
