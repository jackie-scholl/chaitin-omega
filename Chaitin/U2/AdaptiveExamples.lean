import Chaitin.U2.AdaptiveSound

/-!
# Certificates and tests of the adaptive explorer

The thresholds are in units of `2^{-R} / potD = 2^{-(R+32)}`: `E = 2^(R + 32 - t)` stops a text
prefix whose open mass is below `2^{-t}` (`omega u2-adaptive R t td`).
-/

open scoped ENNReal

namespace Chaitin.U2

/-- Open mass below `2^{-44}` at depth at most 44: the bounds of `u2BoundsPot 1000 44`. -/
theorem omega2_bounds_adaptive_44 :
    (1103982166984 : ℝ≥0∞) / 2 ^ 44 ≤ Ω_U2 ∧ Ω_U2 ≤ (1103982170053 : ℝ≥0∞) / 2 ^ 44 :=
  omega2_bounds_adaptive 1000 44 (2 ^ 32) (2 ^ 32) _ _ (by native_decide)

/-- Text prefixes stop below `2^{-46}`, data prefixes below `2^{-48}`. -/
theorem omega2_bounds_adaptive_48 :
    (17663714713775 : ℝ≥0∞) / 2 ^ 48 ≤ Ω_U2 ∧ Ω_U2 ≤ (17663714720814 : ℝ≥0∞) / 2 ^ 48 :=
  omega2_bounds_adaptive 1000 48 (2 ^ 34) (2 ^ 32) _ _ (by native_decide)

/-- The same bounds from the adaptive values of 5 jobs, split at the root and below `!`. -/
theorem omega2_bounds_adaptive_48_jobs :
    (17663714713775 : ℝ≥0∞) / 2 ^ 48 ≤ Ω_U2 ∧ Ω_U2 ≤ (17663714720814 : ℝ≥0∞) / 2 ^ 48 :=
  omega2_bounds_jobsA (chargeFull_sound potD)
    (t := u2JobsFromA (chargeFull potD) 1000 (2 ^ 34) (2 ^ 32) 48 [[], [12]] 0) rfl
    (by native_decide) (by native_decide)

/-! With both thresholds `0` the adaptive explorer is `exploreTP` with no data margin
(`u2BoundsA_zero`, for every depth); checked here at 36 bits as well. -/

example : u2BoundsA 1000 36 0 0 = u2BoundsPotK 1000 36 0 := u2BoundsA_zero 1000 36

example : u2BoundsA 1000 36 0 0 = (4312430100, 4312430355) := by native_decide

example : u2BoundsPotK 1000 36 0 = (4312430100, 4312430355) := by native_decide

/-- info: 'Chaitin.U2.omega2_bounds_adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms omega2_bounds_adaptive

/--
info: 'Chaitin.U2.omega2_bounds_adaptive_with' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega2_bounds_adaptive_with

/-- info: 'Chaitin.U2.omega2_bounds_jobsA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms omega2_bounds_jobsA

/-- info: 'Chaitin.U2.u2BoundsA_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms u2BoundsA_zero

/--
info: 'Chaitin.U2.chargeDead_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms chargeDead_sound

/--
info: 'Chaitin.U2.omega2_bounds_adaptive_48' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_adaptive_48._native.native_decide.ax_1_1]
-/
#guard_msgs in #print axioms omega2_bounds_adaptive_48

end Chaitin.U2
