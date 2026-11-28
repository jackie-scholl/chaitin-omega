import Chaitin.U2.Bounds

/-!
# The 68-bit certificate for Ω_U2

In the non-default target `ChaitinDeep`, with the check for unreachable `%`.
-/

open scoped ENNReal

namespace Chaitin.U2

/-- Every word of at most 68 bits, with the check for unreachable `%`. Fixes 42 bits (39
significant): `0.000100000001000010100111011100001111101001`. -/
theorem omega2_bounds_68 :
    (18521747326599182355 : ℝ≥0∞) / 2 ^ 68 ≤ Ω_U2 ∧ Ω_U2 ≤ 18521747326633518565 / 2 ^ 68 :=
  omega2_bounds_dead 1000 68 18521747326599182355 18521747326633518565 (by native_decide)

/--
info: 'Chaitin.U2.omega2_bounds_68' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_68._native.native_decide.ax_1_1]
-/
#guard_msgs in #print axioms omega2_bounds_68

end Chaitin.U2
