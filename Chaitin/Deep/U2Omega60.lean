import Chaitin.U2.Bounds

/-!
# The 60-bit certificate for Ω_U2

In the non-default target `ChaitinDeep`, with the check for unreachable `%`.
-/

open scoped ENNReal

namespace Chaitin.U2

/-- Every word of at most 60 bits, with the check for unreachable `%`. Fixes 37 bits (34
significant): `0.0001000000010000101001110111000011111`. -/
theorem omega2_bounds_60 :
    (72350575494225995 : ℝ≥0∞) / 2 ^ 60 ≤ Ω_U2 ∧ Ω_U2 ≤ 72350575497274291 / 2 ^ 60 :=
  omega2_bounds_dead 1000 60 72350575494225995 72350575497274291 (by native_decide)

/--
info: 'Chaitin.U2.omega2_bounds_60' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_60._native.native_decide.ax_1_1]
-/
#guard_msgs in #print axioms omega2_bounds_60

end Chaitin.U2
