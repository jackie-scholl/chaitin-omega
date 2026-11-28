import Chaitin.U2.Bounds

/-!
# The 64-bit certificate for Ω_U2

In the non-default target `ChaitinDeep`, with the check for unreachable `%`.
-/

open scoped ENNReal

namespace Chaitin.U2

/-- Every word of at most 64 bits, with the check for unreachable `%`. Fixes 39 bits (36
significant): `0.000100000001000010100111011100001111101`. -/
theorem omega2_bounds_64 :
    (1157609207911756409 : ℝ≥0∞) / 2 ^ 64 ≤ Ω_U2 ∧ Ω_U2 ≤ 1157609207923700372 / 2 ^ 64 :=
  omega2_bounds_dead 1000 64 1157609207911756409 1157609207923700372 (by native_decide)

/--
info: 'Chaitin.U2.omega2_bounds_64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_64._native.native_decide.ax_1_1]
-/
#guard_msgs in #print axioms omega2_bounds_64

end Chaitin.U2
