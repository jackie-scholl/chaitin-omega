import Chaitin.U2.Bounds

/-!
# The 56-bit certificate for Ω_U2

In the non-default target `ChaitinDeep`, with the check for unreachable `%` but not the
potential, so open text counts at full weight and makes up most of the gap. It fixes fewer bits
than `omega2_bounds_52` (42 bits, with the combined explorer).
-/

open scoped ENNReal

namespace Chaitin.U2

/-- Every word of at most 56 bits, with the check for unreachable `%`. Fixes 31 bits (28
significant): `0.0001000000010000101001110111000`. -/
theorem omega2_bounds_56 :
    (4521910968356973 : ℝ≥0∞) / 2 ^ 56 ≤ Ω_U2 ∧ Ω_U2 ≤ 4521910969422345 / 2 ^ 56 :=
  omega2_bounds_dead 1000 56 4521910968356973 4521910969422345 (by native_decide)

/--
info: 'Chaitin.U2.omega2_bounds_56' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_56._native.native_decide.ax_1_1]
-/
#guard_msgs in #print axioms omega2_bounds_56

end Chaitin.U2
