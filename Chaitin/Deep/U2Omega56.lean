import Chaitin.U2.Bounds

/-!
# The 56-bit certificate for Ω_U2

In the non-default target `ChaitinDeep`. It fixes no more bits than 52: most of the gap is
complete programs that still read data after 56 bits.
-/

open scoped ENNReal

namespace Chaitin.U2

/-- Every word of at most 56 bits. Fixes 31 bits (28 significant):
`0.0001000000010000101001110111000`. -/
theorem omega2_bounds_56 :
    (4521910968356973 : ℝ≥0∞) / 2 ^ 56 ≤ Ω_U2 ∧ Ω_U2 ≤ 4521910978126276 / 2 ^ 56 :=
  omega2_bounds 1000 56 4521910968356973 4521910978126276 (by native_decide)

/--
info: 'Chaitin.U2.omega2_bounds_56' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_56._native.native_decide.ax_1_1]
-/
#guard_msgs in #print axioms omega2_bounds_56

end Chaitin.U2
