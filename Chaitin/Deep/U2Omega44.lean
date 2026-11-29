import Chaitin.U2.Bounds

/-!
# The 44-bit certificate for Ω_U2, checked by the kernel

In the non-default target `ChaitinDeep`. The plain bounds (`omega2_bounds_plain`), without the check
for unreachable `%`, which the kernel does not evaluate; this certificate adds no axiom.
-/

open scoped ENNReal

namespace Chaitin.U2

set_option maxRecDepth 100000

/-- Every word of at most 44 bits. Fixes 28 bits (25 significant):
`0.0001000000010000101001110111`. -/
theorem omega2_bounds_plain_44 :
    (1103982166984 : ℝ≥0∞) / 2 ^ 44 ≤ Ω_U2 ∧ Ω_U2 ≤ 1103982199914 / 2 ^ 44 :=
  omega2_bounds_plain 100 44 1103982166984 1103982199914 (by decide +kernel)

/--
info: 'Chaitin.U2.omega2_bounds_plain_44' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega2_bounds_plain_44

end Chaitin.U2
