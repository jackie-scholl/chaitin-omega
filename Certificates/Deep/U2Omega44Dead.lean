module

public import Chaitin.U2.ExploreSound

/-!
# The 44-bit certificate for Ω_U2 with the check for unreachable `%`, checked by the kernel

In the non-default target `ChaitinDeep`. The kernel evaluates `deadFrom`; the potential, whose
table it does not evaluate in reasonable time, is not used. One bit more than
`Ω_U2_bounds_plain_44`, and this certificate adds no axiom.
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

set_option maxRecDepth 100000

/-- Every word of at most 44 bits, with the check for unreachable `%`. Fixes 29 bits (26
significant): `0.00010000000100001010011101110`. -/
theorem Ω_U2_bounds_plain_44_dead :
    (1103982166984 : ℝ≥0∞) / 2 ^ 44 ≤ Ω_U2 ∧ Ω_U2 ≤ 1103982197781 / 2 ^ 44 :=
  Ω_U2_bounds_plain_dead 1000 44 1103982166984 1103982197781 (by decide +kernel)

/--
info: 'Chaitin.U2.Ω_U2_bounds_plain_44_dead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_plain_44_dead

end Chaitin.U2
