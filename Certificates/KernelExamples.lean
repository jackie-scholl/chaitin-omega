module

public import Chaitin.U2.ExploreSound
public import Chaitin.U2.LitTables
public import Chaitin.U2.LitTablesData

/-!
# Kernel-checked bounds on Ω_U2

Every word of at most `r` bits, with the plain bounds (`Ω_U2_bounds_plain`): the full weight of
each open prefix in the upper bound, checked by the kernel (`decide +kernel`); so is
`Ω_U2_bounds_plain_28_dead`, with the check for unreachable `%`. `Ω_U2_bounds_kernel_36` adds the
parts of the combined explorer that the kernel can run (`Ω_U2_bounds_kernel`): the text check, the
dead check without `aDead` and the potential, whose table is the literal `potTablePacked`, checked
by the kernel to be a super-solution. Ω_U2 starts with 3 zeros (`%` alone has 4 bits), so the
significant bits are the fixed bits after them.
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

set_option maxRecDepth 100000

/-- Every word of at most 20 bits. Fixes 13 bits (10 significant): `0.0001000000010`. -/
theorem Ω_U2_bounds_plain_20 :
    (65800 : ℝ≥0∞) / 2 ^ 20 ≤ Ω_U2 ∧ Ω_U2 ≤ 65858 / 2 ^ 20 :=
  Ω_U2_bounds_plain 100 20 65800 65858 (by decide +kernel)

/-- Every word of at most 28 bits. Fixes 19 bits (16 significant): `0.0001000000010000101`. -/
theorem Ω_U2_bounds_plain_28 :
    (16845386 : ℝ≥0∞) / 2 ^ 28 ≤ Ω_U2 ∧ Ω_U2 ≤ 16845813 / 2 ^ 28 :=
  Ω_U2_bounds_plain 100 28 16845386 16845813 (by decide +kernel)

/-- Every word of at most 36 bits. Fixes 20 bits (17 significant):
`0.00010000000100001010`. -/
theorem Ω_U2_bounds_plain_36 :
    (4312430100 : ℝ≥0∞) / 2 ^ 36 ≤ Ω_U2 ∧ Ω_U2 ≤ 4312433510 / 2 ^ 36 :=
  Ω_U2_bounds_plain 100 36 4312430100 4312433510 (by decide +kernel)

/-- Every word of at most 28 bits, with the check for unreachable `%`, checked by the kernel. At
this depth the check removes nothing, so the bounds are those of `Ω_U2_bounds_plain_28`. -/
theorem Ω_U2_bounds_plain_28_dead :
    (16845386 : ℝ≥0∞) / 2 ^ 28 ≤ Ω_U2 ∧ Ω_U2 ≤ 16845813 / 2 ^ 28 :=
  Ω_U2_bounds_plain_dead 1000 28 16845386 16845813 (by decide +kernel)

/-- Every word of at most 36 bits with the parts of the combined explorer that the kernel can
run: the bounds of the plain explorer below, and the potential above. Fixes 27 bits (24
significant): `0.000100000001000010100111011`. -/
theorem Ω_U2_bounds_kernel_36 :
    (4312430100 : ℝ≥0∞) / 2 ^ 36 ≤ Ω_U2 ∧ Ω_U2 ≤ 4312430354 / 2 ^ 36 :=
  Ω_U2_bounds_kernel potTablePacked (by decide +kernel) 1000 36 0 0 _ _ (by decide +kernel)

/-! The kernel-checked certificates add no axioms. -/

/--
info: 'Chaitin.U2.Ω_U2_bounds_plain_20' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_plain_20

/--
info: 'Chaitin.U2.Ω_U2_bounds_plain_28' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_plain_28

/--
info: 'Chaitin.U2.Ω_U2_bounds_plain_28_dead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_plain_28_dead

/--
info: 'Chaitin.U2.Ω_U2_bounds_plain_36' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_plain_36

/--
info: 'Chaitin.U2.Ω_U2_bounds_kernel_36' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_kernel_36

end Chaitin.U2
