module

public import Chaitin.U2.Digits
public import Chaitin.U2.LitTables
public import Chaitin.U2.LitTablesData

/-!
# Kernel-checked bounds on Ω_U2 with the potential

Every word of at most 36 bits with the parts of the combined explorer that the kernel can run
(`Ω_U2_bounds_kernel`): the text check, the dead check without `aDead` and the potential, whose
table is the literal `potTablePacked`, checked by the kernel to be a super-solution. The plain
kernel-checked certificates are in `Certificates.KernelPlain`. Ω_U2 starts with 3 zeros (`%`
alone has 4 bits), so the significant bits are the fixed bits after them.
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

set_option maxRecDepth 100000

/-- Every word of at most 36 bits with the parts of the combined explorer that the kernel can
run: the bounds of the plain explorer below, and the potential above. Fixes 27 bits (24
significant): `0.000100000001000010100111011`. -/
theorem Ω_U2_bounds_kernel_36 :
    (4312430100 : ℝ≥0∞) / 2 ^ 36 ≤ Ω_U2 ∧ Ω_U2 ≤ 4312430354 / 2 ^ 36 :=
  Ω_U2_bounds_kernel potTablePacked (by decide +kernel) 1000 36 0 0 _ _ (by decide +kernel)

/-- The 27 bits fixed by `Ω_U2_bounds_kernel_36`, a kernel-checked certificate. -/
theorem Ω_U2_pre_27 : binPrefix Ω_U2 27 = numeral 27 0b000100000001000010100111011 :=
  binPrefix_Ω_U2_of_bounds (by decide) Ω_U2_bounds_kernel_36 (by decide) (by decide)

/-! The kernel-checked certificates add no axioms. -/

/--
info: 'Chaitin.U2.Ω_U2_bounds_kernel_36' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_kernel_36

/--
info: 'Chaitin.U2.Ω_U2_pre_27' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ω_U2_pre_27

end Chaitin.U2
