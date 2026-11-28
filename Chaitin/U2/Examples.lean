import Chaitin.U2.Bounds

/-!
# Certified bounds on Ω_U2

Plain bounds from `omega2_bounds`: every word of at most `r` bits, with the full weight of each
open prefix in the upper bound. Depths 20 to 36 are checked by the kernel (`decide +kernel`);
44 to 52 by `native_decide`. The 56- and 60-bit certificates are in `Chaitin/Deep/`. Run
`lake exe omega u2-bounds r` for the numbers. Ω_U2 starts with 3 zeros (`%` alone has 4 bits),
so the significant bits are the fixed bits after them.
-/

open scoped ENNReal

namespace Chaitin.U2

set_option maxRecDepth 100000

/-- Every word of at most 20 bits. Fixes 13 bits (10 significant): `0.0001000000010`. -/
theorem omega2_bounds_20 :
    (65800 : ℝ≥0∞) / 2 ^ 20 ≤ Ω_U2 ∧ Ω_U2 ≤ 65858 / 2 ^ 20 :=
  omega2_bounds 100 20 65800 65858 (by decide +kernel)

/-- Every word of at most 28 bits. Fixes 19 bits (16 significant): `0.0001000000010000101`. -/
theorem omega2_bounds_28 :
    (16845386 : ℝ≥0∞) / 2 ^ 28 ≤ Ω_U2 ∧ Ω_U2 ≤ 16845813 / 2 ^ 28 :=
  omega2_bounds 100 28 16845386 16845813 (by decide +kernel)

/-- Every word of at most 36 bits. Fixes 20 bits (17 significant):
`0.00010000000100001010`. -/
theorem omega2_bounds_36 :
    (4312430100 : ℝ≥0∞) / 2 ^ 36 ≤ Ω_U2 ∧ Ω_U2 ≤ 4312433510 / 2 ^ 36 :=
  omega2_bounds 100 36 4312430100 4312433510 (by decide +kernel)

/-- Every word of at most 44 bits. Fixes 28 bits (25 significant):
`0.0001000000010000101001110111`. -/
theorem omega2_bounds_44 :
    (1103982166984 : ℝ≥0∞) / 2 ^ 44 ≤ Ω_U2 ∧ Ω_U2 ≤ 1103982199914 / 2 ^ 44 :=
  omega2_bounds 1000 44 1103982166984 1103982199914 (by native_decide)

/-- Every word of at most 48 bits. Fixes 30 bits (27 significant):
`0.000100000001000010100111011100`. -/
theorem omega2_bounds_48 :
    (17663714715079 : ℝ≥0∞) / 2 ^ 48 ≤ Ω_U2 ∧ Ω_U2 ≤ 17663714854419 / 2 ^ 48 :=
  omega2_bounds 1000 48 17663714715079 17663714854419 (by native_decide)

/-- Every word of at most 52 bits. Fixes 31 bits (28 significant):
`0.0001000000010000101001110111000`. -/
theorem omega2_bounds_52 :
    (282619435499950 : ℝ≥0∞) / 2 ^ 52 ≤ Ω_U2 ∧ Ω_U2 ≤ 282619436335135 / 2 ^ 52 :=
  omega2_bounds 1000 52 282619435499950 282619436335135 (by native_decide)

/-! The axioms: the soundness theorems use only the standard ones, the kernel-checked
certificates add none, and each `native_decide` certificate adds the one its call introduces. -/

/--
info: 'Chaitin.U2.halts_prefixFree' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms halts_prefixFree

/--
info: 'Chaitin.U2.omega2_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega2_bounds

/--
info: 'Chaitin.U2.omega2_bounds_36' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega2_bounds_36

/--
info: 'Chaitin.U2.omega2_bounds_52' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_52._native.native_decide.ax_1_1]
-/
#guard_msgs in #print axioms omega2_bounds_52

end Chaitin.U2
