import Chaitin.U2.PotentialSound
import Chaitin.U2.JobsSound
import Chaitin.U2.Digits
import Chaitin.U2.DataBoundSound

/-!
# Certified bounds on Ω_U2

Every word of at most `r` bits. Depths 20 to 36 use the plain bounds (`omega2_bounds`), with
the full weight of each open prefix in the upper bound, and are checked by the kernel
(`decide +kernel`); so is `omega2_bounds_28_dead`, with the check for unreachable `%`. Depths 44 to 52 use the check for unreachable `%` and the potential bound on
open text (`omega2_bounds_pot`) and `native_decide`; the deeper certificates are in
`Chaitin/Deep/`. Run `lake exe omega u2-bounds r` (or `u2-bounds-plain r`) for the numbers. Ω_U2 starts with 3 zeros (`%` alone has 4 bits), so
the significant bits are the fixed bits after them.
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

/-- Every word of at most 28 bits, with the check for unreachable `%`, checked by the kernel. At
this depth the check removes nothing, so the bounds are those of `omega2_bounds_28`. -/
theorem omega2_bounds_28_dead :
    (16845386 : ℝ≥0∞) / 2 ^ 28 ≤ Ω_U2 ∧ Ω_U2 ≤ 16845813 / 2 ^ 28 :=
  omega2_bounds_dead 1000 28 16845386 16845813 (by decide +kernel)

/-- Every word of at most 44 bits, with the check for unreachable `%` and the potential. Fixes
32 bits (29 significant): `0.00010000000100001010011101110000`. -/
theorem omega2_bounds_44 :
    (1103982166984 : ℝ≥0∞) / 2 ^ 44 ≤ Ω_U2 ∧ Ω_U2 ≤ 1103982170053 / 2 ^ 44 :=
  omega2_bounds_pot 1000 44 1103982166984 1103982170053 (by native_decide)

/-- Every word of at most 48 bits, with the check for unreachable `%` and the potential. Fixes
35 bits (32 significant): `0.00010000000100001010011101110000111`. -/
theorem omega2_bounds_48 :
    (17663714715079 : ℝ≥0∞) / 2 ^ 48 ≤ Ω_U2 ∧ Ω_U2 ≤ 17663714720694 / 2 ^ 48 :=
  omega2_bounds_pot 1000 48 17663714715079 17663714720694 (by native_decide)

/-- Every word of at most 52 bits, with the check for unreachable `%` and the potential. Fixes
36 bits (33 significant): `0.000100000001000010100111011100001111`. -/
theorem omega2_bounds_52 :
    (282619435499950 : ℝ≥0∞) / 2 ^ 52 ≤ Ω_U2 ∧ Ω_U2 ≤ 282619435525988 / 2 ^ 52 :=
  omega2_bounds_pot 1000 52 282619435499950 282619435525988 (by native_decide)

/-- Text of at most 52 bits as in `omega2_bounds_52`, with the data walked to 56 bits (a data
margin of 4). Fixes 38 bits (35 significant): `0.00010000000100001010011101110000111110`. -/
theorem omega2_bounds_52_k4 :
    (4521910968344537 : ℝ≥0∞) / 2 ^ (52 + 4) ≤ Ω_U2 ∧
      Ω_U2 ≤ 4521910968415346 / 2 ^ (52 + 4) :=
  omega2_bounds_potK 1000 52 4 4521910968344537 4521910968415346 (by native_decide)

/-- Every word of at most 28 bits, with the check for unreachable `%`, the potential and the
data-mode bounds (`omega2_bounds_potB`). Fixes 24 bits (21 significant):
`0.000100000001000010100111`. -/
theorem omega2_bounds_28_b :
    (16845427 : ℝ≥0∞) / 2 ^ (28 + 0) ≤ Ω_U2 ∧ Ω_U2 ≤ 16845432 / 2 ^ (28 + 0) :=
  omega2_bounds_potB 1000 28 0 16845427 16845432 (by native_decide)

/-- Every word of at most 44 bits, with the check for unreachable `%`, the potential and the
data-mode bounds (`omega2_bounds_potB`). Fixes 35 bits (32 significant), as many as
`omega2_bounds_48`: `0.00010000000100001010011101110000111`. -/
theorem omega2_bounds_44_b :
    (1103982169677 : ℝ≥0∞) / 2 ^ (44 + 0) ≤ Ω_U2 ∧ Ω_U2 ≤ 1103982170051 / 2 ^ (44 + 0) :=
  omega2_bounds_potB 1000 44 0 1103982169677 1103982170051 (by native_decide)

/-! The fixed bits as theorems about `Ω2pre`, the first bits of Ω_U2 (`Ω2pre_of_bounds`). -/

open Chaitin.Random in
/-- The 20 bits fixed by `omega2_bounds_36`, a kernel-checked certificate. -/
theorem omega2_pre_20 : Ω2pre 20 = numeral 20 0b00010000000100001010 :=
  Ω2pre_of_bounds (by decide) omega2_bounds_36 (by decide) (by decide)

open Chaitin.Random in
/-- The 38 bits fixed by `omega2_bounds_52_k4`. -/
theorem omega2_pre_38 : Ω2pre 38 = numeral 38 0b00010000000100001010011101110000111110 :=
  Ω2pre_of_bounds (by decide) omega2_bounds_52_k4 (by decide) (by decide)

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
info: 'Chaitin.U2.deadFrom_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms deadFrom_sound

/--
info: 'Chaitin.U2.omega2_bounds_dead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega2_bounds_dead

/--
info: 'Chaitin.U2.tailOf_le_pot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms tailOf_le_pot

/--
info: 'Chaitin.U2.omega2_bounds_pot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega2_bounds_pot

/--
info: 'Chaitin.U2.omega2_bounds_potK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega2_bounds_potK

/--
info: 'Chaitin.U2.omega2_bounds_jobs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega2_bounds_jobs

/--
info: 'Chaitin.U2.omega2_bounds_52_k4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_52_k4._native.native_decide.ax_1_1]
-/
#guard_msgs in #print axioms omega2_bounds_52_k4

/--
info: 'Chaitin.U2.dataBound_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms dataBound_sound

/--
info: 'Chaitin.U2.tailOf_mem_dataBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms tailOf_mem_dataBound

/--
info: 'Chaitin.U2.omega2_bounds_potB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega2_bounds_potB

/--
info: 'Chaitin.U2.omega2_bounds_44_b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_44_b._native.native_decide.ax_1_1]
-/
#guard_msgs in #print axioms omega2_bounds_44_b

/--
info: 'Chaitin.U2.Ω2pre_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Ω2pre_of_bounds

/--
info: 'Chaitin.U2.omega2_pre_20' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega2_pre_20

/--
info: 'Chaitin.U2.omega2_bounds_28_dead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega2_bounds_28_dead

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

/--
info: 'Chaitin.U2.omega2_bounds_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_44._native.native_decide.ax_1_1]
-/
#guard_msgs in #print axioms omega2_bounds_44

/--
info: 'Chaitin.U2.omega2_bounds_48' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_48._native.native_decide.ax_1_1]
-/
#guard_msgs in #print axioms omega2_bounds_48

end Chaitin.U2
