import Chaitin.U2.BestSound
import Chaitin.U2.Digits
import Chaitin.U2.FixedBits
import Chaitin.U2.HaltsAt
import Chaitin.U2.Paper

/-!
# Certified bounds on Ω_U2

Every word of at most `r` bits. The certificates checked by the kernel are in
`Certificates.KernelPlain` (the plain ones, at depths 20 to 36) and `Certificates.KernelExamples`
(`Ω_U2_bounds_kernel_36`). `Ω_U2_bounds_28`, `Ω_U2_bounds_36` and the certificates
from 44 bits on use
the combined explorer with both thresholds `0`, so that every word of at most `R` bits is walked
(`Ω_U2_bounds`), and `native_decide`; the deeper certificates are in `Certificates/Deep/`, and
`omega u2-chunks-best` writes chunked ones (`ChaitinTest/Chunks/` holds a small one). Ω_U2
starts with 3 zeros (`%` alone has 4 bits), so the significant bits are the fixed bits after them.

`paper_upper_bound` proves the upper bound `Ω^85_U2(ub)` that ends §6 of Calude & Dinneen (2007)
(`paperUpper`), from `Ω_U2_bounds_56`, whose upper bound is below it, and `paper_lower_bound` the
lower bound `Ω^84_U2(lb)` (`paperLower`), from `Ω_U2_bounds_48`, whose lower bound is above it;
`paper_bounds` is both.
-/

open scoped ENNReal

namespace Chaitin.U2

set_option maxRecDepth 100000

/-- Every word of at most 28 bits with the combined explorer. Fixes 24 bits (21 significant):
`0.000100000001000010100111`. -/
theorem Ω_U2_bounds_28 :
    (16845431 : ℝ≥0∞) / 2 ^ 28 ≤ Ω_U2 ∧ Ω_U2 ≤ 16845432 / 2 ^ 28 :=
  Ω_U2_bounds 1000 28 0 0 _ _ (by native_decide)

/-- Every word of at most 36 bits with the combined explorer. Fixes 31 bits (28 significant):
`0.0001000000010000101001110111000`. -/
theorem Ω_U2_bounds_36 :
    (4312430351 : ℝ≥0∞) / 2 ^ 36 ≤ Ω_U2 ∧ Ω_U2 ≤ 4312430353 / 2 ^ 36 :=
  Ω_U2_bounds 1000 36 0 0 _ _ (by native_decide)

/-- Every word of at most 44 bits with the combined explorer. Fixes 40 bits (37 significant):
`0.0001000000010000101001110111000011111010`. -/
theorem Ω_U2_bounds_44 :
    (1103982170021 : ℝ≥0∞) / 2 ^ 44 ≤ Ω_U2 ∧ Ω_U2 ≤ 1103982170030 / 2 ^ 44 :=
  Ω_U2_bounds 1000 44 0 0 _ _ (by native_decide)

/-- Every word of at most 48 bits with the combined explorer. Fixes 40 bits (37 significant):
`0.0001000000010000101001110111000011111010`. -/
theorem Ω_U2_bounds_48 :
    (17663714720347 : ℝ≥0∞) / 2 ^ 48 ≤ Ω_U2 ∧ Ω_U2 ≤ 17663714720430 / 2 ^ 48 :=
  Ω_U2_bounds 1000 48 0 0 _ _ (by native_decide)

/-- Every word of at most 52 bits with the combined explorer. Fixes 42 bits (39 significant):
`0.000100000001000010100111011100001111101001`. -/
theorem Ω_U2_bounds_52 :
    (282619435525562 : ℝ≥0∞) / 2 ^ 52 ≤ Ω_U2 ∧ Ω_U2 ≤ 282619435525665 / 2 ^ 52 :=
  Ω_U2_bounds 1000 52 0 0 _ _ (by native_decide)

/-- Every word of at most 56 bits with the combined explorer. Fixes 45 bits (42 significant):
`0.000100000001000010100111011100001111101001011`. -/
theorem Ω_U2_bounds_56 :
    (4521910968409030 : ℝ≥0∞) / 2 ^ 56 ≤ Ω_U2 ∧ Ω_U2 ≤ 4521910968410062 / 2 ^ 56 :=
  Ω_U2_bounds 1000 56 0 0 _ _ (by native_decide)

/-- **The upper bound of §6**: `Ω_U2` is at most the paper's `Ω^85_U2(ub)`. -/
theorem paper_upper_bound : Ω_U2.toReal ≤ binValue paperUpper.toList := by
  have hq : binValue paperUpper.toList = 2427682465598577471340664 / 2 ^ 85 := by decide +kernel
  have h : Ω_U2.toReal ≤ ((4521910968410062 : ℝ≥0∞) / 2 ^ 56).toReal :=
    ENNReal.toReal_mono (ENNReal.div_ne_top (by simp) (by simp)) Ω_U2_bounds_56.2
  refine h.trans ?_
  rw [hq, ENNReal.toReal_div]
  norm_num

/-- **The lower bound of §6**: `Ω_U2` is at least the paper's `Ω^84_U2(lb)`. -/
theorem paper_lower_bound : binValue paperLower.toList ≤ Ω_U2.toReal := by
  have hq : binValue paperLower.toList = 1213841232796215342368656 / 2 ^ 84 := by decide +kernel
  have h : ((17663714720347 : ℝ≥0∞) / 2 ^ 48).toReal ≤ Ω_U2.toReal :=
    ENNReal.toReal_mono Ω_U2_lt_one.ne_top Ω_U2_bounds_48.1
  refine le_trans ?_ h
  rw [hq, ENNReal.toReal_div]
  norm_num

/-- **The final interval of §6**: `Ω^84_U2(lb) ≤ Ω_U2 ≤ Ω^85_U2(ub)`. -/
theorem paper_bounds :
    binValue paperLower.toList ≤ Ω_U2.toReal ∧ Ω_U2.toReal ≤ binValue paperUpper.toList :=
  ⟨paper_lower_bound, paper_upper_bound⟩

/-! The fixed bits as theorems about `binPrefix Ω_U2`, the first bits of Ω_U2
(`binPrefix_Ω_U2_of_bounds`); `Ω_U2_pre_27` is in `Certificates.KernelExamples`. -/

/-- The 44 bits fixed by `Ω_U2_bounds_56`. -/
theorem Ω_U2_pre_44 :
    binPrefix Ω_U2 44 = numeral 44 0b00010000000100001010011101110000111110100101 :=
  binPrefix_Ω_U2_of_bounds (by decide) Ω_U2_bounds_56 (by decide) (by decide)

/-- The first 40 bits of `Ω_U2` are the 40 that Calude & Dinneen (2007, §6) claim: the 40 bits
fixed by `Ω_U2_bounds_44`, the smallest certificate that fixes them. -/
theorem Ω_U2_pre_40 : binPrefix Ω_U2 40 = numeral 40 0b0001000000010000101001110111000011111010 :=
  binPrefix_Ω_U2_of_bounds (by decide) Ω_U2_bounds_44 (by decide) (by decide)

/-! Table 2 of Calude & Dinneen (2007) on `Halts` itself, checked by the kernel through
`haltsAt` (`Chaitin.U2.HaltsAt`): the number of halting words of every length up to 32 bits, and
the halting words of 20, 24 and 28 bits, exactly those that `haltingWordsU2` lists
(`ChaitinTest/U2/Basic.lean`). -/

/-- The number of halting words of each length from 0 to 32 bits, as Table 2 gives them. -/
theorem halts_table2_counts :
    (List.range 33).map (fun L => {w : Word | w.length = L ∧ Halts w}.ncard) =
      [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0, 4, 0, 0, 0, 10,
        72, 0, 40, 20] :=
  haltsAtCounts_eq (fuel := 100) (by decide +kernel)

/-- The 8 halting words of 20 bits. -/
theorem halts_table2_20 :
    let L := [u2!"+a,a%", u2!"+a,b%", u2!"+a,0%", u2!"+a,1%", u2!"&a,a%", u2!"&a,b%",
      u2!"&a,0%", u2!"&a,1%"]
    L.Nodup ∧ ∀ w, w.length = 20 ∧ Halts w ↔ w ∈ L :=
  ⟨by decide +kernel, haltsAt_iff (fuel := 100) (by decide +kernel)⟩

/-- The 4 halting words of 24 bits. -/
theorem halts_table2_24 :
    let L := [u2!"+a,10%", u2!"+a,11%", u2!"&a,10%", u2!"&a,11%"]
    L.Nodup ∧ ∀ w, w.length = 24 ∧ Halts w ↔ w ∈ L :=
  ⟨by decide +kernel, haltsAt_iff (fuel := 100) (by decide +kernel)⟩

/-- The 10 halting words of 28 bits. -/
theorem halts_table2_28 :
    let L := [u2!"+a,100%", u2!"+a,101%", u2!"+a,110%", u2!"+a,111%", u2!"=a,1,a%",
      u2!"=a,1,b%", u2!"&a,100%", u2!"&a,101%", u2!"&a,110%", u2!"&a,111%"]
    L.Nodup ∧ ∀ w, w.length = 28 ∧ Halts w ↔ w ∈ L :=
  ⟨by decide +kernel, haltsAt_iff (fuel := 100) (by decide +kernel)⟩

/--
info: 'Chaitin.U2.halts_table2_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms halts_table2_counts

/--
info: 'Chaitin.U2.halts_table2_28' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms halts_table2_28

/-! The axioms: the soundness theorems use only the standard ones, the kernel-checked
certificates add none, and each `native_decide` certificate adds the one its call introduces. -/

/--
info: 'Chaitin.U2.halts_prefixFree' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms halts_prefixFree

/--
info: 'Chaitin.U2.Ω_U2_bounds_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_plain

/--
info: 'Chaitin.U2.deadFrom_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms deadFrom_sound

/--
info: 'Chaitin.U2.Ω_U2_bounds_plain_dead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_plain_dead

/--
info: 'Chaitin.U2.tailOf_le_pot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tailOf_le_pot

/--
info: 'Chaitin.U2.dataBound_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms dataBound_sound

/--
info: 'Chaitin.U2.tailOf_mem_dataBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tailOf_mem_dataBound

/--
info: 'Chaitin.U2.binPrefix_Ω_U2_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms binPrefix_Ω_U2_of_bounds

/--
info: 'Chaitin.U2.bitString_binPrefix_Ω_U2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bitString_binPrefix_Ω_U2

/--
info: 'Chaitin.U2.bitString_binPrefix_Ω_U2_jobs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bitString_binPrefix_Ω_U2_jobs

/--
info: 'Chaitin.U2.Ω_U2_bounds_28' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Ω_U2_bounds_28._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_28

/--
info: 'Chaitin.U2.Ω_U2_bounds_36' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Ω_U2_bounds_36._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_36

/--
info: 'Chaitin.U2.Ω_U2_bounds_52' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Ω_U2_bounds_52._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_52

/--
info: 'Chaitin.U2.Ω_U2_bounds_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Ω_U2_bounds_44._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_44

/--
info: 'Chaitin.U2.Ω_U2_bounds_48' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Ω_U2_bounds_48._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_48

/--
info: 'Chaitin.U2.Ω_U2_bounds_56' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Ω_U2_bounds_56._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_56

/--
info: 'Chaitin.U2.Ω_U2_pre_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Ω_U2_bounds_56._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Ω_U2_pre_44

/--
info: 'Chaitin.U2.Ω_U2_pre_40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Ω_U2_bounds_44._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Ω_U2_pre_40

/--
info: 'Chaitin.U2.paper_upper_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Ω_U2_bounds_56._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms paper_upper_bound

/--
info: 'Chaitin.U2.paper_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Ω_U2_bounds_48._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms paper_lower_bound

/--
info: 'Chaitin.U2.paper_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Ω_U2_bounds_48._native.native_decide.ax_1_1,
 Ω_U2_bounds_56._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms paper_bounds

end Chaitin.U2
