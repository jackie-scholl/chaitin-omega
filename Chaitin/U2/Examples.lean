import Chaitin.U2.BestSound
import Chaitin.U2.Digits
import Chaitin.U2.KernelExamples

/-!
# Certified bounds on Ω_U2

Every word of at most `r` bits. The plain certificates at depths 20 to 36, checked by the kernel,
are in `Chaitin.U2.KernelExamples`. `omega2_bounds_28` and the certificates from 44 bits on use
the combined explorer with both thresholds `0`, so that every word of at most `R` bits is walked
(`omega2_bounds`), and
`native_decide`; the deeper certificates are in `Chaitin/Deep/`, and `omega u2-chunks-best` writes
chunked ones (`Chaitin/U2/ChunksTest/` holds a small one). Ω_U2
starts with 3 zeros (`%` alone has 4 bits), so the significant bits are the fixed bits after them.
-/

open scoped ENNReal

namespace Chaitin.U2

set_option maxRecDepth 100000

/-- Every word of at most 28 bits with the combined explorer. Fixes 24 bits (21 significant):
`0.000100000001000010100111`. -/
theorem omega2_bounds_28 :
    (16845430 : ℝ≥0∞) / 2 ^ 28 ≤ Ω_U2 ∧ Ω_U2 ≤ 16845432 / 2 ^ 28 :=
  omega2_bounds 1000 28 0 0 _ _ (by native_decide)

/-- Every word of at most 44 bits with the combined explorer. Fixes 38 bits (35 significant):
`0.00010000000100001010011101110000111110`. -/
theorem omega2_bounds_44 :
    (1103982169995 : ℝ≥0∞) / 2 ^ 44 ≤ Ω_U2 ∧ Ω_U2 ≤ 1103982170030 / 2 ^ 44 :=
  omega2_bounds 1000 44 0 0 _ _ (by native_decide)

/-- Every word of at most 48 bits with the combined explorer. Fixes 38 bits (35 significant):
`0.00010000000100001010011101110000111110`. -/
theorem omega2_bounds_48 :
    (17663714720222 : ℝ≥0∞) / 2 ^ 48 ≤ Ω_U2 ∧ Ω_U2 ≤ 17663714720434 / 2 ^ 48 :=
  omega2_bounds 1000 48 0 0 _ _ (by native_decide)

/-- Every word of at most 52 bits with the combined explorer. Fixes 42 bits (39 significant):
`0.000100000001000010100111011100001111101001`. -/
theorem omega2_bounds_52 :
    (282619435525325 : ℝ≥0∞) / 2 ^ 52 ≤ Ω_U2 ∧ Ω_U2 ≤ 282619435525667 / 2 ^ 52 :=
  omega2_bounds 1000 52 0 0 _ _ (by native_decide)

/-- Every word of at most 56 bits with the combined explorer. Fixes 44 bits (41 significant):
`0.00010000000100001010011101110000111110100101`. -/
theorem omega2_bounds_56 :
    (4521910968407822 : ℝ≥0∞) / 2 ^ 56 ≤ Ω_U2 ∧ Ω_U2 ≤ 4521910968410092 / 2 ^ 56 :=
  omega2_bounds 1000 56 0 0 _ _ (by native_decide)

/-! The fixed bits as theorems about `Ω2pre`, the first bits of Ω_U2 (`Ω2pre_of_bounds`). -/

open Chaitin.Random in
/-- The 20 bits fixed by `omega2_bounds_plain_36`, a kernel-checked certificate. -/
theorem omega2_pre_20 : Ω2pre 20 = numeral 20 0b00010000000100001010 :=
  Ω2pre_of_bounds (by decide) omega2_bounds_plain_36 (by decide) (by decide)

open Chaitin.Random in
/-- 38 of the bits fixed by `omega2_bounds_56`. -/
theorem omega2_pre_38 : Ω2pre 38 = numeral 38 0b00010000000100001010011101110000111110 :=
  Ω2pre_of_bounds (by decide) omega2_bounds_56 (by decide) (by decide)

/-! Table 2 of Calude & Dinneen (2007) on `Halts` itself: the halting words of 20, 24 and 28 bits
that `haltingWordsU2` lists (`Chaitin/U2/Tests.lean`), 8, 4 and 10 of them, as the table counts,
halt. -/

/-- Whether the run of the program of `w` halts within `n` steps. -/
def haltsIn (n : Nat) (w : Word) : Bool :=
  match decode w with
  | some (P, d) => run P n (P.start d) == .halt
  | none => false

theorem halts_of_haltsIn {n : Nat} {w : Word} (h : haltsIn n w = true) : Halts w := by
  unfold haltsIn at h
  split at h
  · next P d hd => exact ⟨P, d, hd, n, by simpa using h⟩
  · cases h

theorem halts_of_words {L : List Word} {k n : Nat}
    (h : L.Nodup ∧ ∀ w ∈ L, w.length = k ∧ haltsIn n w = true) :
    L.Nodup ∧ ∀ w ∈ L, w.length = k ∧ Halts w :=
  ⟨h.1, fun w hw => ⟨(h.2 w hw).1, halts_of_haltsIn (h.2 w hw).2⟩⟩

/-- The 8 halting words of 20 bits. -/
theorem halts_table2_20 :
    let L := [u2!"+a,a%", u2!"+a,b%", u2!"+a,0%", u2!"+a,1%", u2!"&a,a%", u2!"&a,b%",
      u2!"&a,0%", u2!"&a,1%"]
    L.Nodup ∧ ∀ w ∈ L, w.length = 20 ∧ Halts w :=
  halts_of_words (n := 100) (by decide +kernel)

/-- The 4 halting words of 24 bits. -/
theorem halts_table2_24 :
    let L := [u2!"+a,10%", u2!"+a,11%", u2!"&a,10%", u2!"&a,11%"]
    L.Nodup ∧ ∀ w ∈ L, w.length = 24 ∧ Halts w :=
  halts_of_words (n := 100) (by decide +kernel)

/-- The 10 halting words of 28 bits. -/
theorem halts_table2_28 :
    let L := [u2!"+a,100%", u2!"+a,101%", u2!"+a,110%", u2!"+a,111%", u2!"=a,1,a%",
      u2!"=a,1,b%", u2!"&a,100%", u2!"&a,101%", u2!"&a,110%", u2!"&a,111%"]
    L.Nodup ∧ ∀ w ∈ L, w.length = 28 ∧ Halts w :=
  halts_of_words (n := 100) (by decide +kernel)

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
info: 'Chaitin.U2.omega2_bounds_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms omega2_bounds_plain

/--
info: 'Chaitin.U2.deadFrom_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms deadFrom_sound

/--
info: 'Chaitin.U2.omega2_bounds_plain_dead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms omega2_bounds_plain_dead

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
info: 'Chaitin.U2.Ω2pre_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ω2pre_of_bounds

/--
info: 'Chaitin.U2.omega2_pre_20' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms omega2_pre_20

/--
info: 'Chaitin.U2.omega2_bounds_28' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_28._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms omega2_bounds_28

/--
info: 'Chaitin.U2.omega2_bounds_52' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_52._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms omega2_bounds_52

/--
info: 'Chaitin.U2.omega2_bounds_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_44._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms omega2_bounds_44

/--
info: 'Chaitin.U2.omega2_bounds_48' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_48._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms omega2_bounds_48

/--
info: 'Chaitin.U2.omega2_bounds_56' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_56._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms omega2_bounds_56

/--
info: 'Chaitin.U2.omega2_pre_38' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_56._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms omega2_pre_38

end Chaitin.U2
