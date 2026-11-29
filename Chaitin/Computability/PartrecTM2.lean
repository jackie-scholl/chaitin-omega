import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Computability.PartrecBasis
import Mathlib.Computability.Primrec.List
import Chaitin.Computability.TM2
import Chaitin.Computability.Search

/-!
# The `PartrecToTM2` machine as compiler input

Universal programs run Mathlib's `PartrecToTM2` machine for a `ToPartrec.Code`, laid out by
`specAt`:

* **Input.** The stack `main` holds `trList [n]` for input `n`, as the number
  `enc symΓ (trList [n])`.
* **Output.** `outVal m = enc symΓ (trList [m])`: the base-128 number whose digits, lowest
  first, are `4` or `3` for the binary digits of `m` (lowest first), then `2`. `outDec` reads it
  back (`outDec_outVal`).
* **Registers.** `a b c d` hold the machine's stacks `main rev aux stack` (`regK`).
* **Prefixes.** Appending a bit to the prefix `p` (as `num p`, `Chaitin.Computability.Search`)
  is a push on the stack `trList [num p]` (`enc_num`).
-/

namespace Chaitin.Universal

open Turing PartrecToTM2 TM2C

/-! ## Encodings -/

/-- The digit of a stack symbol in the register holding the stack. -/
def symΓ : Γ' → Nat
  | .consₗ => 1
  | .cons => 2
  | .bit0 => 3
  | .bit1 => 4

/-- The register holding each stack: `main rev aux stack` in `a b c d`. -/
def regK : K' → Nat
  | .main => 0
  | .rev => 1
  | .aux => 2
  | .stack => 3

/-- The stack symbol of a binary digit. -/
def bitΓ (b : Bool) : Γ' := if b then .bit1 else .bit0

/-- What register `a` holds when the program for `g` halts with value `m`. -/
def outVal (m : ℕ) : ℕ := enc symΓ (trList [m])

theorem trPosNum_eq (p : PosNum) : trPosNum p = ((p : ℕ).bits).map bitΓ := by
  induction p with
  | one => simp [trPosNum, bitΓ]
  | bit0 p ih =>
    have hp : (p : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.mp (PosNum.cast_pos p)
    rw [trPosNum, ih, PosNum.cast_bit0, ← Nat.two_mul, Nat.bit0_bits _ hp]
    simp [bitΓ]
  | bit1 p ih =>
    rw [trPosNum, ih, PosNum.cast_bit1, ← Nat.two_mul, Nat.bit1_bits]
    simp [bitΓ]

theorem trNat_eq (n : ℕ) : trNat n = n.bits.map bitΓ := by
  have h := Num.to_of_nat n
  rw [trNat]
  cases hn : (n : Num) with
  | zero => rw [hn] at h; simp at h; subst h; simp [trNum]
  | pos p => rw [hn, Num.cast_pos] at h; rw [trNum, trPosNum_eq, h]

theorem symΓ_lt (x : Γ') : symΓ x < 128 := by cases x <;> decide

theorem outVal_mod (m : ℕ) : outVal m % 128 = 2 ↔ m = 0 := by
  rw [outVal, enc_mod symΓ_lt, trList, trNat_eq]
  rcases m with _ | m
  · simp [topCode, symΓ]
  · have hb : (m + 1).bits ≠ [] := by
      intro h
      have := Nat.eq_of_testBit_eq (x := m + 1) (y := 0) fun i => by
        rw [Nat.testBit_eq_inth, h]; simp [List.getI]
      omega
    obtain ⟨b, l, hbl⟩ := List.exists_cons_of_ne_nil hb
    rw [hbl]
    cases b <;> simp [topCode, symΓ, bitΓ]

theorem trList_push (N : ℕ) (b : Bool) (hN : 1 ≤ N) :
    enc symΓ (trList [2 * N + b.toNat]) = enc symΓ (trList [N]) * 128 + symΓ (bitΓ b) % 128 := by
  rw [enc_cons symΓ_lt]
  simp only [trList, trNat_eq]
  cases b
  · simp [Nat.bit0_bits N (by omega), bitΓ]
  · simp [bitΓ]

/-! ## The layout for a `ToPartrec.Code` -/

/-- Every local state of the machine: no symbol, or one of the four. -/
def statesΓ : List (Option Γ') := [none, some .consₗ, some .cons, some .bit0, some .bit1]

/-- The compiler's data for code `c`, with block 0 at fragment `base` and halting going to
fragment `onHalt`. -/
noncomputable def specAt (c : ToPartrec.Code) (base onHalt : ℕ) : Spec K' Γ' Λ' (Option Γ') where
  reg := regK
  syms := [.consₗ, .cons, .bit0, .bit1]
  sym := symΓ
  labels := (codeSupp c Cont'.halt).toList
  states := statesΓ
  base := base
  onHalt := onHalt

/-- The layout `specAt` meets the compiler's conditions. -/
theorem specAt_valid (c : ToPartrec.Code) (base onHalt : ℕ) : (specAt c base onHalt).Valid where
  reg_inj := by intro a b h; cases a <;> cases b <;> simp_all [specAt, regK]
  syms_complete := by intro γ; cases γ <;> simp [specAt]
  sym_pos := by intro γ; cases γ <;> simp [specAt, symΓ]
  sym_lt := symΓ_lt
  sym_inj := by intro a b h; cases a <;> cases b <;> simp_all [specAt, symΓ]
  states_complete := by
    intro v; rcases v with _ | γ <;> [simp [specAt, statesΓ]; cases γ <;> simp [specAt, statesΓ]]

/-! ## Reading the output -/

/-- The value `outVal` encodes: read base-128 digits, lowest first, as binary digits (`4` is
`1`, `3` is `0`) up to the first other digit. Every number decodes to something. -/
def outDec (y : ℕ) : ℕ :=
  if y % 128 = 3 ∨ y % 128 = 4 then 2 * outDec (y / 128) + (y % 128 - 3) else 0
decreasing_by omega

theorem outDec_le (y : ℕ) : outDec y ≤ y := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rw [outDec]
    split
    · have := ih (y / 128) (by omega)
      omega
    · omega

theorem outDec_primrec : Primrec outDec := by
  have hg : Primrec₂ fun (_ : Unit) (L : List ℕ) =>
      if L.length % 128 = 3 ∨ L.length % 128 = 4 then
        (L[L.length / 128]?).map fun v => 2 * v + (L.length % 128 - 3)
      else some 0 := by
    have hmod : Primrec fun p : Unit × List ℕ => p.2.length % 128 :=
      Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 128)
    refine Primrec.ite
      (PrimrecPred.or (Primrec.eq.comp hmod (Primrec.const 3)) (Primrec.eq.comp hmod (Primrec.const 4)))
      (Primrec.option_map
        (Primrec.list_getElem?.comp Primrec.snd
          (Primrec.nat_div.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 128)))
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
          (Primrec.nat_sub.comp (hmod.comp Primrec.fst) (Primrec.const 3))).to₂)
      (Primrec.const _)
  have := Primrec.nat_strong_rec (fun (_ : Unit) n => outDec n) hg fun _ n => by
    simp only [List.length_map, List.length_range]
    rw [outDec]
    split
    · next h =>
      rw [List.getElem?_map, List.getElem?_range (by omega)]
      simp
    · rfl
  exact this.comp (Primrec.const ()) Primrec.id

/-- `outVal m`, computed digit by digit. -/
private def ov (m : ℕ) : ℕ := if m = 0 then 2 else (3 + m % 2) + 128 * ov (m / 2)
decreasing_by omega

theorem enc_bits (l : List Bool) :
    TM2C.enc symΓ (l.map bitΓ ++ [Γ'.cons]) = l.foldr (fun b v => (if b then 4 else 3) + 128 * v) 2 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, List.cons_append, List.foldr_cons, TM2C.enc, ih]
    cases b <;> rfl

private theorem outVal_eq_ov (m : ℕ) : outVal m = ov m := by
  rw [outVal, show trList [m] = trNat m ++ [Γ'.cons] by simp [trList], trNat_eq, enc_bits]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [ov]
    by_cases h0 : m = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]; rw [← ih (m / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm
      · have hk : m / 2 ≠ 0 := by omega
        have : m = 2 * (m / 2) := by omega
        conv_lhs => rw [this, Nat.bit0_bits _ hk]
        simp [hm]
      · have : m = 2 * (m / 2) + 1 := by omega
        conv_lhs => rw [this, Nat.bit1_bits]
        simp [hm]

theorem outDec_outVal (m : ℕ) : outDec (outVal m) = m := by
  rw [outVal_eq_ov]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [ov]
    by_cases h0 : m = 0
    · subst h0; simp only [↓reduceIte]; rw [outDec]; simp
    · simp only [h0, ↓reduceIte]
      have h1 : (3 + m % 2 + 128 * ov (m / 2)) % 128 = 3 + m % 2 := by omega
      have h2 : (3 + m % 2 + 128 * ov (m / 2)) / 128 = ov (m / 2) := by omega
      have h3 : 3 + m % 2 = 3 ∨ 3 + m % 2 = 4 := by omega
      rw [outDec, h1, h2]
      simp only [h3, ↓reduceIte]
      rw [ih _ (by omega)]
      omega

theorem outVal_injective : Function.Injective outVal := fun m m' h => by
  rw [← outDec_outVal m, h, outDec_outVal]

theorem enc_num (p : List Bool) (b : Bool) :
    enc symΓ (trList [num (p ++ [b])]) = enc symΓ (trList [num p]) * 128 + symΓ (bitΓ b) % 128 := by
  rw [num_append, trList_push _ _ (one_le_num p)]

/-- The number of blocks of the compiled machine for `c`. -/
noncomputable def nblk (c : ToPartrec.Code) : ℕ :=
  (codeSupp c Cont'.halt).toList.length * statesΓ.length

theorem length_blocksOf_specAt {α : Type} (c : ToPartrec.Code) (b h : ℕ) (g : Λ' → Option Γ' → α) :
    ((specAt c b h).blocksOf g).length = nblk c :=
  (Spec.length_blocksOf _ g).trans rfl

theorem supports_specAt (c : ToPartrec.Code) (b h : ℕ) :
    ∀ l ∈ (specAt c b h).labels, TM2.SupportsStmt (specAt c b h).labels.toFinset (tr l) := by
  intro l hl
  simp only [specAt, Finset.toList_toFinset, Finset.mem_toList] at hl ⊢
  exact (tr_supports c Cont'.halt).2 l hl

/-- The machine's first label has a block. -/
theorem init_mem_labels (c : ToPartrec.Code) (b h : ℕ) :
    trNormal c Cont'.halt ∈ (specAt c b h).labels := by
  simpa [specAt] using codeSupp_self c Cont'.halt (trStmts₁_self _)

end Chaitin.Universal
