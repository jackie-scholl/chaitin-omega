import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Computability.PartrecBasis
import Chaitin.Universal.TM2

/-!
# Compiling `ToPartrec.Code` machines, and `U` as a partial function

The `U` programs for partial computable functions run Mathlib's `PartrecToTM2` machine for a
`ToPartrec.Code`, compiled by `TM2C` with the layout `specAt`.

* **Input.** `encIn n` is each binary digit of `n`, most significant first, after a `1`, and
  then a `0`: `2·(number of digits) + 1` bits.
* **Output.** `outVal m = enc symΓ (trList [m])`: the base-128 number whose digits, lowest
  first, are `4` or `3` for the binary digits of `m` (lowest first), then `2`.
* **Registers.** `a b c d` hold the machine's stacks `main rev aux stack`.

`Uf w` is defined exactly when `w` halts, and is then `outDec` of register `a`, so a program
that halts with `outVal m` in `a` computes `m`.
-/

namespace Chaitin.Universal

open Turing PartrecToTM2 Chaitin Asm TM2C

/-! ## Encodings -/

def symΓ : Γ' → Nat
  | .consₗ => 1
  | .cons => 2
  | .bit0 => 3
  | .bit1 => 4

def regK : K' → Nat
  | .main => 0
  | .rev => 1
  | .aux => 2
  | .stack => 3

def bitΓ (b : Bool) : Γ' := if b then .bit1 else .bit0

/-- The data for input `n`: its binary digits, most significant first, each after a `1`, then
a `0`. -/
def encIn (n : ℕ) : Word := (Nat.bits n).reverse.flatMap (fun b => [true, b]) ++ [false]

/-- What register `a` holds when the program for `g` halts with value `m`. -/
def outVal (m : ℕ) : ℕ := enc symΓ (trList [m])

/-- `w` halts, and at the `%` that halts it, register `a` holds `y`. -/
def HaltsWith (w : Word) (y : ℕ) : Prop :=
  ∃ P d, decode w = some (P, d) ∧
    ∃ n c, run P n (P.start d) = .next c ∧ Chaitin.step P c = .halt ∧ c.get 0 = y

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

/-! ## The layout for a `ToPartrec.Code` -/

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

theorem specAt_valid (c : ToPartrec.Code) (base onHalt : ℕ) : (specAt c base onHalt).Valid where
  reg_inj := by intro a b h; cases a <;> cases b <;> simp_all [specAt, regK]
  syms_complete := by intro γ; cases γ <;> simp [specAt]
  sym_pos := by intro γ; cases γ <;> simp [specAt, symΓ]
  sym_lt := symΓ_lt
  sym_inj := by intro a b h; cases a <;> cases b <;> simp_all [specAt, symΓ]
  states_complete := by
    intro v; rcases v with _ | γ <;> [simp [specAt, statesΓ]; cases γ <;> simp [specAt, statesΓ]]

/-! ## `U` as a partial function -/

/-- A run has at most one configuration at which `step` halts. -/
theorem halt_config_unique {P : Program} {c0 c c' : Config} {n n' : Nat}
    (h : run P n c0 = .next c) (hs : Chaitin.step P c = .halt)
    (h' : run P n' c0 = .next c') (hs' : Chaitin.step P c' = .halt) : c = c' := by
  have hh : run P (n + 1) c0 = .halt := by rw [run_add, h]; simp [run, hs]
  have hh' : run P (n' + 1) c0 = .halt := by rw [run_add, h']; simp [run, hs']
  rcases Nat.lt_trichotomy n n' with hl | rfl | hl
  · have := run_stopped (by simp) hh (show n + 1 ≤ n' by omega)
    rw [h'] at this; cases this
  · rw [h] at h'; cases h'; rfl
  · have := run_stopped (by simp) hh' (show n' + 1 ≤ n by omega)
    rw [h] at this; cases this

theorem HaltsWith.unique {w : Word} {y y' : ℕ} (h : HaltsWith w y) (h' : HaltsWith w y') :
    y = y' := by
  obtain ⟨P, d, hd, n, c, hn, hs, rfl⟩ := h
  obtain ⟨P', d', hd', n', c', hn', hs', rfl⟩ := h'
  rw [hd] at hd'
  cases hd'
  rw [halt_config_unique hn hs hn' hs']

theorem HaltsWith.halts {w : Word} {y : ℕ} (h : HaltsWith w y) : Halts w := by
  obtain ⟨P, d, hd, n, c, hn, hs, -⟩ := h
  exact ⟨P, d, hd, n + 1, by rw [run_add, hn]; simp [run, hs]⟩

theorem run_halt_split {P : Program} : ∀ n c, run P n c = .halt →
    ∃ k c', k < n ∧ run P k c = .next c' ∧ Chaitin.step P c' = .halt
  | 0, c, h => by simp [run] at h
  | n + 1, c, h => by
    simp only [run] at h
    cases hs : Chaitin.step P c with
    | next c1 =>
      rw [hs] at h
      obtain ⟨k, c', hk, h1, h2⟩ := run_halt_split n c1 h
      exact ⟨k + 1, c', by omega, by simp [run, hs, h1], h2⟩
    | halt => exact ⟨0, c, by omega, rfl, hs⟩
    | fatal => rw [hs] at h; cases h
    | eof => rw [hs] at h; cases h

theorem halts_iff_haltsWith {w : Word} : Halts w ↔ ∃ y, HaltsWith w y := by
  refine ⟨fun ⟨P, d, hd, n, hn⟩ => ?_, fun ⟨_, h⟩ => h.halts⟩
  obtain ⟨k, c, -, hk, hs⟩ := run_halt_split n _ hn
  exact ⟨c.get 0, P, d, hd, k, c, hk, hs, rfl⟩

/-! ## Reading the output -/

/-- `outVal m`, computed digit by digit. -/
def ov (m : ℕ) : ℕ := if m = 0 then 2 else (3 + m % 2) + 128 * ov (m / 2)
decreasing_by omega

theorem ov_eq (m : ℕ) : ov m = if m = 0 then 2 else (3 + m % 2) + 128 * ov (m / 2) := by
  rw [ov]

theorem enc_bits (l : List Bool) :
    TM2C.enc symΓ (l.map bitΓ ++ [Γ'.cons]) = l.foldr (fun b v => (if b then 4 else 3) + 128 * v) 2 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, List.cons_append, List.foldr_cons, TM2C.enc, ih]
    cases b <;> rfl

theorem outVal_eq_ov (m : ℕ) : outVal m = ov m := by
  rw [outVal, show trList [m] = trNat m ++ [Γ'.cons] by simp [trList], trNat_eq, enc_bits]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [ov_eq]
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

/-- The value `outVal` encodes: read base-128 digits, lowest first, as binary digits (`4` is
`1`, `3` is `0`) up to the first other digit. Every number decodes to something. -/
def outDec (y : ℕ) : ℕ :=
  if y % 128 = 3 ∨ y % 128 = 4 then 2 * outDec (y / 128) + (y % 128 - 3) else 0
decreasing_by omega

theorem outDec_eq (y : ℕ) :
    outDec y = if y % 128 = 3 ∨ y % 128 = 4 then 2 * outDec (y / 128) + (y % 128 - 3) else 0 := by
  rw [outDec]

theorem outDec_outVal (m : ℕ) : outDec (outVal m) = m := by
  rw [outVal_eq_ov]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [ov_eq]
    by_cases h0 : m = 0
    · subst h0; simp only [↓reduceIte]; rw [outDec_eq]; simp
    · simp only [h0, ↓reduceIte]
      have h1 : (3 + m % 2 + 128 * ov (m / 2)) % 128 = 3 + m % 2 := by omega
      have h2 : (3 + m % 2 + 128 * ov (m / 2)) / 128 = ov (m / 2) := by omega
      have h3 : 3 + m % 2 = 3 ∨ 3 + m % 2 = 4 := by omega
      rw [outDec_eq, h1, h2]
      simp only [h3, ↓reduceIte]
      rw [ih _ (by omega)]
      omega

theorem outVal_injective : Function.Injective outVal := fun m m' h => by
  rw [← outDec_outVal m, h, outDec_outVal]

theorem outDec_le (y : ℕ) : outDec y ≤ y := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rw [outDec_eq]
    split
    · have := ih (y / 128) (by omega)
      omega
    · omega

/-- `U` as a partial function: defined exactly when `w` halts, with value `outDec` of register
`a` at the halt. -/
noncomputable def Uf (w : Word) : Part ℕ :=
  ⟨Halts w, fun h => outDec (Classical.choose (halts_iff_haltsWith.1 h))⟩

theorem Uf_dom {w : Word} : (Uf w).Dom ↔ Halts w := Iff.rfl

theorem mem_Uf {w : Word} {m : ℕ} : m ∈ Uf w ↔ ∃ y, HaltsWith w y ∧ outDec y = m := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨_, Classical.choose_spec (halts_iff_haltsWith.1 h), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy.halts,
      congrArg outDec ((Classical.choose_spec (halts_iff_haltsWith.1 hy.halts)).unique hy)⟩

theorem mem_Uf_of {w : Word} {m : ℕ} (h : HaltsWith w (outVal m)) : m ∈ Uf w :=
  mem_Uf.2 ⟨_, h, outDec_outVal m⟩

/-- `Uf w = f` when `w` halts exactly when `f` is defined, with `outVal` of its value in `a`. -/
theorem Uf_eq_of {w : Word} {f : Part ℕ} (h1 : Halts w ↔ f.Dom)
    (h2 : ∀ m ∈ f, HaltsWith w (outVal m)) : Uf w = f := by
  refine Part.ext fun m => ⟨fun h => ?_, fun h => mem_Uf_of (h2 m h)⟩
  obtain ⟨y, hy, rfl⟩ := mem_Uf.1 h
  obtain ⟨m', hm'⟩ := Part.dom_iff_mem.1 (h1.1 hy.halts)
  rwa [hy.unique (h2 m' hm'), outDec_outVal]

end Chaitin.Universal
