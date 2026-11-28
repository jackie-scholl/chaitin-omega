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

`Uf w` is the value `m` with `outVal m` in register `a` when `w` halts.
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

theorem outVal_injective : Function.Injective outVal := by
  have henc : ∀ l l' : List Γ', enc symΓ l = enc symΓ l' → l = l' := by
    intro l
    induction l with
    | nil => intro l' h; cases l' with
      | nil => rfl
      | cons γ l' => cases γ <;> simp [enc, symΓ] at h <;> omega
    | cons γ l ih =>
      intro l' h
      cases l' with
      | nil => cases γ <;> simp [enc, symΓ] at h
      | cons γ' l' =>
        simp only [enc] at h
        have h1 : symΓ γ = symΓ γ' := by
          have := congrArg (· % 128) h
          simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (symΓ_lt γ),
            Nat.mod_eq_of_lt (symΓ_lt γ')] using this
        have h2 : γ = γ' := by cases γ <;> cases γ' <;> simp_all [symΓ]
        subst h2
        rw [ih l' (by omega)]
  intro m m' h
  have := henc _ _ h
  simp only [trList] at this
  have h3 := List.append_inj_left' this rfl
  rw [trNat_eq, trNat_eq] at h3
  have hinj : Function.Injective bitΓ := by
    intro a b h; cases a <;> cases b <;> simp_all [bitΓ]
  have := (List.map_injective_iff.mpr hinj) h3
  exact Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth, this]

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

/-- `U` as a partial function: its value on `w` is `m` when `w` halts with `outVal m` in
register `a`. -/
noncomputable def Uf (w : Word) : Part ℕ :=
  ⟨∃ m, HaltsWith w (outVal m), fun h => Classical.choose h⟩

theorem mem_Uf {w : Word} {m : ℕ} : m ∈ Uf w ↔ HaltsWith w (outVal m) := by
  constructor
  · rintro ⟨h, rfl⟩
    exact Classical.choose_spec h
  · intro h
    refine ⟨⟨m, h⟩, ?_⟩
    have hx : ∃ m, HaltsWith w (outVal m) := ⟨m, h⟩
    exact outVal_injective (HaltsWith.unique (Classical.choose_spec hx) h)

/-- `Uf w = f` when `w` halts exactly when `f` is defined, with `outVal` of its value in `a`. -/
theorem Uf_eq_of {w : Word} {f : Part ℕ} (h1 : Halts w ↔ f.Dom)
    (h2 : ∀ m ∈ f, HaltsWith w (outVal m)) : Uf w = f := by
  refine Part.ext fun m => ⟨fun h => ?_, fun h => mem_Uf.2 (h2 m h)⟩
  obtain ⟨P, d, hd, k, c, hk, hs, _⟩ := mem_Uf.1 h
  obtain ⟨m', hm'⟩ := Part.dom_iff_mem.1 (h1.1 ⟨P, d, hd, k + 1, by rw [run_add, hk]; simp [run, hs]⟩)
  rwa [outVal_injective (HaltsWith.unique (mem_Uf.1 h) (h2 m' hm'))]

end Chaitin.Universal
