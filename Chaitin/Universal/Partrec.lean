import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Computability.PartrecBasis
import Chaitin.Universal.TM2
import Chaitin.Universal.Uf

/-!
# Compiling `ToPartrec.Code` machines

The `U` programs for partial computable functions run Mathlib's `PartrecToTM2` machine for a
`ToPartrec.Code`, compiled by `TM2C` with the layout `specAt`.

* **Input.** `encIn n` is each binary digit of `n`, most significant first, after a `1`, and
  then a `0`: `2·(number of digits) + 1` bits.
* **Output.** `outVal m = enc symΓ (trList [m])`: the base-128 number whose digits, lowest
  first, are `4` or `3` for the binary digits of `m` (lowest first), then `2`.
* **Registers.** `a b c d` hold the machine's stacks `main rev aux stack`.

`outDec` (in `Chaitin.Universal.Uf`) reads `outVal m` back as `m`, so a program that halts with
`outVal m` in `a` computes `m` (`Uf_eq_of`).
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

/-! ## Running a compiled machine -/

/-- The machine for code `c`, laid out by `specAt c base onHalt`, started at its first block
with input `[n]` and the other stacks empty: it diverges when `c.eval [n]` is undefined, and
otherwise reaches fragment `onHalt` with the result on `a`, the other stacks empty, and the
input and registers from `e` on unchanged. -/
theorem machine_run {c : ToPartrec.Code} {base onHalt : ℕ} {P : Program} {A : ℕ → ℕ}
    (hC : (specAt c base onHalt).Compiled tr P A) {u : Config} {n : ℕ}
    (hpc : u.pc = A ((specAt c base onHalt).blk (trNormal c Cont'.halt) none))
    (hsz : 4 ≤ u.regs.size) (h0 : u.get 0 = enc symΓ (trList [n]))
    (h1 : u.get 1 = 0) (h2 : u.get 2 = 0) (h3 : u.get 3 = 0) :
    (¬ (c.eval [n]).Dom → Diverges P u) ∧
    ∀ v ∈ c.eval [n], ∃ u', Reach P u u' ∧ u'.pc = A onHalt ∧
      u'.get 0 = enc symΓ (trList v) ∧ u'.get 1 = 0 ∧ u'.get 2 = 0 ∧ u'.get 3 = 0 ∧
      u'.input = u.input ∧ u'.regs.size = u.regs.size ∧ ∀ r, 4 ≤ r → u'.get r = u.get r := by
  set S := specAt c base onHalt
  have hrel : S.Rel A u (PartrecToTM2.init c [n]) u := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl
      simp only [PartrecToTM2.init, Option.some.injEq] at hl
      subst hl
      simpa [S, specAt] using codeSupp_self c Cont'.halt (trStmts₁_self _)
    · simpa [PartrecToTM2.init, Spec.target] using hpc
    · intro k
      refine ⟨by cases k <;> simp [S, specAt, regK] <;> omega, ?_⟩
      cases k <;> simp [PartrecToTM2.init, K'.elim, S, specAt, regK, enc, h0, h1, h2, h3]
    · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  have hev := PartrecToTM2.tr_eval c [n]
  refine ⟨fun hnd => ?_, fun v hv => ?_⟩
  · have hnd' : ¬ (StateTransition.eval (TM2.step tr) (PartrecToTM2.init c [n])).Dom := by
      rw [hev]; exact hnd
    exact S.diverges_sim (specAt_valid c _ _) hC hnd' hrel
  · have hmem : PartrecToTM2.halt v ∈
        StateTransition.eval (TM2.step tr) (PartrecToTM2.init c [n]) := by
      rw [hev]; exact Part.mem_map _ hv
    obtain ⟨u', hr, _, hpc', hT, hF⟩ := S.eval_sim (specAt_valid c _ _) hC hmem hrel
    refine ⟨u', hr, by simpa [PartrecToTM2.halt, Spec.target, S, specAt] using hpc', ?_, ?_, ?_, ?_,
      hF.1, hF.2.1, fun r hr4 => hF.2.2 r ?_⟩
    · simpa [PartrecToTM2.halt, S, specAt, regK] using (hT .main).2
    · simpa [PartrecToTM2.halt, S, specAt, regK, enc] using (hT .rev).2
    · simpa [PartrecToTM2.halt, S, specAt, regK, enc] using (hT .aux).2
    · simpa [PartrecToTM2.halt, S, specAt, regK, enc] using (hT .stack).2
    · intro k; cases k <;> simp [S, specAt, regK] <;> omega

/-- `machine_run` for a code computing `g : ℕ →. ℕ`. -/
theorem machine_run' {c : ToPartrec.Code} {g : ℕ →. ℕ} (hc : ∀ n, c.eval [n] = pure <$> g n)
    {base onHalt : ℕ} {P : Program} {A : ℕ → ℕ}
    (hC : (specAt c base onHalt).Compiled tr P A) {u : Config} {n : ℕ}
    (hpc : u.pc = A ((specAt c base onHalt).blk (trNormal c Cont'.halt) none))
    (hsz : 4 ≤ u.regs.size) (h0 : u.get 0 = enc symΓ (trList [n]))
    (h1 : u.get 1 = 0) (h2 : u.get 2 = 0) (h3 : u.get 3 = 0) :
    (¬ (g n).Dom → Diverges P u) ∧
    ∀ m ∈ g n, ∃ u', Reach P u u' ∧ u'.pc = A onHalt ∧
      u'.get 0 = outVal m ∧ u'.get 1 = 0 ∧ u'.get 2 = 0 ∧ u'.get 3 = 0 ∧
      u'.input = u.input ∧ u'.regs.size = u.regs.size ∧ ∀ r, 4 ≤ r → u'.get r = u.get r := by
  obtain ⟨hd, hv⟩ := machine_run hC hpc hsz h0 h1 h2 h3
  refine ⟨fun hnd => hd (by rw [hc]; exact hnd), fun m hm => ?_⟩
  exact hv [m] (by rw [hc]; exact Part.mem_map _ hm)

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

/-! ## `U` as a partial function -/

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
