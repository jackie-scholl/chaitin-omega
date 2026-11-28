import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Computability.PartrecBasis
import Chaitin.Universal.TM2

/-!
# `U` is Turing universal

Every partial computable `g : ℕ →. ℕ` has a program text `t` such that `U`, on `t` followed
by the data `encIn n`, halts exactly when `g n` is defined, and then register `a` holds
`outVal (g n)` (`U_turing_universal`).

The program is Mathlib's `PartrecToTM2` machine for a `ToPartrec.Code` computing `g`,
compiled by `TM2C`, after a reader that turns the data into the machine's input stack.

* **Input.** `encIn n` is each binary digit of `n`, most significant first, after a `1`, and
  then a `0`: `2·(number of digits) + 1` bits.
* **Output.** `outVal m = enc symΓ (trList [m])`: the base-128 number whose digits, lowest
  first, are `4` or `3` for the binary digits of `m` (lowest first), then `2`.
* **Registers.** `a b c d` hold the machine's stacks `main rev aux stack`; the reader uses
  `e`.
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
        have hs : ∀ x : Γ', symΓ x < 128 := fun x => by cases x <;> decide
        have h1 : symΓ γ = symΓ γ' := by
          have := congrArg (· % 128) h
          simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hs γ),
            Nat.mod_eq_of_lt (hs γ')] using this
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

/-! ## The reader -/

/-- Push `cons` on `a`; then, while the flag bit is `1`, read a digit and push `bit0` or
`bit1`; when the flag is `0`, jump to fragment `t`. The flag and digits go through `e`. -/
def reader (t : Nat) : Frag :=
  [.left 0 (.const 2), .read 4, .eq 4 (.const 0) (.ext t), .read 4, .eq 4 (.const 1) (.loc 7),
   .left 0 (.const 3), .goto (.loc 1), .left 0 (.const 4), .goto (.loc 1)]

theorem step_frag {P : Program} {A : Nat → Nat} {p : Nat} {f : Frag}
    (h : CodeAt P.body.toList A p f) {j : Nat} {i : AInstr} (hj : f[j]? = some i)
    {c : Config} (hc : c.pc = p + j) : Chaitin.step P c = exec P (i.resolve A p) c := by
  have hlt : j < f.length := by
    rcases Nat.lt_or_ge j f.length with h' | h'
    · exact h'
    · simp [List.getElem?_eq_none h'] at hj
  have hfj : f[j] = i := by simpa [List.getElem?_eq_getElem hlt] using hj
  rw [step_codeAt h hlt c hc, hfj]

theorem symΓ_lt (x : Γ') : symΓ x < 128 := by cases x <;> decide

theorem reader_loop {P : Program} {A : Nat → Nat} {p t : Nat}
    (h : CodeAt P.body.toList A p (reader t)) (rest : Word) :
    ∀ (bits : List Bool) (acc : List Γ') (c : Config), c.pc = p + 1 →
      c.input = bits.flatMap (fun b => [true, b]) ++ false :: rest →
      c.get 0 = enc symΓ acc → 4 < c.regs.size →
      ∃ c', Reach P c c' ∧ c'.pc = A t ∧ c'.input = rest ∧
        c'.get 0 = enc symΓ (bits.reverse.map bitΓ ++ acc) ∧ c'.get 4 = 0 ∧
        c'.regs.size = c.regs.size ∧ ∀ r, r ≠ 0 → r ≠ 4 → c'.get r = c.get r
  | [], acc, c, hc, hin, h0, hs => by
    simp only [List.flatMap_nil, List.nil_append] at hin
    have s1 := step_frag h (j := 1) rfl hc
    simp only [AInstr.resolve, exec, hin] at s1
    set c1 : Config := { (c.put 4 (if false = true then 1 else 0)).adv with input := rest }
    have s2 := step_frag h (c := c1) (j := 2) rfl (by simp [c1, Config.adv, hc])
    simp only [AInstr.resolve, Lbl.resolve, exec, Config.val, Operand.eval] at s2
    have hc14 : c1.get 4 = 0 := by simp [c1, Config.get, Config.adv, Config.put, hs]
    rw [hc14] at s2
    simp only [Nat.zero_mod, ↓reduceIte] at s2
    refine ⟨{ c1 with pc := A t }, Reach.step s1 (Reach.step s2 (Reach.refl _ _)), rfl, rfl,
      ?_, hc14, by simp [c1, Config.adv], fun r h0' h4 => ?_⟩
    · simp only [List.reverse_nil, List.map_nil, List.nil_append]
      rw [← h0]
      exact get_put_ne (by decide)
    · exact get_put_ne (Ne.symm h4)
  | b :: bits, acc, c, hc, hin, h0, hs => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hin
    have s1 := step_frag h (j := 1) rfl hc
    simp only [AInstr.resolve, exec, hin] at s1
    set c1 : Config := { (c.put 4 (if true = true then 1 else 0)).adv with
      input := b :: (bits.flatMap (fun b => [true, b]) ++ false :: rest) }
    have s2 := step_frag h (c := c1) (j := 2) rfl (by simp [c1, Config.adv, hc])
    simp only [AInstr.resolve, Lbl.resolve, exec, Config.val, Operand.eval] at s2
    have hc14 : c1.get 4 = 1 := by simp [c1, Config.get, Config.adv, Config.put, hs]
    rw [hc14] at s2
    simp only [Nat.one_mod, Nat.zero_mod, Nat.one_ne_zero, ↓reduceIte] at s2
    have s3 := step_frag h (c := c1.adv) (j := 3) rfl (by simp [c1, Config.adv, hc])
    simp only [AInstr.resolve, exec] at s3
    set c3 : Config := { (c1.adv.put 4 (if b = true then 1 else 0)).adv with
      input := bits.flatMap (fun b => [true, b]) ++ false :: rest }
    have hs1 : 4 < c1.regs.size := by simp [c1, Config.adv, hs]
    have hs3 : 4 < c3.regs.size := by simp [c3, Config.adv, hs1]
    have s4 := step_frag h (c := c3) (j := 4) rfl (by simp [c3, c1, Config.adv, hc])
    simp only [AInstr.resolve, Lbl.resolve, exec, Config.val, Operand.eval] at s4
    have hc34 : c3.get 4 = if b = true then 1 else 0 := by
      simp only [c3, Config.get, Config.adv]
      exact get_put_self (by simpa [Config.adv] using hs1)
    have hc3r : ∀ r, r ≠ 4 → c3.get r = c.get r := by
      intro r hr
      simp [c3, c1, Config.get, Config.put, Config.adv,
        Array.getElem?_setIfInBounds_ne (Ne.symm hr)]
    have hc30 : c3.get 0 = c.get 0 := hc3r 0 (by decide)
    have hfin : ∀ (c5 : Config) (k : Nat), Chaitin.step P c3 = .next c5 →
        c5.pc = p + k → (reader t)[k]? = some (.left 0 (.const (symΓ (bitΓ b)))) →
        (reader t)[k + 1]? = some (.goto (.loc 1)) → c5.regs = c3.regs → c5.input = c3.input →
        ∃ c', Reach P c c' ∧ c'.pc = A t ∧ c'.input = rest ∧
          c'.get 0 = enc symΓ ((b :: bits).reverse.map bitΓ ++ acc) ∧ c'.get 4 = 0 ∧
          c'.regs.size = c.regs.size ∧ ∀ r, r ≠ 0 → r ≠ 4 → c'.get r = c.get r := by
      intro c5 k h5 hpc hk hk1 hreg hinp
      have s5 := step_frag h (c := c5) hk hpc
      simp only [AInstr.resolve, exec, Config.val, Operand.eval] at s5
      set c6 := (c5.put 0 (c5.get 0 * 128 + symΓ (bitΓ b) % 128)).adv
      have s6 := step_frag h (c := c6) hk1 (by simp [c6, Config.adv, hpc]; omega)
      simp only [AInstr.resolve, Lbl.resolve, exec] at s6
      have h50 : c5.get 0 = enc symΓ acc := by rw [Config.get, hreg, ← Config.get, hc30, h0]
      have h5s : 4 < c5.regs.size := by rw [hreg]; exact hs3
      have h60 : c6.get 0 = enc symΓ (bitΓ b :: acc) := by
        change (c5.put 0 (c5.get 0 * 128 + symΓ (bitΓ b) % 128)).get 0 = _
        rw [get_put_self (by omega), h50, enc_cons symΓ_lt]
      obtain ⟨c', r', hpc', hin', h0', h4', hsz', hr'⟩ :=
        reader_loop h rest bits (bitΓ b :: acc) { c6 with pc := p + 1 } rfl
          (by simp [c6, Config.adv, hinp, c3]) h60 (by simp [c6, Config.adv, h5s])
      refine ⟨c', Reach.step s1 (Reach.step s2 (Reach.step s3 (Reach.step h5
        (Reach.step s5 (Reach.step s6 r'))))), hpc', hin', ?_, h4', ?_, fun r hr0 hr4 => ?_⟩
      · rw [h0']; simp
      · rw [hsz']; simp [c6, Config.adv, hreg, c3, c1, Config.put]
      · rw [hr' r hr0 hr4]
        change (c5.put 0 (c5.get 0 * 128 + symΓ (bitΓ b) % 128)).get r = c.get r
        rw [get_put_ne (Ne.symm hr0), Config.get, hreg, ← Config.get, hc3r r hr4]
    cases b with
    | true =>
      simp only [hc34, ↓reduceIte, Nat.one_mod] at s4
      exact hfin _ 7 s4 rfl rfl rfl rfl rfl
    | false =>
      simp only [hc34, Bool.false_eq_true, ↓reduceIte, Nat.zero_mod, Nat.one_mod,
        Nat.zero_ne_one] at s4
      exact hfin _ 5 s4 (by simp [Config.adv, c3, c1, hc]) rfl rfl rfl rfl

end Chaitin.Universal
