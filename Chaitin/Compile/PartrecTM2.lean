module

public import Mathlib.Computability.TuringMachine.ToPartrec
public import Chaitin.Compile.TM2
public import Chaitin.Computability.Words

/-!
# The `PartrecToTM2` machine as compiler input

Universal programs run Mathlib's `PartrecToTM2` machine for a `ToPartrec.Code`, laid out by
`specAt`:

* **Input.** The stack `main` holds `trList [n]` for input `n`, as the number
  `enc symΓ (trList [n])`.
* **Output.** `outVal m = enc symΓ (trList [m])`: the base-128 number whose digits, lowest
  first, are `4` or `3` for the binary digits of `m` (lowest first), then `2` (`outVal_eq`).
* **Registers.** `a b c d` hold the machine's stacks `main rev aux stack` (`regK`).
* **Prefixes.** Appending a bit to the prefix `p` (as `prefixNum p`, `Chaitin.Computability.Words`)
  is a push on the stack `trList [prefixNum p]` (`enc_prefixNum`).
-/

@[expose] public section

namespace Chaitin.Compile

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
  | zero => rw [hn] at h; simp only [Num.cast_zero'] at h; subst h; simp [trNum]
  | pos p => rw [hn, Num.cast_pos] at h; rw [trNum, trPosNum_eq, h]

theorem symΓ_lt (x : Γ') : symΓ x < 128 := by cases x <;> decide

theorem outVal_mod (m : ℕ) : outVal m % 128 = 2 ↔ m = 0 := by
  rw [outVal, enc_mod symΓ_lt, trList, trNat_eq]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rcases eq_or_ne k 0 with rfl | hk
    · simp [topCode, symΓ]
    · rw [Nat.bit0_bits k hk]; simp [topCode, symΓ, bitΓ, hk]
  · rw [Nat.bit1_bits]; simp [topCode, symΓ, bitΓ]

theorem outVal_zero : outVal 0 = 2 := by
  simp [outVal, trList, trNat_eq, enc, symΓ]

theorem outVal_ne_two {m : ℕ} (hm : m ≠ 0) : outVal m ≠ 2 := fun h =>
  hm ((outVal_mod m).1 (by rw [h]))

theorem trList_push (N : ℕ) (b : Bool) (hN : 1 ≤ N) :
    enc symΓ (trList [2 * N + b.toNat]) =
      enc symΓ (trList [N]) * 128 + symΓ (bitΓ b) % 128 := by
  rw [enc_cons symΓ_lt]
  simp only [trList, trNat_eq]
  cases b
  · simp [Nat.bit0_bits N (by omega), bitΓ]
  · simp [bitΓ]

/-! ## The layout for a `ToPartrec.Code` -/

/-- Every local state of the machine: no symbol, or one of the four. -/
def statesΓ : List (Option Γ') := [none, some .consₗ, some .cons, some .bit0, some .bit1]

/-! ## The labels as a list

`trStmts₁`, `codeSupp'`, `contSupp` and `codeSupp` of `PartrecToTM2` give finite sets of labels;
these copies give lists, so that the compiled program is computable. -/

/-- The labels of `trStmts₁ q`. -/
def trStmtsL : Λ' → List Λ'
  | Q@(Λ'.move _ _ _ q) => Q :: trStmtsL q
  | Q@(Λ'.push _ _ q) => Q :: trStmtsL q
  | Q@(Λ'.read q) => Q :: statesΓ.flatMap fun s => trStmtsL (q s)
  | Q@(Λ'.clear _ _ q) => Q :: trStmtsL q
  | Q@(Λ'.copy q) => Q :: trStmtsL q
  | Q@(Λ'.succ q) => Q :: unrev q :: trStmtsL q
  | Q@(Λ'.pred q₁ q₂) => Q :: (trStmtsL q₁ ++ unrev q₂ :: trStmtsL q₂)
  | Q@(Λ'.ret _) => [Q]

theorem mem_statesΓ (s : Option Γ') : s ∈ statesΓ := by
  rcases s with _ | (_ | _ | _ | _) <;> simp [statesΓ]

theorem mem_trStmtsL {q l : Λ'} : l ∈ trStmtsL q ↔ l ∈ trStmts₁ q := by
  induction q with
  | read q ih => simp [trStmtsL, trStmts₁, ih, mem_statesΓ]
  | pred q₁ q₂ ih₁ ih₂ => simp [trStmtsL, trStmts₁, ih₁, ih₂]; tauto
  | _ => simp_all [trStmtsL, trStmts₁]

/-- The labels of `codeSupp' c k`. -/
def codeSuppL' : ToPartrec.Code → Cont' → List Λ'
  | c@ToPartrec.Code.zero', k => trStmtsL (trNormal c k)
  | c@ToPartrec.Code.succ, k => trStmtsL (trNormal c k)
  | c@ToPartrec.Code.tail, k => trStmtsL (trNormal c k)
  | c@(ToPartrec.Code.cons f fs), k =>
    trStmtsL (trNormal c k) ++
      (codeSuppL' f (Cont'.cons₁ fs k) ++
        (trStmtsL
            (move₂ (fun _ => false) .main .aux <|
              move₂ (fun s => s = Γ'.consₗ) .stack .main <|
                move₂ (fun _ => false) .aux .stack <| trNormal fs (Cont'.cons₂ k)) ++
          (codeSuppL' fs (Cont'.cons₂ k) ++ trStmtsL (head .stack <| Λ'.ret k))))
  | c@(ToPartrec.Code.comp f g), k =>
    trStmtsL (trNormal c k) ++
      (codeSuppL' g (Cont'.comp f k) ++ (trStmtsL (trNormal f k) ++ codeSuppL' f k))
  | c@(ToPartrec.Code.case f g), k =>
    trStmtsL (trNormal c k) ++ (codeSuppL' f k ++ codeSuppL' g k)
  | c@(ToPartrec.Code.fix f), k =>
    trStmtsL (trNormal c k) ++
      (codeSuppL' f (Cont'.fix f k) ++
        (trStmtsL (Λ'.clear natEnd .main <| trNormal f (Cont'.fix f k)) ++ [Λ'.ret k]))

theorem mem_codeSuppL' {c : ToPartrec.Code} {k : Cont'} {l : Λ'} :
    l ∈ codeSuppL' c k ↔ l ∈ codeSupp' c k := by
  induction c generalizing k with
  | _ =>
    simp only [codeSuppL', codeSupp', List.mem_append, List.mem_cons, List.mem_nil_iff,
      Finset.mem_union, Finset.mem_singleton, mem_trStmtsL, or_false, *]

/-- The labels of `contSupp k`. -/
def contSuppL : Cont' → List Λ'
  | Cont'.cons₁ fs k =>
    trStmtsL
        (move₂ (fun _ => false) .main .aux <|
          move₂ (fun s => s = Γ'.consₗ) .stack .main <|
            move₂ (fun _ => false) .aux .stack <| trNormal fs (Cont'.cons₂ k)) ++
      (codeSuppL' fs (Cont'.cons₂ k) ++ (trStmtsL (head .stack <| Λ'.ret k) ++ contSuppL k))
  | Cont'.cons₂ k => trStmtsL (head .stack <| Λ'.ret k) ++ contSuppL k
  | Cont'.comp f k => codeSuppL' f k ++ contSuppL k
  | Cont'.fix f k => codeSuppL' (ToPartrec.Code.fix f) k ++ contSuppL k
  | Cont'.halt => []

theorem mem_contSuppL {k : Cont'} {l : Λ'} : l ∈ contSuppL k ↔ l ∈ contSupp k := by
  induction k with
  | halt => simp [contSuppL, contSupp]
  | _ =>
    simp only [contSuppL, contSupp, List.mem_append, Finset.mem_union, mem_trStmtsL,
      mem_codeSuppL', *]

/-- The labels of `codeSupp c k`, without repetitions. -/
def codeSuppL (c : ToPartrec.Code) (k : Cont') : List Λ' := (codeSuppL' c k ++ contSuppL k).dedup

theorem mem_codeSuppL {c : ToPartrec.Code} {k : Cont'} {l : Λ'} :
    l ∈ codeSuppL c k ↔ l ∈ codeSupp c k := by
  simp [codeSuppL, codeSupp, mem_codeSuppL', mem_contSuppL]

/-- The encoding of the machine's stacks and states. -/
def stacksΓ : Stacks K' Γ' (Option Γ') where
  reg := regK
  syms := [.consₗ, .cons, .bit0, .bit1]
  sym := symΓ
  states := statesΓ

theorem stacksΓ_valid : stacksΓ.Valid where
  reg_inj := by intro a b h; cases a <;> cases b <;> simp_all [stacksΓ, regK]
  syms_complete := by intro γ; cases γ <;> simp [stacksΓ]
  sym_pos := by intro γ; cases γ <;> simp [stacksΓ, symΓ]
  sym_lt := symΓ_lt
  sym_inj := by intro a b h; cases a <;> cases b <;> simp_all [stacksΓ, symΓ]
  states_complete := mem_statesΓ

/-- The compiler's data for code `c`, with block 0 at fragment `base` and halting going to
fragment `onHalt`. -/
def specAt (c : ToPartrec.Code) (base onHalt : ℕ) : Spec K' Γ' Λ' (Option Γ') where
  toStacks := stacksΓ
  labels := codeSuppL c Cont'.halt
  base := base
  onHalt := onHalt

/-- The layout `specAt` meets the compiler's conditions. -/
theorem specAt_valid (c : ToPartrec.Code) (base onHalt : ℕ) : (specAt c base onHalt).Valid :=
  stacksΓ_valid

/-! ## The output -/

/-- The digits `4` (for `1`) and `3` (for `0`) of the bits `l`, lowest first, then `2`. -/
def bitDigits (l : List Bool) : ℕ := l.foldr (fun b v => (if b then 4 else 3) + 128 * v) 2

/-- The number with binary digits `l`, lowest first. -/
def ofBits (l : List Bool) : ℕ := l.foldr (fun b n => b.toNat + 2 * n) 0

theorem ofBits_bits (m : ℕ) : ofBits m.bits = m := by
  induction m using Nat.binaryRec' with
  | zero => rfl
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, ofBits, List.foldr_cons, ← ofBits, ih, Nat.bit_val,
      Nat.add_comm]

theorem enc_bits (l : List Bool) : enc symΓ (l.map bitΓ ++ [Γ'.cons]) = bitDigits l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, List.cons_append, bitDigits, List.foldr_cons, enc] at ih ⊢
    rw [ih]
    cases b <;> rfl

theorem outVal_eq (m : ℕ) : outVal m = bitDigits m.bits := by
  rw [outVal, show trList [m] = trNat m ++ [Γ'.cons] by simp [trList], trNat_eq, enc_bits]

theorem enc_prefixNum (p : List Bool) (b : Bool) :
    enc symΓ (trList [prefixNum (p ++ [b])]) =
      enc symΓ (trList [prefixNum p]) * 128 + symΓ (bitΓ b) % 128 := by
  rw [prefixNum_append, trList_push _ _ (one_le_prefixNum p)]

theorem enc_prefixNum_nil : enc symΓ (trList [prefixNum []]) = 260 := by
  simp [prefixNum,trList, trNat_eq, enc, symΓ, bitΓ]

/-- The number of blocks of the compiled machine for `c`. -/
def nblk (c : ToPartrec.Code) : ℕ := (codeSuppL c Cont'.halt).length * statesΓ.length

theorem length_blocksOf_specAt {α : Type} (c : ToPartrec.Code) (b h : ℕ)
    (g : Λ' → Option Γ' → α) :
    ((specAt c b h).blocksOf g).length = nblk c :=
  (Spec.length_blocksOf _ g).trans rfl

theorem supports_specAt (c : ToPartrec.Code) (b h : ℕ) :
    ∀ l ∈ (specAt c b h).labels, TM2.SupportsStmt (specAt c b h).labels.toFinset (tr l) := by
  intro l hl
  have e : (specAt c b h).labels.toFinset = codeSupp c Cont'.halt := by
    ext l; simp [specAt, mem_codeSuppL]
  rw [e]
  exact (tr_supports c Cont'.halt).2 l (mem_codeSuppL.1 hl)

/-- The machine's first label has a block. -/
theorem init_mem_labels (c : ToPartrec.Code) (b h : ℕ) :
    trNormal c Cont'.halt ∈ (specAt c b h).labels :=
  mem_codeSuppL.2 (codeSupp_self c Cont'.halt (trStmts₁_self _))

end Chaitin.Compile
