module

public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Computability.TuringMachine.StackTuringMachine

/-!
# Compiling TM2 machines: the machine-independent part

A TM2 machine (Mathlib's `Turing.TM2`) with stacks `K`, one stack alphabet `Γ`, labels `Λ` and
local state `σ` is compiled to register-machine code in which each stack `k` lives in register
`reg k` as the base-128 number `enc l` whose lowest digit is the top symbol. Symbols are the
digits `sym γ ∈ 1..127`, so the lowest digit is `0` exactly when the stack is empty.

The local state is resolved at compile time: there is one block for each pair (label, state),
numbered by `Spec.blk`, and `Spec.blocksOf` lists the blocks in that order. The encoding of
stacks, symbols and states is a `Stacks`; a `Spec` adds the layout of the blocks. A compiler for a
particular machine (`Chaitin.U2.Universal.TM2ToU2` for U2) supplies the code of a block.
-/

@[expose] public section

namespace Chaitin.Compile.TM2C

open Turing

/-! ## Stacks as numbers -/

variable {K Γ Λ σ : Type*}

/-- A stack as a base-128 number, top symbol lowest. -/
def enc (sym : Γ → Nat) : List Γ → Nat
  | [] => 0
  | γ :: l => sym γ + 128 * enc sym l

/-- `enc` reads the digits of the symbols in base 128, top first. -/
theorem enc_eq_ofDigits (sym : Γ → Nat) (l : List Γ) :
    enc sym l = Nat.ofDigits 128 (l.map sym) := by
  induction l with
  | nil => rfl
  | cons γ l ih => simp [enc, Nat.ofDigits_cons, ih]

/-- The lowest digit of a stack: `0` when it is empty. -/
def topCode (sym : Γ → Nat) : Option Γ → Nat
  | none => 0
  | some γ => sym γ

theorem enc_mod {sym : Γ → Nat} (hs : ∀ γ, sym γ < 128) (l : List Γ) :
    enc sym l % 128 = topCode sym l.head? := by
  cases l with
  | nil => rfl
  | cons γ l => simp [enc, topCode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hs γ)]

theorem enc_div {sym : Γ → Nat} (hs : ∀ γ, sym γ < 128) (l : List Γ) :
    enc sym l / 128 = enc sym l.tail := by
  cases l with
  | nil => simp [enc]
  | cons γ l =>
    simp only [enc, List.tail_cons]
    have := hs γ
    omega

theorem enc_cons {sym : Γ → Nat} (hs : ∀ γ, sym γ < 128) (γ : Γ) (l : List Γ) :
    enc sym l * 128 + sym γ % 128 = enc sym (γ :: l) := by
  simp only [enc, Nat.mod_eq_of_lt (hs γ)]; ring

/-! ## The compiler data -/

/-- How the machine's data is encoded: the register of each stack, the digit of each symbol,
and the local states, each of which gets its own blocks. -/
structure Stacks (K Γ σ : Type*) where
  /-- The register that holds stack `k`. -/
  reg : K → Nat
  /-- Every stack symbol. -/
  syms : List Γ
  /-- The base-128 digit of a stack symbol. -/
  sym : Γ → Nat
  /-- Every local state. -/
  states : List σ

/-- The assumptions on the encoding under which the compiled code simulates the machine. -/
structure Stacks.Valid (E : Stacks K Γ σ) : Prop where
  reg_inj : Function.Injective E.reg
  syms_complete : ∀ γ, γ ∈ E.syms
  sym_pos : ∀ γ, 0 < E.sym γ
  sym_lt : ∀ γ, E.sym γ < 128
  sym_inj : Function.Injective E.sym
  states_complete : ∀ v, v ∈ E.states

/-- The data the compiler needs besides the machine: the encoding, and the layout, that is the
labels that get blocks and the fragment indices of block 0 and of the code to run when the
machine halts. -/
structure Spec (K Γ Λ σ : Type*) extends Stacks K Γ σ where
  /-- The labels that get blocks. -/
  labels : List Λ
  /-- The fragment index of block 0. -/
  base : Nat
  /-- The fragment index of the code to run when the machine halts. -/
  onHalt : Nat

/-- The encoding is valid. -/
abbrev Spec.Valid (S : Spec K Γ Λ σ) : Prop := S.toStacks.Valid

theorem topCode_ne {S : Spec K Γ Λ σ} (hS : S.Valid) {o : Option Γ} {γ : Γ} (h : o ≠ some γ) :
    topCode S.sym o ≠ S.sym γ := by
  cases o with
  | none => have := hS.sym_pos γ; simp only [topCode]; omega
  | some γ' =>
    simp only [topCode]
    intro e
    exact h (by rw [hS.sym_inj e])

/-! ## Blocks and their layout -/

/-- The blocks `g l v`, in the order `Spec.blk` numbers them. -/
def Spec.blocksOf {α : Type*} (S : Spec K Γ Λ σ) (g : Λ → σ → α) : List α :=
  S.labels.flatMap fun l => S.states.map (g l)

theorem getElem?_flatMap_map {α β γ : Type*} (L : List α) (V : List β) (g : α → β → γ)
    (i j : Nat) (hi : i < L.length) (hj : j < V.length) :
    (L.flatMap fun a => V.map (g a))[i * V.length + j]? = some (g L[i] V[j]) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    cases i with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, List.flatMap_cons,
        List.getElem?_append_left (by simpa using hj)]
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
        List.getElem_cons_zero]
    | succ i =>
      rw [List.flatMap_cons, Nat.succ_mul, Nat.add_right_comm,
        List.getElem?_append_right (by simp)]
      simpa using ih i (by simpa using hi)

theorem Spec.length_blocksOf {α : Type*} (S : Spec K Γ Λ σ) (g : Λ → σ → α) :
    (S.blocksOf g).length = S.labels.length * S.states.length := by
  simp [Spec.blocksOf, List.length_flatMap, List.sum_replicate]

variable [DecidableEq Λ] [DecidableEq σ]

/-- The fragment index of the block for `(l, v)`. Pairs without a block go to block 0, so
every label is in range. -/
def Spec.blk (S : Spec K Γ Λ σ) (l : Λ) (v : σ) : Nat :=
  if l ∈ S.labels ∧ v ∈ S.states then
    S.base + S.labels.idxOf l * S.states.length + S.states.idxOf v
  else S.base

theorem Spec.blk_lt (S : Spec K Γ Λ σ) {l : Λ} {v : σ} (hl : l ∈ S.labels) (hv : v ∈ S.states) :
    S.blk l v - S.base < S.labels.length * S.states.length ∧ S.base ≤ S.blk l v := by
  have h1 := List.idxOf_lt_length_of_mem hl
  have h2 := List.idxOf_lt_length_of_mem hv
  simp only [Spec.blk, hl, hv, and_self, ↓reduceIte]
  refine ⟨?_, by omega⟩
  have : S.labels.idxOf l * S.states.length + S.states.length ≤
      S.labels.length * S.states.length := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  omega

theorem Spec.blocksOf_getElem? {α : Type*} (S : Spec K Γ Λ σ) (g : Λ → σ → α)
    {l : Λ} {v : σ} (hl : l ∈ S.labels) (hv : v ∈ S.states) :
    (S.blocksOf g)[S.blk l v - S.base]? = some (g l v) := by
  have h1 := List.idxOf_lt_length_of_mem hl
  have h2 := List.idxOf_lt_length_of_mem hv
  have hb : S.blk l v - S.base = S.labels.idxOf l * S.states.length + S.states.idxOf v := by
    simp only [Spec.blk, hl, hv, and_self, ↓reduceIte]; omega
  rw [hb, Spec.blocksOf, getElem?_flatMap_map _ _ _ _ _ h1 h2, List.getElem_idxOf h1,
    List.getElem_idxOf h2]

end Chaitin.Compile.TM2C
