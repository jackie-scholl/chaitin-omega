import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Array
import Chaitin.Computability.Output

/-!
# Primitive recursion helpers

Machine-independent facts used to show that a machine is effective: `Primcodable` arrays,
`sum_elim₂` (one level of a case split on a sum, keeping the context), `Primrec.finite_cases`
(a primitive recursive choice among finitely many cases), `foldlM_option` (a monadic fold in
`Option` as a plain fold), and `outDec_primrec`.
-/

section Upstream

variable {β : Type*} [Primcodable β]

instance : Primcodable (Array β) := Primcodable.ofEquiv _ (Equiv.arrayEquivList β)

theorem Primrec.array_toList : Primrec (@Array.toList β) :=
  Primrec.of_equiv (e := Equiv.arrayEquivList β)

theorem Primrec.list_toArray : Primrec (@List.toArray β) :=
  Primrec.of_equiv_symm (e := Equiv.arrayEquivList β)

theorem Primrec.array_getD (d : β) : Primrec₂ fun (a : Array β) (i : ℕ) => a.getD i d :=
  ((Primrec.list_getD d).comp (Primrec.array_toList.comp Primrec.fst) Primrec.snd).of_eq
    fun p => by simp [List.getD_eq_getElem?_getD]

theorem Primrec.array_getElem? : Primrec₂ fun (a : Array β) (i : ℕ) => a[i]? :=
  (Primrec.list_getElem?.comp (Primrec.array_toList.comp Primrec.fst) Primrec.snd).of_eq
    fun p => by simp

theorem Primrec.array_size : Primrec (@Array.size β) :=
  (Primrec.list_length.comp Primrec.array_toList).of_eq fun _ => rfl

theorem Primrec.array_setIfInBounds :
    Primrec₂ fun (a : Array β) (p : ℕ × β) => a.setIfInBounds p.1 p.2 :=
  (Primrec.list_toArray.comp (Primrec.list_set.comp (Primrec.array_toList.comp Primrec.fst)
    Primrec.snd)).of_eq fun p => by
      apply Array.toList_inj.1
      simp

theorem Primrec.nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

end Upstream

namespace Chaitin

open Primrec

variable {α σ : Type*} [Primcodable α] [Primcodable σ]

/-- One level of a case split on a sum, keeping the context `α`. -/
theorem sum_elim₂ {β γ : Type*} [Primcodable β] [Primcodable γ] {g : α → β → σ}
    {h : α → γ → σ} (hg : Primrec₂ g) (hh : Primrec₂ h) :
    Primrec₂ fun a (x : β ⊕ γ) => Sum.elim (g a) (h a) x :=
  (Primrec.sumCasesOn (g := fun p y => g p.1 y) (h := fun p y => h p.1 y) Primrec.snd
    (hg.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (hh.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).of_eq fun p => by
      rcases p with ⟨a, x | x⟩ <;> rfl

/-! ## Finite case splits -/

theorem _root_.Primrec.finite_cases {β : Type*} [Primcodable β] [Fintype β] [DecidableEq β] [Inhabited β]
    {F : β → α → σ} {g : α → β} (hg : Primrec g) (hF : ∀ b, Primrec (F b)) :
    Primrec fun a => F (g a) a := by
  have key : ∀ L : List β,
      Primrec fun a => L.foldr (fun b acc => if g a = b then F b a else acc) (F default a) := by
    intro L
    induction L with
    | nil => exact hF default
    | cons b L ih => exact Primrec.ite (Primrec.eq.comp hg (Primrec.const b)) (hF b) ih
  refine (key Finset.univ.toList).of_eq fun a => ?_
  have : ∀ L : List β, g a ∈ L →
      L.foldr (fun b acc => if g a = b then F b a else acc) (F default a) = F (g a) a := by
    intro L
    induction L with
    | nil => simp
    | cons b L ih =>
      intro h
      simp only [List.foldr_cons]
      split_ifs with hb
      · rw [hb]
      · exact ih ((List.mem_cons.1 h).resolve_left hb)
  exact this _ (Finset.mem_toList.2 (Finset.mem_univ _))

theorem foldlM_option {β γ : Type*} (f : β → γ → Option β) :
    ∀ (l : List γ) (o : Option β),
      l.foldl (fun o b => o.bind fun s => f s b) o = o.bind fun s => l.foldlM f s := by
  intro l
  induction l with
  | nil => intro o; cases o <;> rfl
  | cons b l ih =>
    intro o
    cases o with
    | none => simp only [List.foldl_cons, Option.bind_none]; rw [ih]; rfl
    | some s =>
      simp only [List.foldl_cons, Option.bind_some, List.foldlM_cons]
      rw [ih]; rfl

end Chaitin

namespace Chaitin.Random

open Chaitin.Universal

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
    rw [outDec_eq n]
    split
    · next h =>
      rw [List.getElem?_map, List.getElem?_range (by omega)]
      simp
    · rfl
  exact this.comp (Primrec.const ()) Primrec.id

end Chaitin.Random
