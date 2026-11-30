module

public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# List and array facts

Small facts about `List.foldr`, `List.foldl`, membership in an append and `Array.getD`, used by
the soundness proofs of U2's explorers and missing from Mathlib and Batteries.
-/

@[expose] public section

namespace Chaitin

/-- A `foldr` of sums, as the explorers write their sums, is a list sum. -/
theorem foldr_add_eq_sum {α M : Type} [AddMonoid M] (l : List α) (f : α → M) (z : M) :
    l.foldr (fun c acc => f c + acc) z = (l.map f).sum + z := by
  induction l with
  | nil => simp
  | cons c l ih => simp [ih, add_assoc]

theorem foldr_mono {α : Type} (l : List α) {f g : α → Nat} (h : ∀ c, f c ≤ g c) :
    (l.foldr (init := 0) fun c acc => f c + acc) ≤ l.foldr (init := 0) fun c acc => g c + acc := by
  induction l with
  | nil => simp
  | cons c l ih => simp only [List.foldr_cons]; exact Nat.add_le_add (h c) ih

/-- An invariant of each step of a `foldl` over `0, …, n - 1` holds at its end. -/
theorem foldl_range'_inv {β : Type} {n : Nat} (Q : Nat → β → Prop) (f : β → Nat → β) {b0 : β}
    (h0 : Q 0 b0) (hf : ∀ m b, m < n → Q m b → Q (m + 1) (f b m)) :
    Q n ((List.range' 0 n).foldl f b0) := by
  suffices ∀ k, k ≤ n → Q k ((List.range' 0 k).foldl f b0) from this n (Nat.le_refl n)
  intro k
  induction k with
  | zero => intro _; exact h0
  | succ k ih =>
    intro hk
    rw [List.range'_concat, List.foldl_append]
    simpa using hf k _ (by omega) (ih (by omega))

theorem exists_mem_append_left {α : Type} {X Y : List α} {R : α → Prop} (h : ∃ a ∈ X, R a) :
    ∃ a ∈ X ++ Y, R a := by
  obtain ⟨a, ha, hr⟩ := h
  exact ⟨a, List.mem_append_left _ ha, hr⟩

theorem exists_mem_append_right {α : Type} {X Y : List α} {R : α → Prop} (h : ∃ a ∈ Y, R a) :
    ∃ a ∈ X ++ Y, R a := by
  obtain ⟨a, ha, hr⟩ := h
  exact ⟨a, List.mem_append_right _ ha, hr⟩

theorem getD_of_size_le {α : Type} {v : Array α} {j : Nat} {d : α} (h : v.size ≤ j) :
    v.getD j d = d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

theorem getD_setIfInBounds_some {α : Type} {rel : Array (Option α)} {k k' : Nat}
    {e : Option α} {z : α} (h : (rel.setIfInBounds k e).getD k' none = some z) :
    (k = k' ∧ e = some z) ∨ (k ≠ k' ∧ rel.getD k' none = some z) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at h ⊢
  split_ifs at h with h1 h2
  · exact .inl ⟨h1, by simpa using h⟩
  · cases h
  · exact .inr ⟨h1, h⟩

end Chaitin
