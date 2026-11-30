module

public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# List, array and digit facts

Small facts about `List.foldr`, `List.foldl`, membership in an append, `Array.getD` and digits in
a mixed radix, used by the soundness proofs of U2's explorers and missing from Mathlib and
Batteries.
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

/-! ## Mixed radix -/

/-- The two digits of `a * B + b` in radix `B`. -/
theorem mixed_radix_two {a b B : Nat} (hb : b < B) : (a * B + b) / B = a ∧ (a * B + b) % B = b :=
  ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]⟩

/-- The three digits of `(a * B + b) * C + c` in the mixed radix `(·, B, C)`. -/
theorem mixed_radix {a b c B C : Nat} (hb : b < B) (hc : c < C) :
    ((a * B + b) * C + c) / (B * C) = a ∧ ((a * B + b) * C + c) / C % B = b ∧
      ((a * B + b) * C + c) % C = c := by
  obtain ⟨h1, h2⟩ := mixed_radix_two (a := a * B + b) hc
  obtain ⟨h3, h4⟩ := mixed_radix_two (a := a) hb
  refine ⟨?_, by rw [h1, h4], h2⟩
  rw [Nat.mul_comm B C, ← Nat.div_div_eq_div_mul, h1, h3]

theorem mixed_radix_two_inj {n i j i' j' : Nat} (hj : j < n) (hj' : j' < n)
    (h : i * n + j = i' * n + j') : i = i' ∧ j = j' := by
  obtain ⟨h1, h2⟩ := mixed_radix_two (a := i) hj
  obtain ⟨h1', h2'⟩ := mixed_radix_two (a := i') hj'
  exact ⟨by rw [← h1, h, h1'], by rw [← h2, h, h2']⟩

theorem mixed_radix_two_lt {n i j : Nat} (hi : i < n) (hj : j < n) : i * n + j < n * n := by
  have : i * n + n ≤ n * n := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n hi
  omega

end Chaitin
