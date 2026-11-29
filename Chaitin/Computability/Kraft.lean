import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.InformationTheory.Coding.Kraft

/-!
# Prefix-free sets of words and Kraft's inequality

Facts about bit strings that hold for any machine:

* `weight w = 2^{-|w|}`, and `PrefixFree S`: no word of `S` is a proper prefix of another.
* `kraft`: a prefix-free set of bit strings has mass at most `1`. `PrefixFree S` is Mathlib's
  `InformationTheory.IsPrefixFree` (`prefixFree_iff`), and the proof is Mathlib's Kraft
  inequality.
* `tailOf S p`: the mass of the words of `S` that extend `p`, bounded by `weight p` when `S` is
  prefix-free (`tailOf_le_weight`) and split over the next bit by `tailOf_eq`.
-/

open scoped ENNReal

namespace Chaitin

noncomputable section

/-- The weight `2^{-|w|}` of a word: the measure of the sequences that start with `w`. -/
def weight (w : List Bool) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ w.length

/-- No word of `S` is a proper prefix of another. -/
def PrefixFree {α : Type*} (S : List α → Prop) : Prop := ∀ u v, S u → S (u ++ v) → v = []

theorem prefixFree_iff {α : Type*} {S : List α → Prop} :
    PrefixFree S ↔ InformationTheory.IsPrefixFree {w | S w} := by
  constructor
  · rintro h x hx _ hy ⟨v, rfl⟩
    rw [h x v hx hy, List.append_nil]
  · intro h u v hu huv
    simpa using h u hu (u ++ v) huv (List.prefix_append u v)

open Classical in
/-- **Kraft's inequality** for bit strings, from Mathlib's
`InformationTheory.IsPrefixFree.finsetSum_one_div_card_pow_length_le_one`. -/
theorem kraft (S : List Bool → Prop) (hS : PrefixFree S) :
    ∑' w, (if S w then weight w else 0) ≤ 1 := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have hF : InformationTheory.IsPrefixFree ((F.filter S : Finset (List Bool)) : Set (List Bool)) :=
    (prefixFree_iff.1 hS).anti fun w hw => (Finset.mem_filter.1 hw).2
  have h := hF.finsetSum_one_div_card_pow_length_le_one
  rw [← Finset.sum_filter, ← ENNReal.ofReal_one]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [weight, ENNReal.ofReal_pow (by positivity)]
  rw [Fintype.card_bool, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

open Classical in
/-- A sum over strings that is bounded on the strings of length at most `n`, for every `n`, is
bounded. -/
theorem tsum_le_of_length_le {α : Type*} {S : List α → Prop} {g : List α → ℝ≥0∞} {x : ℝ≥0∞}
    (h : ∀ n, ∑' w, (if S w ∧ w.length ≤ n then g w else 0) ≤ x) :
    ∑' w, (if S w then g w else 0) ≤ x := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  calc ∑ w ∈ F, (if S w then g w else 0)
      = ∑ w ∈ F, (if S w ∧ w.length ≤ F.sup List.length then g w else 0) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have : w.length ≤ F.sup List.length := Finset.le_sup (f := List.length) hw
        simp [this]
    _ ≤ _ := sum_le_tsum _
    _ ≤ x := h _

/-- Split a sum over bit strings on the first bit. -/
theorem tsum_word (f : List Bool → ℝ≥0∞) :
    ∑' w, f w = f [] + (∑' u, f (false :: u) + ∑' u, f (true :: u)) := by
  rw [tsum_eq_add_tsum_ite []]
  congr 1
  have hinj : Function.Injective (fun p : Bool × List Bool => p.1 :: p.2) := by
    intro x y h; simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2
  let g : List Bool → ℝ≥0∞ := fun w => if w = [] then 0 else f w
  have hsupp : Function.support g ⊆ Set.range (fun p : Bool × List Bool => p.1 :: p.2) := by
    intro w hw
    cases w with
    | nil => simp [g] at hw
    | cons a u => exact ⟨(a, u), rfl⟩
  have key := hinj.tsum_eq hsupp
  rw [tsum_prod', tsum_fintype, Fintype.sum_bool] at key
  convert key.symm using 1
  · exact tsum_congr fun x => by congr
  · simp [g, add_comm]

theorem weight_append (u v : List Bool) : weight (u ++ v) = weight u * weight v := by
  simp [weight, pow_add]

theorem weight_snoc (p : List Bool) (a : Bool) : weight (p ++ [a]) = weight p * 2⁻¹ := by
  simp [weight, pow_succ]

theorem pow_mul_inv_pow (r : Nat) : (2 : ℝ≥0∞) ^ r * 2⁻¹ ^ r = 1 := by
  rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

theorem pow_mul_mul_inv_pow (w : ℝ≥0∞) (r : Nat) : (2 : ℝ≥0∞) ^ r * (w * 2⁻¹ ^ r) = w := by
  rw [mul_left_comm, pow_mul_inv_pow, mul_one]

theorem two_pow_mul_inv_pow {n k : ℕ} (h : k ≤ n) : (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ k = 2 ^ (n - k) := by
  conv_lhs => rw [← Nat.sub_add_cancel h, pow_add, mul_assoc, pow_mul_inv_pow, mul_one]

theorem two_pow_mul_inv_pow' {n k : ℕ} (h : n ≤ k) :
    (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ k = 2⁻¹ ^ (k - n) := by
  conv_lhs => rw [← Nat.sub_add_cancel h, pow_add, mul_left_comm, pow_mul_inv_pow, mul_one]

theorem inv_pow_sub_le (a k : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ (a - k) ≤ 2 ^ k * 2⁻¹ ^ a := by
  rcases le_or_gt k a with h | h
  · rw [two_pow_mul_inv_pow' h]
  · rw [two_pow_mul_inv_pow h.le, show a - k = 0 by omega, pow_zero]
    exact one_le_pow₀ (by norm_num)

theorem le_of_inv_pow_le {a b : ℕ} (h : (2 : ℝ≥0∞)⁻¹ ^ a ≤ 2⁻¹ ^ b) : b ≤ a := by
  rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, ENNReal.inv_le_inv] at h
  exact (Nat.pow_le_pow_iff_right (show 1 < 2 by norm_num)).1 (by exact_mod_cast h)

/-! ## The mass of a set of words below a prefix -/

open Classical in
/-- The mass of the words of `S` that extend `p`. -/
def tailOf (S : List Bool → Prop) (p : List Bool) : ℝ≥0∞ :=
  ∑' u : List Bool, if S (p ++ u) then weight (p ++ u) else 0

open Classical in
theorem tailOf_eq_weight_mul (S : List Bool → Prop) (p : List Bool) :
    tailOf S p = weight p * ∑' u, (if S (p ++ u) then weight u else 0) := by
  rw [tailOf, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun u => ?_
  split <;> simp [weight_append]

theorem tailOf_le_weight {S : List Bool → Prop} (hS : PrefixFree S) (p : List Bool) :
    tailOf S p ≤ weight p := by
  rw [tailOf_eq_weight_mul]
  calc weight p * _ ≤ weight p * 1 := by
        gcongr
        refine kraft (fun u => S (p ++ u)) ?_
        intro u v hu huv
        exact hS (p ++ u) v hu (by simpa using huv)
    _ = weight p := mul_one _

open Classical in
/-- Split the mass of the words extending `p` on the next bit. -/
theorem tailOf_eq (S : List Bool → Prop) (p : List Bool) :
    tailOf S p =
      (if S p then weight p else 0) + (tailOf S (p ++ [false]) + tailOf S (p ++ [true])) := by
  rw [tailOf, tsum_word]
  simp [tailOf]

theorem tailOf_of_mem {S : List Bool → Prop} (hS : PrefixFree S) {p : List Bool} (h : S p) :
    tailOf S p = weight p := by
  classical
  rw [tailOf]
  rw [tsum_eq_single []]
  · simp [h]
  · intro u hu
    have : ¬ S (p ++ u) := fun h' => hu (hS p u h h')
    simp [this]

theorem tailOf_of_dead {S : List Bool → Prop} {p : List Bool} (h : ∀ u, ¬ S (p ++ u)) :
    tailOf S p = 0 := by
  classical
  simp [tailOf, h]

/-- A lower bound from explicit words of `S`. -/
theorem weight_le_tailOf_nil_of_finset {S : List Bool → Prop} (F : Finset (List Bool))
    (hF : ∀ w ∈ F, S w) :
    ∑ w ∈ F, weight w ≤ tailOf S [] := by
  classical
  calc ∑ w ∈ F, weight w = ∑ w ∈ F, (if S w then weight w else 0) :=
        Finset.sum_congr rfl fun w hw => by simp [hF w hw]
    _ ≤ ∑' w, (if S w then weight w else 0) := sum_le_tsum _
    _ = tailOf S [] := by simp [tailOf]

/-- A prefix-free set `S` has mass below `1` when it leaves room for a word `w`: no prefix of `w`
and no extension of `w` is in `S`. -/
theorem tailOf_nil_lt_one {S : List Bool → Prop} (hS : PrefixFree S) {w : List Bool}
    (hpre : ∀ u v, u ++ v = w → ¬ S u) (hext : ∀ v, ¬ S (w ++ v)) : tailOf S [] < 1 := by
  classical
  let S' : List Bool → Prop := fun u => S u ∨ u = w
  have hS' : PrefixFree S' := by
    rintro u v (hu | rfl) (huv | huv)
    · exact hS u v hu huv
    · exact absurd hu (hpre u v huv)
    · exact absurd huv (hext v)
    · simpa using huv
  have hw : ¬ S w := by simpa using hext []
  have hsplit : ∀ u, (if S' u then weight u else 0) =
      (if S u then weight u else 0) + (if u = w then weight u else 0) := by
    intro u
    by_cases hu : u = w
    · subst hu; simp [S', hw]
    · simp [S', hu]
  have heq : tailOf S [] + weight w = ∑' u, (if S' u then weight u else 0) := by
    rw [tsum_congr hsplit, tsum_add, tsum_ite_eq]
    simp [tailOf]
  have hle : tailOf S [] + weight w ≤ 1 := by rw [heq]; convert kraft S' hS'
  have hT : tailOf S [] ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((tailOf_le_weight hS []).trans (by simp [weight]))
  exact lt_of_lt_of_le (ENNReal.lt_add_right hT (by simp [weight])) hle

end

end Chaitin
