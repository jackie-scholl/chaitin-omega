import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Fintype.Fin
import Chaitin.Run
import Chaitin.ParseFacts

/-!
# Chaitin's Ω for `U`

`Ω = ∑_{w halts} 2^{-|w|}` over the halting bit strings `w`.

Main facts:
* `halts_prefixFree`: the domain of `U` is prefix-free.
* `kraft`: a prefix-free set of bit strings has mass at most `1`.
* `tail p`: the part of `Ω` coming from words that extend `p`; `tail_le_weight` bounds it by
  `2^{-|p|}`, and `tail_eq` splits it over the next bit.
* `tailOf S p`: the same for any set of words `S`, with the facts that need only `S`
  prefix-free; `tail` is `tailOf Halts`.
-/

open scoped ENNReal

namespace Chaitin

noncomputable section

def weight (w : Word) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ w.length

open Classical in
/-- The halting mass of the words extending `p`. -/
def tail (p : Word) : ℝ≥0∞ := ∑' u : Word, if Halts (p ++ u) then weight (p ++ u) else 0

/-- Chaitin's halting probability of `U`. -/
def Ω : ℝ≥0∞ := tail []

def PrefixFree {α : Type*} (S : List α → Prop) : Prop := ∀ u v, S u → S (u ++ v) → v = []

/-! ## Splitting a sum over strings by the first letter -/

theorem tsum_list {α : Type*} [Fintype α] (f : List α → ℝ≥0∞) :
    ∑' w, f w = f [] + ∑ a : α, ∑' u, f (a :: u) := by
  rw [tsum_eq_add_tsum_ite []]
  congr 1
  have hinj : Function.Injective (fun p : α × List α => p.1 :: p.2) := by
    intro x y h; simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2
  let g : List α → ℝ≥0∞ := fun w => if w = [] then 0 else f w
  have hsupp : Function.support g ⊆ Set.range (fun p : α × List α => p.1 :: p.2) := by
    intro w hw
    cases w with
    | nil => simp [g] at hw
    | cons a u => exact ⟨(a, u), rfl⟩
  have key := hinj.tsum_eq hsupp
  rw [tsum_prod', tsum_fintype] at key
  convert key.symm using 1
  · exact tsum_congr fun x => by congr
  · simp [g]

/-! ## Kraft's inequality over a finite alphabet

Over an alphabet of `k` letters, a string `w` weighs `k^{-|w|}`. For bits this is `weight`. -/

/-- The weight of a string over an alphabet of `Fintype.card α` letters. -/
def lweight {α : Type*} [Fintype α] (w : List α) : ℝ≥0∞ := (Fintype.card α : ℝ≥0∞)⁻¹ ^ w.length

open Classical in
theorem kraft_bounded {α : Type*} [Fintype α] (n : Nat) : ∀ S : List α → Prop, PrefixFree S →
    ∑' w, (if S w ∧ w.length ≤ n then lweight w else 0) ≤ 1 := by
  induction n with
  | zero =>
    intro S _
    rw [tsum_list]
    simp only [List.length_nil, le_refl, and_true, List.length_cons, Nat.le_zero,
      Nat.add_one_ne_zero, and_false, ite_false, tsum_zero, Finset.sum_const_zero, add_zero]
    split <;> simp [lweight]
  | succ n ih =>
    intro S hS
    rw [tsum_list]
    by_cases h0 : S []
    · have hrest : ∀ a u, ¬ S (a :: u) := fun a u h => by
        have := hS [] (a :: u) h0 h; simp at this
      simp [h0, hrest, lweight]
    · simp only [h0, false_and, ite_false, zero_add, List.length_cons, Nat.add_le_add_iff_right]
      calc ∑ a : α, ∑' u, (if S (a :: u) ∧ u.length ≤ n then lweight (a :: u) else 0)
          = ∑ a : α, (Fintype.card α : ℝ≥0∞)⁻¹ *
              ∑' u, (if S (a :: u) ∧ u.length ≤ n then lweight u else 0) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun u => ?_
            split <;> simp [lweight, pow_succ, mul_comm]
        _ ≤ ∑ _a : α, (Fintype.card α : ℝ≥0∞)⁻¹ * 1 := by
            refine Finset.sum_le_sum fun a _ => ?_
            gcongr
            exact ih (fun u => S (a :: u)) fun u v hu huv => hS (a :: u) v hu huv
        _ ≤ 1 := by
            simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            exact ENNReal.mul_inv_le_one _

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

open Classical in
theorem kraft_list {α : Type*} [Fintype α] (S : List α → Prop) (hS : PrefixFree S) :
    ∑' w, (if S w then lweight w else 0) ≤ 1 :=
  tsum_le_of_length_le fun n => kraft_bounded n S hS

theorem lweight_bool (w : Word) : lweight w = weight w := by
  simp [lweight, weight]

open Classical in
/-- Kraft's inequality for bit strings. -/
theorem kraft (S : Word → Prop) (hS : PrefixFree S) :
    ∑' w, (if S w then weight w else 0) ≤ 1 := by
  simpa [lweight_bool] using kraft_list S hS

theorem tsum_word (f : Word → ℝ≥0∞) :
    ∑' w, f w = f [] + (∑' u, f (false :: u) + ∑' u, f (true :: u)) := by
  rw [tsum_list, Fintype.sum_bool, add_comm (∑' u, f (true :: u))]

theorem weight_append (u v : Word) : weight (u ++ v) = weight u * weight v := by
  simp [weight, pow_add]

theorem weight_snoc (p : Word) (a : Bool) : weight (p ++ [a]) = weight p * 2⁻¹ := by
  simp [weight, pow_succ]

theorem pow_mul_inv_pow (r : Nat) : (2 : ℝ≥0∞) ^ r * 2⁻¹ ^ r = 1 := by
  rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

theorem pow_mul_mul_inv_pow (w : ℝ≥0∞) (r : Nat) : (2 : ℝ≥0∞) ^ r * (w * 2⁻¹ ^ r) = w := by
  rw [mul_left_comm, pow_mul_inv_pow, mul_one]

theorem two_pow_mul_inv_pow {n k : ℕ} (h : k ≤ n) : (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ k = 2 ^ (n - k) := by
  conv_lhs => rw [← Nat.sub_add_cancel h, pow_add, mul_assoc, pow_mul_inv_pow, mul_one]

theorem two_pow_mul_inv_pow' {n k : ℕ} (h : n ≤ k) : (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ k = 2⁻¹ ^ (k - n) := by
  conv_lhs => rw [← Nat.sub_add_cancel h, pow_add, mul_left_comm, pow_mul_inv_pow, mul_one]

theorem inv_pow_sub_le (a k : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ (a - k) ≤ 2 ^ k * 2⁻¹ ^ a := by
  rcases le_or_gt k a with h | h
  · rw [two_pow_mul_inv_pow' h]
  · rw [two_pow_mul_inv_pow h.le, show a - k = 0 by omega, pow_zero]
    exact one_le_pow₀ (by norm_num)

theorem le_of_inv_pow_le {a b : ℕ} (h : (2 : ℝ≥0∞)⁻¹ ^ a ≤ 2⁻¹ ^ b) : b ≤ a := by
  rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, ENNReal.inv_le_inv] at h
  exact (Nat.pow_le_pow_iff_right (show 1 < 2 by norm_num)).1 (by exact_mod_cast h)

/-! ## The domain of `U` is prefix-free -/

theorem halts_prefixFree : PrefixFree Halts := by
  intro w v ⟨P, d, hd, n, hn⟩ ⟨P', d', hd', m, hm⟩
  by_contra hv
  obtain ⟨rfl, rfl⟩ := decode_app hd hd'
  exact run_app_not_halt hv n _ hn m (by simpa [Program.start, Config.app] using hm)

/-! ## The mass of a set of words below a prefix

The facts about `tail` that need only a prefix-free set of words `S`, not `U`'s domain. `tail`
is `tailOf Halts`. -/

open Classical in
/-- The mass of the words of `S` that extend `p`. -/
def tailOf (S : Word → Prop) (p : Word) : ℝ≥0∞ :=
  ∑' u : Word, if S (p ++ u) then weight (p ++ u) else 0

theorem tail_eq_tailOf (p : Word) : tail p = tailOf Halts p := rfl

open Classical in
theorem tailOf_eq_weight_mul (S : Word → Prop) (p : Word) :
    tailOf S p = weight p * ∑' u, (if S (p ++ u) then weight u else 0) := by
  rw [tailOf, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun u => ?_
  split <;> simp [weight_append]

theorem tailOf_le_weight {S : Word → Prop} (hS : PrefixFree S) (p : Word) :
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
theorem tailOf_eq (S : Word → Prop) (p : Word) :
    tailOf S p =
      (if S p then weight p else 0) + (tailOf S (p ++ [false]) + tailOf S (p ++ [true])) := by
  rw [tailOf, tsum_word]
  simp [tailOf]

theorem tailOf_of_mem {S : Word → Prop} (hS : PrefixFree S) {p : Word} (h : S p) :
    tailOf S p = weight p := by
  classical
  rw [tailOf]
  rw [tsum_eq_single []]
  · simp [h]
  · intro u hu
    have : ¬ S (p ++ u) := fun h' => hu (hS p u h h')
    simp [this]

theorem tailOf_of_dead {S : Word → Prop} {p : Word} (h : ∀ u, ¬ S (p ++ u)) : tailOf S p = 0 := by
  classical
  simp [tailOf, h]

/-- A lower bound from explicit words of `S`. -/
theorem weight_le_tailOf_nil_of_finset {S : Word → Prop} (F : Finset Word) (hF : ∀ w ∈ F, S w) :
    ∑ w ∈ F, weight w ≤ tailOf S [] := by
  classical
  calc ∑ w ∈ F, weight w = ∑ w ∈ F, (if S w then weight w else 0) :=
        Finset.sum_congr rfl fun w hw => by simp [hF w hw]
    _ ≤ ∑' w, (if S w then weight w else 0) := sum_le_tsum _
    _ = tailOf S [] := by simp [tailOf]

/-! ## Bounds on `tail` -/

open Classical in
theorem tail_eq_weight_mul (p : Word) :
    tail p = weight p * ∑' u, (if Halts (p ++ u) then weight u else 0) :=
  tailOf_eq_weight_mul Halts p

theorem tail_le_weight (p : Word) : tail p ≤ weight p := tailOf_le_weight halts_prefixFree p

open Classical in
/-- Split the mass of the words extending `p` on the next bit. -/
theorem tail_eq (p : Word) :
    tail p = (if Halts p then weight p else 0) + (tail (p ++ [false]) + tail (p ++ [true])) :=
  tailOf_eq Halts p

theorem tail_of_halts {p : Word} (h : Halts p) : tail p = weight p :=
  tailOf_of_mem halts_prefixFree h

theorem tail_of_dead {p : Word} (h : ∀ u, ¬ Halts (p ++ u)) : tail p = 0 := tailOf_of_dead h

/-- A lower bound from explicit halting words. -/
theorem weight_le_omega_of_finset (F : Finset Word) (hF : ∀ w ∈ F, Halts w) :
    ∑ w ∈ F, weight w ≤ Ω := weight_le_tailOf_nil_of_finset F hF

end

end Chaitin
