import Mathlib.Probability.ProductMeasure
import Chaitin.Computability.Random

/-!
# `coverMeasure` is the fair-coin measure

`Random.lean` defines Martin-Löf tests without measure theory: `coverMeasure S` is the total
weight of the minimal words of `S`. This module checks that definition against Mathlib. `cantor`
is the product of fair coins on `ℕ → Bool` (`Measure.infinitePi`). The sequences starting with
a word `w` have measure `weight w` (`cantor_cyl`), and `coverMeasure S` is the measure of the
sequences with a prefix in `S` (`coverMeasure_eq`). So `MLTest` and `MLRandom` are the textbook
notions, and `MLTest.ofCantor` builds a test from a bound on the product measure.
-/

open MeasureTheory
open scoped ENNReal

namespace Chaitin.Random

open Chaitin

/-- A fair coin. -/
noncomputable def coin : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure coin :=
  ⟨by
    simp only [coin, smul_apply, Measure.count_univ, smul_eq_mul, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

theorem coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by simp [coin]

/-- The fair-coin measure on Cantor space. -/
noncomputable def cantor : Measure (ℕ → Bool) := Measure.infinitePi fun _ => coin

/-- The sequences starting with `w`. -/
def cyl (w : List Bool) : Set (ℕ → Bool) := {x | prefixOf x w.length = w}

theorem cyl_eq_pi (w : List Bool) :
    cyl w = Set.pi (Finset.range w.length : Set ℕ) fun i => {w.getD i false} := by
  ext x
  simp only [cyl, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio,
    Set.mem_singleton_iff]
  constructor
  · rintro h i hi
    rw [← h]
    simp [prefixOf, hi]
  · intro h
    refine List.ext_getElem (length_prefixOf _ _) fun i h1 h2 => ?_
    simp [prefixOf, h i h2, h2]

theorem measurableSet_cyl (w : List Bool) : MeasurableSet (cyl w) := by
  rw [cyl_eq_pi]
  exact MeasurableSet.pi (Set.to_countable _) fun _ _ => MeasurableSet.of_discrete

theorem cantor_cyl (w : List Bool) : cantor (cyl w) = weight w := by
  rw [cyl_eq_pi, cantor, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete]
  simp [coin_singleton, weight]

/-- A prefix of `x` with a shorter prefix in `S` is not minimal. -/
theorem not_minimal_prefixOf {S : List Bool → Prop} {x : ℕ → Bool} {m n : ℕ} (h : m < n)
    (hm : S (prefixOf x m)) : ¬ MinimalPrefix S (prefixOf x n) := fun hn =>
  hn.2 (prefixOf x m) ((prefixOf x n).drop m)
    (by rw [← take_prefixOf x h.le, List.take_append_drop])
    (by simp [List.drop_eq_nil_iff, length_prefixOf, h]) hm

theorem minimal_prefixOf_find {S : List Bool → Prop} {x : ℕ → Bool}
    [DecidablePred fun n => S (prefixOf x n)] (h : ∃ n, S (prefixOf x n)) :
    MinimalPrefix S (prefixOf x (Nat.find h)) := by
  refine ⟨Nat.find_spec h, fun u v huv hv hu => ?_⟩
  have hlen : u.length < Nat.find h := by
    have := congrArg List.length huv
    rw [List.length_append, length_prefixOf] at this
    have := List.length_pos_of_ne_nil hv
    omega
  have hu' : prefixOf x u.length = u := by
    have := congrArg (List.take u.length) huv
    rwa [List.take_left, take_prefixOf _ hlen.le, eq_comm] at this
  exact Nat.find_min h hlen (hu'.symm ▸ hu)

/-- **Adequacy of `coverMeasure`.** The weight of the minimal words of `S` is the fair-coin
measure of the sequences with a prefix in `S`. -/
theorem coverMeasure_eq (S : List Bool → Prop) :
    coverMeasure S = cantor {x | ∃ n, S (prefixOf x n)} := by
  classical
  have hU : {x | ∃ n, S (prefixOf x n)} = ⋃ w ∈ {w | MinimalPrefix S w}, cyl w := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, cyl, exists_prop]
    constructor
    · intro h
      exact ⟨_, minimal_prefixOf_find h, by rw [length_prefixOf]⟩
    · rintro ⟨w, hw, hx⟩
      exact ⟨w.length, by rw [hx]; exact hw.1⟩
  have hd : Set.PairwiseDisjoint {w | MinimalPrefix S w} cyl := by
    intro w hw w' hw' hne
    refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    simp only [cyl, Set.mem_ofPred_eq] at hx hx' hw hw'
    rw [← hx] at hw
    rw [← hx'] at hw'
    rcases lt_trichotomy w.length w'.length with h | h | h
    · exact absurd hw' (not_minimal_prefixOf h hw.1)
    · rw [← hx, ← hx', h]
    · exact absurd hw (not_minimal_prefixOf h hw'.1)
  rw [hU, measure_biUnion (Set.to_countable _) hd fun w _ => measurableSet_cyl w,
    tsum_subtype {w | MinimalPrefix S w} fun w => cantor (cyl w), coverMeasure]
  refine tsum_congr fun w => ?_
  simp [Set.indicator_apply, cantor_cyl]

/-- Level `k` of a Martin-Löf test has fair-coin measure at most `2^{-k}`. -/
theorem MLTest.cantor_le (T : MLTest) (k : ℕ) :
    cantor {x | ∃ n, T.V k (prefixOf x n)} ≤ 2⁻¹ ^ k :=
  coverMeasure_eq (T.V k) ▸ T.small k

/-- A uniformly c.e. family whose `k`-th level has fair-coin measure at most `2^{-k}` is a
Martin-Löf test. -/
def MLTest.ofCantor (V : ℕ → List Bool → Prop) (re : REPred fun p : ℕ × List Bool => V p.1 p.2)
    (small : ∀ k, cantor {x | ∃ n, V k (prefixOf x n)} ≤ 2⁻¹ ^ k) : MLTest :=
  ⟨V, re, fun k => (coverMeasure_eq (V k)).trans_le (small k)⟩

@[simp]
theorem MLTest.ofCantor_V (V : ℕ → List Bool → Prop)
    (re : REPred fun p : ℕ × List Bool => V p.1 p.2)
    (small : ∀ k, cantor {x | ∃ n, V k (prefixOf x n)} ≤ 2⁻¹ ^ k) :
    (MLTest.ofCantor V re small).V = V := rfl

/-- `x` is Martin-Löf random iff it avoids the intersection of the levels of every test. -/
theorem mlRandom_iff_forall_not_mem (x : ℕ → Bool) :
    MLRandom x ↔ ∀ T : MLTest, x ∉ ⋂ k, {x | ∃ n, T.V k (prefixOf x n)} := by
  simp [MLRandom]

end Chaitin.Random
