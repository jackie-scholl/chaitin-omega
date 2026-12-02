module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.NumberTheory.Real.Irrational
public import Chaitin.Computability.LevinSchnorr
public import Chaitin.Computability.Measure
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Facts about random sequences and halting probabilities

* The halting probability of an optimal machine is positive (`IsOptimal.haltingProb_pos`): a
  one-request Kraft–Chaitin machine outputs `0`, so `M` outputs `0` on some word.
* A Martin-Löf random sequence is not computable (`MLRandom.not_computable`): level `k` of the
  test of a computable `x` is its prefix of length `k`.
* Every c.e. set of correct facts `(i, x i)` about the bits of a random `x` is finite
  (`MLRandom.finite_of_re`): level `k` of the test is the set of sequences that agree with the
  first `k` facts listed (`coverMeasure_eq` and `cantor` give its measure, `2^{-k}`).
* The halting probability of an optimal machine is irrational (`IsOptimal.haltingProb_irrational`):
  the bits of a rational `a / b` are `⌊2ⁿ a / b⌋ mod 2`, which is computable. So it is not
  dyadic (`IsOptimal.haltingProb_ne_dyadic`), and `2ⁿ Ω` is never a whole number
  (`IsOptimal.binFloor_lt`).
* Binary expansions: `bitsValue b = ∑ bₙ 2^{-(n+1)}`. They are Mathlib's base-2 digits:
  `binBit x` is `Real.digits x.toReal 2` (`binBit_eq_digits`) and `bitsValue` is
  `Real.ofDigits` (`bitsValue_eq_ofDigits`), so `Real.ofDigits_digits` makes `binBit x` an
  expansion of `x < 1` (`bitsValue_binBit`). It is the only one when no `2ⁿ x` is a whole number
  (`eq_binBit_of_bitsValue`), as for the halting probability of an optimal machine
  (`IsOptimal.eq_binBit_of_bitsValue`).
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin

theorem prefixOf_computable {x : ℕ → Bool} (hx : Computable x) : Computable (prefixOf x) := by
  have h : prefixOf x = fun n => Nat.rec ([] : List Bool) (fun k L => L ++ [x k]) n := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => rw [prefixOf_succ, ih]
  rw [h]
  exact Computable.nat_rec Computable.id (Computable.const [])
    (Computable.list_append.comp (Computable.snd.comp Computable.snd)
      (Computable.list_cons.comp (hx.comp (Computable.fst.comp Computable.snd))
        (Computable.const []))).to₂

end Chaitin

namespace Chaitin.Random

/-- **A Martin-Löf random sequence is not computable.** -/
theorem MLRandom.not_computable {x : ℕ → Bool} (hx : MLRandom x) : ¬ Computable x := by
  classical
  intro hc
  have he : Computable₂ fun a b : List Bool => decide (a = b) :=
    (by primrec : Primrec₂ fun a b : List Bool => decide (a = b)).to_comp
  let T : MLTest :=
    { V := fun k σ => σ = prefixOf x k
      re := ComputablePred.to_re ⟨inferInstance,
        he.comp Computable.snd ((prefixOf_computable hc).comp Computable.fst)⟩
      small := fun k => (coverMeasure_le _).trans <|
        calc _ = ∑' σ : List Bool, if σ = prefixOf x k then weight (prefixOf x k) else 0 :=
              tsum_congr fun σ => by split <;> simp_all
          _ = weight (prefixOf x k) := tsum_ite_eq _ _
          _ ≤ 2⁻¹ ^ k := by simp [weight] }
  obtain ⟨k, hk⟩ := hx T
  exact hk k rfl

/-- A nonnegative rational number has computable bits. -/
private theorem binBit_computable_of_rat {x : ℝ≥0∞} {q : ℚ} (hq : (q : ℝ) = x.toReal) :
    Computable (binBit x) := by
  have hq0 : (0 : ℝ) ≤ q := hq ▸ ENNReal.toReal_nonneg
  have hnum : ((q.num.toNat : ℕ) : ℝ) = q.num := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.2 (by exact_mod_cast hq0))]
  have hA : ∀ n, binFloor x n = q.num.toNat * 2 ^ n / q.den := fun n => by
    rw [binFloor, ← hq, Rat.cast_def, ← hnum, div_mul_eq_mul_div,
      ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow, ← Nat.cast_mul, Nat.floor_div_eq_div]
  have : binBit x = fun n => decide ((q.num.toNat * 2 ^ (n + 1) / q.den) % 2 = 1) :=
    funext fun n => by simp [binBit, hA]
  rw [this]
  exact (by primrec : Primrec fun n => decide ((q.num.toNat * 2 ^ (n + 1) / q.den) % 2 = 1)).to_comp

end Chaitin.Random

namespace Chaitin

/-! ## Binary expansions -/

/-- The number `∑ bₙ 2^{-(n+1)}` with binary digits `b`. -/
noncomputable def bitsValue (b : ℕ → Bool) : ℝ≥0∞ := ∑' n, if b n then 2⁻¹ ^ (n + 1) else 0

private theorem sum_bits_mul (b : ℕ → Bool) (n : ℕ) :
    (∑ i ∈ Finset.range n, if b i then (2⁻¹ : ℝ≥0∞) ^ (i + 1) else 0) * 2 ^ n =
      bitsVal (prefixOf b n) := by
  induction n with
  | zero => simp [prefixOf, bitsVal]
  | succ n ih =>
    have h1 : (2⁻¹ : ℝ≥0∞) ^ (n + 1) * (2 ^ n * 2) = 1 := by
      rw [← pow_succ, mul_comm]; exact two_pow_mul_inv_two_pow _
    rw [Finset.sum_range_succ, add_mul, prefixOf_succ, bitsVal_append_singleton,
      pow_succ (2 : ℝ≥0∞) n, ← mul_assoc, ih]
    cases b n <;> simp [h1] <;> ring

private theorem tsum_bits_tail_le (b : ℕ → Bool) (n : ℕ) :
    ∑' i, (if b (i + n) then (2⁻¹ : ℝ≥0∞) ^ (i + n + 1) else 0) ≤ 2⁻¹ ^ n :=
  calc _ ≤ ∑' i, (2⁻¹ : ℝ≥0∞) ^ n * 2⁻¹ ^ (i + 1) := tsum_le_tsum fun i => by
        split
        · exact le_of_eq (by ring)
        · exact zero_le
    _ = 2⁻¹ ^ n * ∑' i, (2⁻¹ : ℝ≥0∞) ^ (i + 1) := ENNReal.tsum_mul_left
    _ = 2⁻¹ ^ n := by
        simp [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, ENNReal.inv_mul_cancel]

/-- The first `n` digits of `b` give `bitsValue b` within `2^{-n}`. -/
theorem bitsValue_bounds (b : ℕ → Bool) (n : ℕ) :
    (bitsVal (prefixOf b n) : ℝ≥0∞) ≤ bitsValue b * 2 ^ n ∧
      bitsValue b * 2 ^ n ≤ bitsVal (prefixOf b n) + 1 := by
  have hs : (∑ i ∈ Finset.range n, if b i then (2⁻¹ : ℝ≥0∞) ^ (i + 1) else 0) +
      ∑' i, (if b (i + n) then (2⁻¹ : ℝ≥0∞) ^ (i + n + 1) else 0) = bitsValue b :=
    CompleteLattice.summable.sum_add_tsum_nat_add'
  rw [← hs, add_mul, sum_bits_mul]
  refine ⟨le_self_add, add_le_add_right ?_ _⟩
  calc _ ≤ (2⁻¹ : ℝ≥0∞) ^ n * 2 ^ n := by gcongr; exact tsum_bits_tail_le b n
    _ = 1 := by rw [mul_comm]; exact two_pow_mul_inv_two_pow _

/-- `binBit x` is Mathlib's base-2 expansion of `x`, `Real.digits x.toReal 2`. -/
theorem binBit_eq_digits (x : ℝ≥0∞) (n : ℕ) :
    binBit x n = decide (Real.digits x.toReal 2 n = 1) := by
  simp only [binBit, binFloor, Real.digits, Nat.cast_ofNat, Fin.ext_iff, Fin.val_ofNat]
  rfl

/-- `bitsValue b` is Mathlib's `Real.ofDigits` of the base-2 digits `b`. -/
theorem bitsValue_eq_ofDigits (b : ℕ → Bool) :
    bitsValue b = ENNReal.ofReal (Real.ofDigits (b := 2) fun n => if b n then 1 else 0) := by
  rw [Real.ofDigits, ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.ofDigitsTerm_nonneg)
    Real.summable_ofDigitsTerm, bitsValue]
  congr 1; funext n
  cases h : b n <;> simp [h, Real.ofDigitsTerm, ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_pow,
    ENNReal.inv_pow]

/-- `binBit x` is a binary expansion of `x ∈ [0, 1)`: `Real.ofDigits_digits`. -/
theorem bitsValue_binBit {x : ℝ≥0∞} (hx : x < 1) : bitsValue (binBit x) = x := by
  have hd : (fun n => if binBit x n then 1 else 0 : ℕ → Fin 2) = Real.digits x.toReal 2 := by
    funext n; rw [binBit_eq_digits]; generalize Real.digits x.toReal 2 n = d; fin_cases d <;> rfl
  have hR : x.toReal < 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hx
  rw [bitsValue_eq_ofDigits, hd, Real.ofDigits_digits one_lt_two ⟨ENNReal.toReal_nonneg, hR⟩,
    ENNReal.ofReal_toReal hx.ne_top]

/-- If `2ⁿ x` is never a whole number, then `binBit x` is the only binary expansion of
`x ∈ [0, 1)`. -/
theorem eq_binBit_of_bitsValue {x : ℝ≥0∞} (hx : x < 1)
    (hlt : ∀ n, (binFloor x n : ℝ≥0∞) < x * 2 ^ n) {b : ℕ → Bool} (h : bitsValue b = x) :
    b = binBit x := by
  have hpre : ∀ n, prefixOf b n = binPrefix x n := fun n => by
    obtain ⟨h1, h2⟩ := bitsValue_bounds b n
    rw [h] at h1 h2
    have h3 : (bitsVal (prefixOf b n) : ℝ≥0∞) < binFloor x n + 1 :=
      h1.trans_lt (lt_binFloor hx.ne_top n)
    have h4 : (binFloor x n : ℝ≥0∞) < bitsVal (prefixOf b n) + 1 := (hlt n).trans_le h2
    have : bitsVal (prefixOf b n) = bitsVal (binPrefix x n) := by
      rw [bitsVal_binPrefix hx]
      have h3' : bitsVal (prefixOf b n) < binFloor x n + 1 := by exact_mod_cast h3
      have h4' : binFloor x n < bitsVal (prefixOf b n) + 1 := by exact_mod_cast h4
      omega
    exact bitsVal_inj (by simp) this
  funext m
  exact prefixOf_inj.1 (hpre (m + 1)) m (Nat.lt_succ_self m)

end Chaitin

/-! ## The halting probability of an optimal machine -/

namespace Chaitin.AIT

open Chaitin.Random

variable {M : List Bool →. ℕ}

/-- **The halting probability of an optimal machine is positive.** -/
theorem IsOptimal.haltingProb_pos (hM : IsOptimal M) : 0 < haltingProb M := by
  classical
  obtain ⟨c, hc⟩ := hM.kraft_chaitin (ι := Unit) (req := fun _ => some (0, 0))
    (Primrec.const _) (by simp)
  have hK := hc () 0 0 rfl
  obtain ⟨w, hw⟩ : ∃ w, 0 ∈ M w := by
    by_contra h
    push Not at h
    have : K M 0 = ⊤ := by simp [prefixComplexity, h]
    simp [this] at hK
  calc (0 : ℝ≥0∞) < weight w := ENNReal.pow_pos (by norm_num) _
    _ = if (M w).Dom then weight w else 0 := by rw [ite_eq_left (Part.dom_iff_mem.2 ⟨_, hw⟩)]
    _ ≤ haltingProb M := le_tsum (fun w => if (M w).Dom then weight w else 0) w

/-- **The halting probability of an optimal machine is irrational.** -/
theorem IsOptimal.haltingProb_irrational (hM : IsOptimal M) :
    Irrational (haltingProb M).toReal := by
  rintro ⟨q, hq⟩
  exact hM.haltingProb_mlRandom.not_computable (binBit_computable_of_rat hq)

/-- **The halting probability of an optimal machine is not dyadic.** -/
theorem IsOptimal.haltingProb_ne_dyadic (hM : IsOptimal M) (m k : ℕ) :
    haltingProb M ≠ (m : ℝ≥0∞) / 2 ^ k := by
  intro h
  refine hM.haltingProb_irrational ⟨(m / 2 ^ k : ℚ), ?_⟩
  rw [h, ENNReal.toReal_div, ENNReal.toReal_pow]
  push_cast
  rfl

/-- `2ⁿ Ω` is not a whole number, so `⌊2ⁿ Ω⌋ < 2ⁿ Ω`. -/
theorem IsOptimal.binFloor_lt (hM : IsOptimal M) (n : ℕ) :
    (binFloor (haltingProb M) n : ℝ≥0∞) < haltingProb M * 2 ^ n := by
  refine lt_of_le_of_ne (binFloor_le hM.haltingProb_ne_top n) fun h =>
    hM.haltingProb_ne_dyadic (binFloor (haltingProb M) n) n ?_
  rw [ENNReal.eq_div_iff (by simp) (by simp), mul_comm, h]

/-- **The binary expansion of the halting probability of an optimal machine is unique.** -/
theorem IsOptimal.eq_binBit_of_bitsValue (hM : IsOptimal M) {b : ℕ → Bool}
    (h : bitsValue b = haltingProb M) : b = binBit (haltingProb M) :=
  Chaitin.eq_binBit_of_bitsValue hM.haltingProb_lt_one hM.binFloor_lt h

end Chaitin.AIT

/-! ## Finitely many c.e. bit facts -/

namespace Chaitin.Random

open MeasureTheory

section Facts

variable {W : ℕ × Bool → Prop} (hW : REPred W)

/-- Candidate `i` of the enumeration of facts: bit `i % 2` at position `i / 2`. -/
private def factOf (i : ℕ) : ℕ × Bool := (i.div2, i.bodd)

/-- Step `s` of the enumeration: candidate `s.unpair.1` is appended if `hW` lists it within
`s.unpair.2` steps and it is not there yet. -/
private noncomputable def factStep (L : List (ℕ × Bool)) (s : ℕ) : List (ℕ × Bool) :=
  bif enumAt hW s.unpair.2 (factOf s.unpair.1) && !(L.any (· == factOf s.unpair.1)) then
    L ++ [factOf s.unpair.1] else L

/-- The facts listed by stage `s`, in the order found. -/
private noncomputable def facts (s : ℕ) : List (ℕ × Bool) := (List.range s).foldl (factStep hW) []

attribute [local fun_prop] Primrec.unpair

private theorem facts_primrec : Primrec (facts hW) := by
  unfold facts factStep factOf; primrec

private theorem facts_succ (s : ℕ) : facts hW (s + 1) = factStep hW (facts hW s) s := by
  simp [facts, List.range_succ, List.foldl_append]

private theorem prefix_factStep (L : List (ℕ × Bool)) (s : ℕ) : L <+: factStep hW L s := by
  unfold factStep
  cases enumAt hW s.unpair.2 (factOf s.unpair.1) && !(L.any (· == factOf s.unpair.1)) <;>
    simp [List.prefix_append]

private theorem facts_prefix {s t : ℕ} (h : s ≤ t) : facts hW s <+: facts hW t := by
  induction t, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ t _ ih => exact ih.trans (facts_succ hW t ▸ prefix_factStep hW _ t)

private theorem facts_sound {s : ℕ} {p : ℕ × Bool} (h : p ∈ facts hW s) : W p := by
  induction s with
  | zero => simp [facts] at h
  | succ s ih =>
    rw [facts_succ] at h
    unfold factStep at h
    cases hb : (enumAt hW s.unpair.2 (factOf s.unpair.1) &&
        !((facts hW s).any (· == factOf s.unpair.1)))
    · simp only [hb, Bool.cond_false] at h
      exact ih h
    · simp only [hb, Bool.cond_true, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact ih h
      · rw [Bool.and_eq_true] at hb
        exact enumAt_sound hW hb.1

private theorem facts_nodup (s : ℕ) : (facts hW s).Nodup := by
  induction s with
  | zero => simp [facts]
  | succ s ih =>
    rw [facts_succ]
    unfold factStep
    cases hb : (enumAt hW s.unpair.2 (factOf s.unpair.1) &&
        !((facts hW s).any (· == factOf s.unpair.1)))
    · simpa only [hb, Bool.cond_false] using ih
    · simp only [Bool.cond_true]
      rw [Bool.and_eq_true] at hb
      have ha := hb.2
      refine List.nodup_append.2 ⟨ih, List.nodup_singleton _, ?_⟩
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at ha
      simpa using ha

private theorem exists_mem_facts {p : ℕ × Bool} (h : W p) : ∃ s, p ∈ facts hW s := by
  obtain ⟨t, ht⟩ := enumAt_complete hW h
  have hp : factOf (Nat.bit p.2 p.1) = p := by simp [factOf]
  refine ⟨Nat.pair (Nat.bit p.2 p.1) t + 1, ?_⟩
  rw [facts_succ]
  unfold factStep
  simp only [Nat.unpair_pair, hp, ht, Bool.true_and]
  cases ha : (facts hW (Nat.pair (Nat.bit p.2 p.1) t)).any (· == p)
  · simp
  · simpa using ha

private theorem take_facts {k s t : ℕ} (hs : k ≤ (facts hW s).length)
    (ht : k ≤ (facts hW t).length) : (facts hW s).take k = (facts hW t).take k := by
  have key : ∀ {s t}, s ≤ t → k ≤ (facts hW s).length →
      (facts hW s).take k = (facts hW t).take k := fun {s t} hst hs => by
    rw [List.prefix_iff_eq_take.1 (facts_prefix hW hst), List.take_take, min_eq_left hs]
  rcases le_total s t with h | h
  · exact key h hs
  · exact (key h ht).symm

/-- The word `σ` has bit `b` at position `i` for each fact `(i, b)` of `F`. -/
private def agrees (F : List (ℕ × Bool)) (σ : List Bool) : Bool :=
  F.all fun p => decide (σ[p.1]? = some p.2)

private theorem agrees_primrec : Primrec₂ agrees :=
  Primrec.list_all Primrec.fst
    (by primrec : Primrec fun q : (List (ℕ × Bool) × List Bool) × (ℕ × Bool) =>
      decide (q.1.2[q.2.1]? = some q.2.2))

/-- Level `k` of the test: the words that agree with the first `k` facts listed. -/
private def factLevel (k : ℕ) (σ : List Bool) : Prop :=
  ∃ s, (decide (k ≤ (facts hW s).length) && agrees ((facts hW s).take k) σ) = true

private theorem factLevel_re : REPred fun q : ℕ × List Bool => factLevel hW q.1 q.2 := by
  have hf := (facts_primrec hW).comp (Primrec.snd (α := ℕ × List Bool) (β := ℕ))
  have hb : Primrec fun q : (ℕ × List Bool) × ℕ =>
      decide (q.1.1 ≤ (facts hW q.2).length) && agrees ((facts hW q.2).take q.1.1) q.1.2 :=
    Primrec.and.comp
      (Primrec.nat_le.comp (Primrec.fst.comp Primrec.fst) (Primrec.list_length.comp hf)).decide
      (agrees_primrec.comp (Primrec.list_take.comp (Primrec.fst.comp Primrec.fst) hf)
        (Primrec.snd.comp Primrec.fst))
  exact REPred.of_exists_computable (b := fun (q : ℕ × List Bool) s =>
    decide (q.1 ≤ (facts hW s).length) && agrees ((facts hW s).take q.1) q.2) hb.to_comp

private theorem agrees_prefixOf {F : List (ℕ × Bool)} {x : ℕ → Bool} {n : ℕ} :
    agrees F (prefixOf x n) = true ↔ ∀ p ∈ F, p.1 < n ∧ x p.1 = p.2 := by
  simp only [agrees, List.all_eq_true, decide_eq_true_eq, prefixOf, List.getElem?_map]
  refine forall₂_congr fun p _ => ?_
  by_cases h : p.1 < n <;> simp [h]

variable {x : ℕ → Bool} (hx : ∀ p, W p → x p.1 = p.2)
include hx

private theorem cantor_factLevel_le (k : ℕ) :
    cantor {y | ∃ n, factLevel hW k (prefixOf y n)} ≤ 2⁻¹ ^ k := by
  classical
  by_cases hk : ∃ s, k ≤ (facts hW s).length
  · obtain ⟨s₀, hs₀⟩ := hk
    let F := (facts hW s₀).take k
    let I := (F.map Prod.fst).toFinset
    have hF : ∀ p ∈ F, W p := fun p hp => facts_sound hW (List.mem_of_mem_take hp)
    have hsub : {y | ∃ n, factLevel hW k (prefixOf y n)} ⊆
        Set.pi (I : Set ℕ) fun i => {x i} := by
      rintro y ⟨n, s, hs⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      rw [take_facts hW hs.1 hs₀] at hs
      intro i hi
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
      rw [Set.mem_singleton_iff, (agrees_prefixOf.1 hs.2 p hp).2, hx p (hF p hp)]
    have hnd : (F.map Prod.fst).Nodup :=
      ((facts_nodup hW s₀).sublist (List.take_sublist _ _)).map_on fun p hp q hq h =>
        Prod.ext h (by rw [← hx p (hF p hp), ← hx q (hF q hq), h])
    have hI : I.card = k := by
      rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_take, min_eq_left hs₀]
    refine (measure_mono hsub).trans (le_of_eq ?_)
    rw [cantor, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete]
    simp [coin_singleton, hI]
  · push Not at hk
    refine le_of_eq_of_le ?_ zero_le
    rw [measure_eq_zero_iff_ae_notMem]
    refine Filter.Eventually.of_forall fun y ⟨n, s, hs⟩ => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    exact absurd hs.1 (not_le.2 (hk s))

private theorem exists_factLevel (hinf : {p | W p}.Infinite) (k : ℕ) :
    ∃ n, factLevel hW k (prefixOf x n) := by
  classical
  have hS : ∀ t : Finset (ℕ × Bool), (t : Set (ℕ × Bool)) ⊆ {p | W p} →
      ∃ S, ∀ p ∈ t, p ∈ facts hW S := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ => ⟨0, by simp⟩
    | insert a t _ ih =>
      intro h
      simp only [Finset.coe_insert, Set.insert_subset_iff] at h
      obtain ⟨S, hS⟩ := ih h.2
      obtain ⟨S', hS'⟩ := exists_mem_facts hW h.1
      refine ⟨max S S', fun p hp => ?_⟩
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact (facts_prefix hW (le_max_right S S')).subset hS'
      · exact (facts_prefix hW (le_max_left S S')).subset (hS p hp)
  obtain ⟨t, ht, hcard⟩ := hinf.exists_subset_card_eq k
  obtain ⟨S, hS⟩ := hS t ht
  have hk : k ≤ (facts hW S).length := by
    rw [← hcard]
    exact (Finset.card_le_card fun p hp => List.mem_toFinset.2 (hS p hp)).trans
      (List.toFinset_card_le _)
  let F := (facts hW S).take k
  refine ⟨(F.map Prod.fst).sum + 1, S, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hk, agrees_prefixOf.2 fun p hp => ⟨Nat.lt_succ_of_le ?_, ?_⟩⟩
  · exact List.le_sum_of_mem (List.mem_map_of_mem hp)
  · exact hx p (facts_sound hW (List.mem_of_mem_take hp))

end Facts

/-- **A random sequence has only finitely many c.e. bit facts.** If `x` is Martin-Löf random,
every c.e. set `W` of correct facts `(i, x i)` about its bits is finite: the analogue of
Theorem 3 of Calude & Dinneen (2007), that an arithmetically sound theory such as ZFC, whose
theorems are c.e., determines only finitely many bits of an Omega number. Level `k` of the
test is the set of sequences that agree with the first `k` facts listed, of measure `2^{-k}`. -/
theorem MLRandom.finite_of_re {x : ℕ → Bool} (hx : MLRandom x) {W : Set (ℕ × Bool)}
    (hre : REPred fun p => p ∈ W) (hW : ∀ p ∈ W, x p.1 = p.2) : W.Finite := by
  by_contra hinf
  let T : MLTest := MLTest.ofCantor (factLevel hre) (factLevel_re hre)
    (cantor_factLevel_le hre hW)
  obtain ⟨k, hk⟩ := hx T
  obtain ⟨n, hn⟩ := exists_factLevel hre hW hinf k
  exact hk n hn

end Chaitin.Random
