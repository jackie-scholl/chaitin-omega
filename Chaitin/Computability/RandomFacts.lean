module

public import Mathlib.NumberTheory.Real.Irrational
public import Chaitin.Computability.LevinSchnorr
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Facts about random sequences and halting probabilities

* The halting probability of an optimal machine is positive (`IsOptimal.haltingProb_pos`): a
  one-request Kraft–Chaitin machine outputs `0`, so `M` outputs `0` on some word.
* A Martin-Löf random sequence is not computable (`MLRandom.not_computable`): level `k` of the
  test of a computable `x` is its prefix of length `k`.
* The halting probability of an optimal machine is irrational (`IsOptimal.haltingProb_irrational`):
  the bits of a rational `a / b` are `⌊2ⁿ a / b⌋ mod 2`, which is computable. So it is not
  dyadic (`IsOptimal.haltingProb_ne_dyadic`), and `2ⁿ Ω` is never a whole number
  (`IsOptimal.binFloor_lt`).
* Binary expansions: `bitsValue b = ∑ bₙ 2^{-(n+1)}`. The floor expansion `binBit x` is one
  for `x < 1` (`bitsValue_binBit`), and the only one when no `2ⁿ x` is a whole number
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
      rw [← pow_succ, mul_comm]; exact ENNReal.two_pow_mul_inv_two_pow _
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
    _ = 1 := by rw [mul_comm]; exact ENNReal.two_pow_mul_inv_two_pow _

private theorem le_add_inv_two_pow {a b : ℝ≥0∞} {n : ℕ} (h : a * 2 ^ n ≤ b * 2 ^ n + 1) :
    a ≤ b + 2⁻¹ ^ n :=
  calc a = a * 2 ^ n * 2⁻¹ ^ n := by rw [mul_assoc, ENNReal.two_pow_mul_inv_two_pow, mul_one]
    _ ≤ (b * 2 ^ n + 1) * 2⁻¹ ^ n := by gcongr
    _ = b + 2⁻¹ ^ n := by rw [add_mul, mul_assoc, ENNReal.two_pow_mul_inv_two_pow, mul_one, one_mul]

private theorem le_of_forall_le_add_inv_two_pow {a b : ℝ≥0∞} (h : ∀ n : ℕ, a ≤ b + 2⁻¹ ^ n) :
    a ≤ b := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt (a := ε) (by exact_mod_cast hε.ne')
  exact (h n).trans (by gcongr)

/-- `binBit x` is a binary expansion of `x ∈ [0, 1)`. -/
theorem bitsValue_binBit {x : ℝ≥0∞} (hx : x < 1) : bitsValue (binBit x) = x := by
  have hx' := ne_top_of_lt hx
  refine le_antisymm (le_of_forall_le_add_inv_two_pow fun n => le_add_inv_two_pow ?_)
    (le_of_forall_le_add_inv_two_pow fun n => le_add_inv_two_pow ?_)
  · calc _ ≤ (bitsVal (binPrefix x n) : ℝ≥0∞) + 1 := (bitsValue_bounds _ n).2
      _ ≤ x * 2 ^ n + 1 := by gcongr; rw [bitsVal_binPrefix hx]; exact binFloor_le hx' n
  · calc _ ≤ (bitsVal (binPrefix x n) : ℝ≥0∞) + 1 := by
          rw [bitsVal_binPrefix hx]; exact (lt_binFloor hx' n).le
      _ ≤ _ := by gcongr; exact (bitsValue_bounds _ n).1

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
