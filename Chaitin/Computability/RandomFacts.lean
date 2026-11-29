import Mathlib.NumberTheory.Real.Irrational
import Chaitin.Computability.LevinSchnorr

/-!
# Facts about random sequences and halting probabilities

* The halting probability of an optimal machine is positive (`IsOptimal.omega_pos`): a
  one-request Kraft–Chaitin machine outputs `0`, so `M` outputs `0` on some word.
* A Martin-Löf random sequence is not computable (`MLRandom.not_computable`): level `k` of the
  test of a computable `x` is its prefix of length `k`.
* The halting probability of an optimal machine is irrational (`IsOptimal.omega_irrational`):
  the bits of a rational `a / b` are `⌊2ⁿ a / b⌋ mod 2`, which is computable. So it is not
  dyadic (`IsOptimal.omega_ne_dyadic`), and `2ⁿ Ω` is never a whole number
  (`IsOptimal.binA_lt`): the floor expansion `binBit` is the only binary expansion.
-/

open scoped ENNReal

namespace Chaitin.Random

open Chaitin

variable {M : List Bool →. ℕ}

/-- **The halting probability of an optimal machine is positive.** -/
theorem IsOptimal.omega_pos (hM : IsOptimal M) : 0 < ΩOf M := by
  classical
  obtain ⟨c, hc⟩ := hM.kraft_chaitin (ι := Unit) (req := fun _ => some (0, 0))
    (Primrec.const _) (by simp)
  have hK := hc () 0 0 rfl
  obtain ⟨w, hw⟩ : ∃ w, 0 ∈ M w := by
    by_contra h
    push Not at h
    have : K M 0 = ⊤ := by simp [K, h]
    simp [this] at hK
  calc (0 : ℝ≥0∞) < weight w := ENNReal.pow_pos (by norm_num) _
    _ = if (M w).Dom then weight w else 0 := by rw [ite_eq_left (Part.dom_iff_mem.2 ⟨_, hw⟩)]
    _ ≤ ΩOf M := le_tsum (fun w => if (M w).Dom then weight w else 0) w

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

/-- **A Martin-Löf random sequence is not computable.** -/
theorem MLRandom.not_computable {x : ℕ → Bool} (hx : MLRandom x) : ¬ Computable x := by
  classical
  intro hc
  have he : Computable₂ fun a b : List Bool => decide (a = b) :=
    (Primrec.eq.comp Primrec.fst Primrec.snd).decide.to_comp.to₂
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
  have hA : ∀ n, binA x n = q.num.toNat * 2 ^ n / q.den := fun n => by
    rw [binA, ← hq, Rat.cast_def, ← hnum, div_mul_eq_mul_div, ← Nat.cast_ofNat (R := ℝ) (n := 2),
      ← Nat.cast_pow, ← Nat.cast_mul, Nat.floor_div_eq_div]
  have : binBit x = fun n => decide ((q.num.toNat * 2 ^ (n + 1) / q.den) % 2 = 1) :=
    funext fun n => by simp [binBit, hA]
  rw [this]
  exact (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp (Primrec.nat_mul.comp
    (Primrec.const _) (Primrec.nat_pow.comp (Primrec.const 2) Primrec.succ)) (Primrec.const _))
    (Primrec.const 2)) (Primrec.const 1)).decide.to_comp

/-- **The halting probability of an optimal machine is irrational.** -/
theorem IsOptimal.omega_irrational (hM : IsOptimal M) : Irrational (ΩOf M).toReal := by
  rintro ⟨q, hq⟩
  exact hM.omega_mlRandom.not_computable (binBit_computable_of_rat hq)

/-- **The halting probability of an optimal machine is not dyadic.** -/
theorem IsOptimal.omega_ne_dyadic (hM : IsOptimal M) (m k : ℕ) :
    ΩOf M ≠ (m : ℝ≥0∞) / 2 ^ k := by
  intro h
  refine hM.omega_irrational ⟨(m / 2 ^ k : ℚ), ?_⟩
  rw [h, ENNReal.toReal_div, ENNReal.toReal_pow]
  push_cast
  rfl

/-- `2ⁿ Ω` is not a whole number, so `⌊2ⁿ Ω⌋ < 2ⁿ Ω`. -/
theorem IsOptimal.binA_lt (hM : IsOptimal M) (n : ℕ) :
    (binA (ΩOf M) n : ℝ≥0∞) < ΩOf M * 2 ^ n := by
  refine lt_of_le_of_ne (binA_le hM.omega_ne_top n) fun h =>
    hM.omega_ne_dyadic (binA (ΩOf M) n) n ?_
  rw [ENNReal.eq_div_iff (by simp) (by simp), mul_comm, h]

end Chaitin.Random
