module

public import Chaitin.Computability.RandomFacts
public import Chaitin.U2.Random.MartinLof

/-!
# Corollaries of the randomness of Ω_U2

The general theorems of `Chaitin.Computability.LevinSchnorr` and
`Chaitin.Computability.RandomFacts`, for U2: `Ω_U2` is positive (`Ω_U2_pos`), the Levin–Schnorr
theorem (`mlRandom_iff_K`), the bits of `Ω_U2` are not computable (`binBit_Ω_U2_not_computable`),
`Ω_U2` is irrational (`Ω_U2_irrational`) and not dyadic (`Ω_U2_ne_dyadic`), the
floor bounds of `binPrefix Ω_U2` are strict (`bitsVal_binPrefix_Ω_U2_lt`), and `binBit Ω_U2` is
the only binary expansion of `Ω_U2` (`bitsValue_binBit_Ω_U2`, `eq_binBit_Ω_U2_of_bitsValue`),
and every c.e. set of correct facts about its bits is finite (`finite_of_re_binBit_Ω_U2`).
From `Chaitin.Computability.ChaitinBound`: the bits of `Ω_U2` decide halting
(`exists_partrec_halts_binPrefix_Ω_U2`, `exists_computableIn_halts_binBit_Ω_U2`), and `Ω_U2` is
left-c.e. (`exists_computable_tendsto_Ω_U2`), with no computable modulus of convergence
(`not_exists_computable_modulus_Ω_U2`).
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

open Chaitin.AIT Chaitin.Random

theorem Ω_U2_pos : 0 < Ω_U2 := haltingProb_Uf ▸ Uf_isOptimal.haltingProb_pos

/-- **The Levin–Schnorr theorem for U2.** -/
theorem mlRandom_iff_K {x : ℕ → Bool} :
    MLRandom x ↔ ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K Uf (Encodable.encode (prefixOf x n)) + c :=
  Uf_isOptimal.mlRandom_iff_K

/-- **The bits of `Ω_U2` are not computable.** -/
theorem binBit_Ω_U2_not_computable : ¬ Computable (binBit Ω_U2) :=
  mlRandom_binBit_Ω_U2.not_computable

/-- **`Ω_U2` is irrational.** -/
theorem Ω_U2_irrational : Irrational Ω_U2.toReal :=
  haltingProb_Uf ▸ Uf_isOptimal.haltingProb_irrational

theorem Ω_U2_ne_dyadic (m k : ℕ) : Ω_U2 ≠ (m : ℝ≥0∞) / 2 ^ k :=
  haltingProb_Uf ▸ Uf_isOptimal.haltingProb_ne_dyadic m k

/-- `bitsVal (binPrefix Ω_U2 n) < 2ⁿ Ω_U2`: the bits of `binBit Ω_U2` after any prefix are not
all `0`. -/
theorem bitsVal_binPrefix_Ω_U2_lt (n : ℕ) : (bitsVal (binPrefix Ω_U2 n) : ℝ≥0∞) < Ω_U2 * 2 ^ n :=
  bitsVal_binPrefix Ω_U2_lt_one n ▸ haltingProb_Uf ▸ Uf_isOptimal.binFloor_lt n

/-- `binBit Ω_U2` is a binary expansion of `Ω_U2`. -/
theorem bitsValue_binBit_Ω_U2 : bitsValue (binBit Ω_U2) = Ω_U2 := bitsValue_binBit Ω_U2_lt_one

/-- **`binBit Ω_U2` is the only binary expansion of `Ω_U2`.** -/
theorem eq_binBit_Ω_U2_of_bitsValue {b : ℕ → Bool} (h : bitsValue b = Ω_U2) : b = binBit Ω_U2 :=
  (Uf_isOptimal.eq_binBit_of_bitsValue (h.trans haltingProb_Uf.symm)).trans
    (congrArg binBit haltingProb_Uf)

/-- **Only finitely many bits of `Ω_U2` are c.e. facts**: every c.e. set `W` of correct facts
`(i, binBit Ω_U2 i)` about the bits of `Ω_U2` is finite. This is the analogue of Theorem 3 of
Calude & Dinneen (2007), that an arithmetically sound ZFC determines only finitely many bits of
`Ω_U`: the bit values that such a theory proves form such a set. -/
theorem finite_of_re_binBit_Ω_U2 {W : Set (ℕ × Bool)} (hre : REPred fun p => p ∈ W)
    (hW : ∀ p ∈ W, binBit Ω_U2 p.1 = p.2) : W.Finite :=
  mlRandom_binBit_Ω_U2.finite_of_re hre hW

/-- `x / 2^r * 2^k * 2^(r-k) = x` for `k ≤ r`. -/
private theorem div_mul_pow_mul_pow {x : ℝ≥0∞} {r k : ℕ} (hk : k ≤ r) :
    x / 2 ^ r * 2 ^ k * 2 ^ (r - k) = x := by
  rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hk,
    ENNReal.div_mul_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

/-- **No computable modulus of convergence for `Ω_U2`**: for computable lower bounds
`a s / 2^s` of `Ω_U2`, such as those of `exists_computable_tendsto_Ω_U2`, no computable `m` puts
`a (m n) / 2^{m n}` within `2^{-n}` of `Ω_U2`. Otherwise the bits that these approximations fix
would be an infinite c.e. set of correct facts about the bits of `Ω_U2`
(`finite_of_re_binBit_Ω_U2`). -/
theorem not_exists_computable_modulus_Ω_U2 :
    ¬ ∃ a m : ℕ → ℕ, Computable a ∧ Computable m ∧ (∀ s, (a s : ℝ≥0∞) / 2 ^ s ≤ Ω_U2) ∧
      ∀ n, Ω_U2 ≤ (a (m n) : ℝ≥0∞) / 2 ^ m n + 2⁻¹ ^ n := by
  rintro ⟨a, m, ha, hm, hlo, hhi⟩
  -- At precision `j`, `lo j / 2^r ≤ Ω_U2 ≤ hi j / 2^r` with `r = m j + j`.
  let lo : ℕ → ℕ := fun j => a (m j) * 2 ^ j
  let hi : ℕ → ℕ := fun j => a (m j) * 2 ^ j + 2 ^ m j
  have hne : ∀ i, (2 : ℝ≥0∞) ^ i ≠ 0 := fun _ => pow_ne_zero _ two_ne_zero
  have htop : ∀ i, (2 : ℝ≥0∞) ^ i ≠ ⊤ := fun _ => ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have elo : ∀ j, (lo j : ℝ≥0∞) / 2 ^ (m j + j) = a (m j) / 2 ^ m j := fun j => by
    simp only [lo, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.mul_div_mul_right _ _ (hne j) (htop j)
  have ehi : ∀ j, (hi j : ℝ≥0∞) / 2 ^ (m j + j) = a (m j) / 2 ^ m j + 2⁻¹ ^ j := fun j => by
    simp only [hi, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ENNReal.add_div]
    rw [← Nat.cast_ofNat (R := ℝ≥0∞) (n := 2), ← Nat.cast_pow, ← Nat.cast_pow]
    push_cast
    rw [pow_add, ENNReal.mul_div_mul_right _ _ (hne j) (htop j)]
    congr 1
    calc (2 : ℝ≥0∞) ^ m j / (2 ^ m j * 2 ^ j) = 2 ^ m j * ((2 ^ m j)⁻¹ * (2 ^ j)⁻¹) := by
          rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (hne _)) (Or.inl (htop _))]
      _ = 2⁻¹ ^ j := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (hne _) (htop _), one_mul, ENNReal.inv_pow]
  have hb : ∀ j, (lo j : ℝ≥0∞) / 2 ^ (m j + j) ≤ Ω_U2 ∧ Ω_U2 ≤ hi j / 2 ^ (m j + j) :=
    fun j => ⟨elo j ▸ hlo _, ehi j ▸ hhi j⟩
  -- The facts: bit `i` is fixed at precision `j`.
  let g : (ℕ × Bool) × ℕ × ℕ × ℕ → Bool := fun q =>
    decide (q.1.1 + 1 ≤ q.2.2.2 + q.2.1) &&
      decide (q.2.2.1 * 2 ^ q.2.1 / 2 ^ (q.2.2.2 + q.2.1 - (q.1.1 + 1)) =
        (q.2.2.1 * 2 ^ q.2.1 + 2 ^ q.2.2.2) / 2 ^ (q.2.2.2 + q.2.1 - (q.1.1 + 1))) &&
      decide (q.1.2 = decide (q.2.2.1 * 2 ^ q.2.1 / 2 ^ (q.2.2.2 + q.2.1 - (q.1.1 + 1)) % 2 = 1))
  have hg : Primrec g := by primrec
  let ok : ℕ × Bool → ℕ → Bool := fun p j => g (p, j, a (m j), m j)
  have hok : Computable₂ ok := hg.to_comp.comp (Computable.pair (Computable.fst.comp Computable.id)
    (Computable.pair Computable.snd (Computable.pair (ha.comp (hm.comp Computable.snd))
      (hm.comp Computable.snd))))
  let W : Set (ℕ × Bool) := {p | ∃ j, ok p j = true}
  have hfix : ∀ k j N, k ≤ m j + j → lo j / 2 ^ (m j + j - k) = N →
      hi j / 2 ^ (m j + j - k) = N → binFloor Ω_U2 k = N := fun k j N hk h1 h2 =>
    (bitsVal_binPrefix Ω_U2_lt_one k).symm.trans
      (bitsVal_binPrefix_Ω_U2_of_bounds hk (hb j) h1 h2)
  have hW : ∀ p ∈ W, binBit Ω_U2 p.1 = p.2 := by
    rintro ⟨i, b⟩ ⟨j, hj⟩
    simp only [ok, g, Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨⟨hk, he⟩, hb'⟩ := hj
    have hN : binFloor Ω_U2 (i + 1) = a (m j) * 2 ^ j / 2 ^ (m j + j - (i + 1)) :=
      hfix (i + 1) j _ hk rfl he.symm
    simp only [binBit, hN]
    revert hb'
    cases b <;> simp
  -- Every bit is fixed at some precision.
  have hex : ∀ k, ∃ j, k ≤ m j + j ∧
      lo j / 2 ^ (m j + j - k) = hi j / 2 ^ (m j + j - k) := by
    intro k
    let F := binFloor Ω_U2 k
    have hF1 : (F : ℝ≥0∞) < Ω_U2 * 2 ^ k := by
      have := bitsVal_binPrefix_Ω_U2_lt k
      rwa [bitsVal_binPrefix Ω_U2_lt_one] at this
    have hF2 : Ω_U2 * 2 ^ k < F + 1 := lt_binFloor Ω_U2_lt_one.ne_top k
    obtain ⟨j₀, hj₀⟩ := ENNReal.exists_inv_two_pow_lt
      (a := min (Ω_U2 * 2 ^ k - F) (F + 1 - Ω_U2 * 2 ^ k))
      (by simp [tsub_eq_zero_iff_le, hF1, hF2])
    let j := j₀ + k
    have hk : k ≤ m j + j := by omega
    have he : (2⁻¹ : ℝ≥0∞) ^ j * 2 ^ k = 2⁻¹ ^ j₀ := by
      rw [pow_add, mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
        one_pow, mul_one]
    let Q : ℝ≥0∞ := a (m j) / 2 ^ m j
    have hQ : Q ≠ ⊤ := ne_top_of_le_ne_top Ω_U2_lt_one.ne_top (hlo _)
    have hΩ : Ω_U2 * 2 ^ k ≤ Q * 2 ^ k + 2⁻¹ ^ j₀ := by
      rw [← he, ← add_mul]; gcongr; exact hhi j
    have hFQ : (F : ℝ≥0∞) < Q * 2 ^ k := by
      have h1 : (F : ℝ≥0∞) + 2⁻¹ ^ j₀ < Q * 2 ^ k + 2⁻¹ ^ j₀ :=
        calc (F : ℝ≥0∞) + 2⁻¹ ^ j₀ < F + (Ω_U2 * 2 ^ k - F) :=
              ENNReal.add_lt_add_left (ENNReal.natCast_ne_top _) (hj₀.trans_le (min_le_left _ _))
          _ = Ω_U2 * 2 ^ k := add_tsub_cancel_of_le hF1.le
          _ ≤ _ := hΩ
      exact (ENNReal.add_lt_add_iff_right (by simp)).1 h1
    have hQF : (Q + 2⁻¹ ^ j) * 2 ^ k < F + 1 :=
      calc (Q + 2⁻¹ ^ j) * 2 ^ k ≤ Ω_U2 * 2 ^ k + 2⁻¹ ^ j₀ := by
            rw [add_mul, he]; gcongr; exact hlo (m j)
        _ < Ω_U2 * 2 ^ k + (F + 1 - Ω_U2 * 2 ^ k) :=
            ENNReal.add_lt_add_left (by finiteness) (hj₀.trans_le (min_le_right _ _))
        _ = F + 1 := add_tsub_cancel_of_le hF2.le
    have hlo' : F * 2 ^ (m j + j - k) ≤ lo j := by
      have : (F : ℝ≥0∞) * 2 ^ (m j + j - k) ≤ lo j := by
        calc (F : ℝ≥0∞) * 2 ^ (m j + j - k) ≤ Q * 2 ^ k * 2 ^ (m j + j - k) := by gcongr
          _ = lo j := by
              rw [show Q = (lo j : ℝ≥0∞) / 2 ^ (m j + j) from (elo j).symm,
                div_mul_pow_mul_pow hk]
      exact_mod_cast this
    have hhi' : hi j < (F + 1) * 2 ^ (m j + j - k) := by
      have : (hi j : ℝ≥0∞) < (F + 1) * 2 ^ (m j + j - k) := by
        calc (hi j : ℝ≥0∞) = (Q + 2⁻¹ ^ j) * 2 ^ k * 2 ^ (m j + j - k) := by
              rw [show Q + 2⁻¹ ^ j = (hi j : ℝ≥0∞) / 2 ^ (m j + j) from (ehi j).symm,
                div_mul_pow_mul_pow hk]
          _ < (F + 1) * 2 ^ (m j + j - k) := ENNReal.mul_lt_mul_left (hne _) (htop _) hQF
      exact_mod_cast this
    have hlohi : lo j ≤ hi j := Nat.le_add_right _ _
    refine ⟨j, hk, ?_⟩
    rw [Nat.div_eq_of_lt_le hlo' (hlohi.trans_lt hhi'), Nat.div_eq_of_lt_le (hlo'.trans hlohi) hhi']
  have hinf : W.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun i => (i, binBit Ω_U2 i))
      (fun i i' h => (Prod.ext_iff.1 h).1) fun i => ?_
    obtain ⟨j, hk, he⟩ := hex (i + 1)
    refine ⟨j, ?_⟩
    simp only [ok, g, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hk, he⟩, ?_⟩
    have hN : binFloor Ω_U2 (i + 1) = a (m j) * 2 ^ j / 2 ^ (m j + j - (i + 1)) :=
      hfix (i + 1) j _ hk rfl he.symm
    simp only [binBit, hN]
  exact hinf (finite_of_re_binBit_Ω_U2 (REPred.of_exists_computable hok) hW)

/-- **The first `n` bits of `Ω_U2` decide halting** on every word shorter than `n`. -/
theorem exists_partrec_halts_binPrefix_Ω_U2 :
    ∃ f : Word → Word →. Bool, Partrec₂ f ∧
      ∀ n w, w.length < n → ∃ b ∈ f (binPrefix Ω_U2 n) w, (b = true ↔ Halts w) := by
  obtain ⟨f, hf, h⟩ := Uf_isOptimal.exists_partrec_halts_binPrefix
  refine ⟨f, hf, fun n w hw => ?_⟩
  obtain ⟨b, hb, hb'⟩ := h n w hw
  exact ⟨b, haltingProb_Uf ▸ hb, hb'.trans dom_Uf⟩

/-- **Halting on U2 is computable from the bits of `Ω_U2`.** -/
theorem exists_computableIn_halts_binBit_Ω_U2 :
    ∃ g : Word → Bool, (∀ w, g w = true ↔ Halts w) ∧
      ComputableIn {fun k => Part.some (binBit Ω_U2 k).toNat} g := by
  obtain ⟨g, hg, hc⟩ := Uf_isOptimal.exists_computableIn_halts
  exact ⟨g, fun w => (hg w).trans dom_Uf, haltingProb_Uf ▸ hc⟩

/-- **`Ω_U2` is left-c.e.**: a computable increasing sequence of dyadic rationals converges to
it. -/
theorem exists_computable_tendsto_Ω_U2 :
    ∃ a : ℕ → ℕ, Computable a ∧ Monotone (fun s => (a s : ℝ≥0∞) / 2 ^ s) ∧
      Filter.Tendsto (fun s => (a s : ℝ≥0∞) / 2 ^ s) Filter.atTop (nhds Ω_U2) :=
  haltingProb_Uf ▸ Uf_isOptimal.exists_computable_tendsto_haltingProb

end Chaitin.U2
