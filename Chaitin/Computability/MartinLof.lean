import Mathlib.Analysis.SpecificLimits.Basic
import Chaitin.Computability.ChaitinBound
import Chaitin.Computability.KraftChaitin

/-!
# The halting probability of a universal machine is Martin-Löf random

Schnorr's direction of the Levin–Schnorr theorem, for every sequence and every
`UniversalMachine M` (`UniversalMachine.mlRandom_of_K`): if `n ≤ K_M(x↾n) + c` for all `n`,
then `x` is Martin-Löf random. With `UniversalMachine.chaitin` this gives
`UniversalMachine.omega_mlRandom`. Suppose a test `T` covers `x`.

* `enumAt T s k σ`: `σ` is enumerated into `T.V k` within `s` steps.
* `firstCovered T j τ`: some prefix of `τ` is enumerated into `T.V j` within `|τ|` steps, and
  no proper prefix of `τ` has that property. These words are prefix-free
  (`firstCovered_prefixFree`), their weight is at most `coverMeasure (T.V j)`
  (`weight_firstCovered_le`), and if `T.V j` holds of a prefix of `x`, then `firstCovered`
  holds of some prefix of `x` (`exists_firstCovered_prefixOf`).
* The requests `(|τ| − k, encode τ)` for `firstCovered T (2k) τ`, `k ≥ 1` (`testReq`), have
  total weight at most
  `∑_{k ≥ 1} 2^k 2^{-2k} = 1`, so Kraft–Chaitin gives `K(τ) ≤ |τ| − k + c'`. For `k` large and
  `τ` a prefix of `x`, that contradicts the bound on `K(x↾n)`.
-/

open scoped ENNReal

namespace Chaitin.Random

open Chaitin

section Test

variable (T : MLTest)

/-! ## Enumerating a test -/

/-- `σ` is enumerated into `T.V k` within `s` steps. -/
noncomputable def enumAt (s k : ℕ) (σ : List Bool) : Bool := (boundedEval T.re s (k, σ)).isSome

theorem enumAt_sound {s k : ℕ} {σ : List Bool} (h : enumAt T s k σ = true) : T.V k σ := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  exact (Part.mem_assert_iff.1 (boundedEval_sound T.re hx)).1

theorem enumAt_complete {k : ℕ} {σ : List Bool} (h : T.V k σ) : ∃ s, enumAt T s k σ = true := by
  obtain ⟨s, hs⟩ := boundedEval_complete T.re (a := (k, σ))
    (Part.mem_assert_iff.2 ⟨h, Part.mem_some ()⟩)
  exact ⟨s, Option.isSome_iff_exists.2 ⟨_, hs⟩⟩

theorem enumAt_mono {s s' k : ℕ} {σ : List Bool} (hs : s ≤ s') (h : enumAt T s k σ = true) :
    enumAt T s' k σ = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  exact Option.isSome_iff_exists.2 ⟨x, boundedEval_mono T.re hs hx⟩

theorem enumAt_primrec : Primrec fun p : (ℕ × ℕ) × List Bool => enumAt T p.1.1 p.1.2 p.2 :=
  Primrec.option_isSome.comp ((boundedEval_primrec T.re).comp (Primrec.fst.comp Primrec.fst)
    (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))

/-! ## Disjoint generators -/

/-- Some prefix of `τ` is enumerated into `T.V j` within `|τ|` steps. -/
noncomputable def coveredAt (j : ℕ) (τ : List Bool) : Bool :=
  (List.range (τ.length + 1)).any fun m => enumAt T τ.length j (τ.take m)

/-- `τ` is covered and no proper prefix of `τ` is. -/
noncomputable def firstCovered (j : ℕ) (τ : List Bool) : Bool :=
  coveredAt T j τ && (List.range τ.length).all fun m => !coveredAt T j (τ.take m)

theorem coveredAt_iff {j : ℕ} {τ : List Bool} :
    coveredAt T j τ = true ↔ ∃ m ≤ τ.length, enumAt T τ.length j (τ.take m) = true := by
  simp [coveredAt]

theorem firstCovered_iff {j : ℕ} {τ : List Bool} :
    firstCovered T j τ = true ↔ coveredAt T j τ = true ∧ ∀ m < τ.length, coveredAt T j (τ.take m) = false := by
  simp [firstCovered]

theorem firstCovered_prefixFree (j : ℕ) : PrefixFree fun τ => firstCovered T j τ = true := by
  intro u v hu huv
  by_contra hv
  have h1 := ((firstCovered_iff T).1 hu).1
  have h2 := ((firstCovered_iff T).1 huv).2 u.length (by
    simp only [List.length_append]; have := List.length_pos_of_ne_nil hv; omega)
  rw [List.take_left] at h2
  rw [h1] at h2
  cases h2

theorem exists_prefix_V {j : ℕ} {τ : List Bool} (h : firstCovered T j τ = true) :
    ∃ m ≤ τ.length, T.V j (τ.take m) := by
  obtain ⟨m, hm, hin⟩ := (coveredAt_iff T).1 ((firstCovered_iff T).1 h).1
  exact ⟨m, hm, enumAt_sound T hin⟩

open Classical in
/-- The shortest prefix of `τ` in `T.V j`. -/
noncomputable def lowV (j : ℕ) (τ : List Bool) : List Bool :=
  if h : ∃ m, m ≤ τ.length ∧ T.V j (τ.take m) then τ.take (Nat.find h) else []

theorem lowV_append_drop (j : ℕ) (τ : List Bool) : lowV T j τ ++ τ.drop (lowV T j τ).length = τ := by
  classical
  unfold lowV
  split
  · next h =>
    rw [List.length_take, min_eq_left (Nat.find_spec h).1]
    exact List.take_append_drop _ _
  · simp

theorem minimal_lowV {j : ℕ} {τ : List Bool} (h : firstCovered T j τ = true) : Minimal (T.V j) (lowV T j τ) := by
  classical
  have hex : ∃ m, m ≤ τ.length ∧ T.V j (τ.take m) := by
    obtain ⟨m, hm, hv⟩ := exists_prefix_V T h; exact ⟨m, hm, hv⟩
  have hspec := Nat.find_spec hex
  unfold lowV
  simp only [hex, ↓reduceDIte]
  refine ⟨hspec.2, fun u v huv hv hu => ?_⟩
  have hlen : u.length < Nat.find hex := by
    have := congrArg List.length huv
    simp only [List.length_append, List.length_take] at this
    have := List.length_pos_of_ne_nil hv
    omega
  have hu' : τ.take u.length = u := by
    have := congrArg (List.take u.length) huv
    rw [List.take_left, List.take_take, min_eq_left hlen.le] at this
    exact this.symm
  refine Nat.find_min hex hlen ⟨by omega, ?_⟩
  rw [hu']
  exact hu

open Classical in
theorem weight_firstCovered_le (j : ℕ) :
    ∑' τ, (if firstCovered T j τ = true then weight τ else 0) ≤ coverMeasure (T.V j) := by
  let ι : List Bool → List Bool × List Bool := fun τ => (lowV T j τ, τ.drop (lowV T j τ).length)
  have hι : Function.Injective ι := by
    intro τ τ' h
    rw [← lowV_append_drop T j τ, ← lowV_append_drop T j τ']
    exact congrArg (fun p : List Bool × List Bool => p.1 ++ p.2) h
  let G : List Bool × List Bool → ℝ≥0∞ := fun p =>
    if Minimal (T.V j) p.1 ∧ firstCovered T j (p.1 ++ p.2) = true then weight (p.1 ++ p.2) else 0
  calc ∑' τ, (if firstCovered T j τ = true then weight τ else 0)
      ≤ ∑' τ, G (ι τ) := by
        refine tsum_le_tsum fun τ => ?_
        by_cases hτ : firstCovered T j τ = true
        · have h1 : lowV T j τ ++ τ.drop (lowV T j τ).length = τ := lowV_append_drop T j τ
          simp only [G, ι, h1, hτ, minimal_lowV T hτ, and_self, ↓reduceIte, le_refl]
        · simp [hτ]
    _ ≤ ∑' p, G p := tsum_comp_le_tsum_of_injective hι G
    _ = ∑' μ, ∑' u, G (μ, u) := tsum_prod'
    _ ≤ ∑' μ, (if Minimal (T.V j) μ then weight μ else 0) := by
        refine tsum_le_tsum fun μ => ?_
        by_cases hμ : Minimal (T.V j) μ
        · simp only [G, hμ, true_and, ↓reduceIte]
          calc ∑' u, (if firstCovered T j (μ ++ u) = true then weight (μ ++ u) else 0)
              = weight μ * ∑' u, (if firstCovered T j (μ ++ u) = true then weight u else 0) := by
                rw [← ENNReal.tsum_mul_left]
                refine tsum_congr fun u => ?_
                split <;> simp [weight_append]
            _ ≤ weight μ * 1 := by
                gcongr
                convert kraft (fun u => firstCovered T j (μ ++ u) = true) ?_
                intro u v hu huv
                exact firstCovered_prefixFree T j (μ ++ u) v hu (by simpa using huv)
            _ = weight μ := mul_one _
        · simp [G, hμ]
    _ = coverMeasure (T.V j) := rfl

/-- If `T.V j` holds of a prefix of `x`, then `firstCovered T j` does. -/
theorem exists_firstCovered_prefixOf (x : ℕ → Bool) {j n : ℕ} (h : T.V j (prefixOf x n)) :
    ∃ m, firstCovered T j (prefixOf x m) = true := by
  classical
  obtain ⟨s, hs⟩ := enumAt_complete T h
  have hcov : ∃ L, coveredAt T j (prefixOf x L) = true := by
    refine ⟨max s n, (coveredAt_iff T).2 ⟨n, by simp [length_prefixOf], ?_⟩⟩
    rw [take_prefixOf _ (le_max_right _ _), length_prefixOf]
    exact enumAt_mono T (le_max_left _ _) hs
  refine ⟨Nat.find hcov, (firstCovered_iff T).2 ⟨Nat.find_spec hcov, fun m hm => ?_⟩⟩
  rw [length_prefixOf] at hm
  rw [take_prefixOf _ hm.le]
  simpa using Nat.find_min hcov hm

/-! ## The requests -/

/-- Request `(|τ| − k, encode τ)` for each `τ` with `firstCovered T (2k) τ` and `k ≥ 1`. -/
noncomputable def testReq (i : ℕ) : Option (ℕ × ℕ) :=
  (Encodable.decode₂ (ℕ × List Bool) i).bind fun p =>
    bif decide (1 ≤ p.1) && firstCovered T (2 * p.1) p.2 then some (p.2.length - p.1, Encodable.encode p.2)
    else none

theorem coveredAt_primrec : Primrec₂ (coveredAt T) :=
  Primrec.list_any (Primrec.list_range.comp (Primrec.succ.comp
    (Primrec.list_length.comp Primrec.snd)))
    ((enumAt_primrec T).comp (Primrec.pair (Primrec.pair
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.fst))
      (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))).to₂

theorem firstCovered_primrec : Primrec₂ (firstCovered T) :=
  Primrec.and.comp (coveredAt_primrec T) (Primrec.list_all (Primrec.list_range.comp
    (Primrec.list_length.comp Primrec.snd))
    (Primrec.not.comp ((coveredAt_primrec T).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))).to₂)

theorem testReq_primrec : Primrec (testReq T) :=
  Primrec.option_bind Primrec.decode₂ (Primrec.cond
    (Primrec.and.comp (Primrec.nat_le.comp (Primrec.const 1)
      (Primrec.fst.comp Primrec.snd)).decide
      ((firstCovered_primrec T).comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)))
    (Primrec.option_some.comp (Primrec.pair (Primrec.nat_sub.comp
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp Primrec.snd))
      (Primrec.encode.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.const none)).to₂

open Classical in
/-- The weight of the requests. -/
noncomputable def testReqWeight (p : ℕ × List Bool) : ℝ≥0∞ :=
  if 1 ≤ p.1 ∧ firstCovered T (2 * p.1) p.2 = true then 2⁻¹ ^ (p.2.length - p.1) else 0

theorem tsum_testReqWeight_le : ∑' p, testReqWeight T p ≤ 1 := by
  classical
  rw [tsum_prod']
  calc ∑' k, ∑' τ, testReqWeight T (k, τ)
      ≤ ∑' k : ℕ, (if 1 ≤ k then (2⁻¹ : ℝ≥0∞) ^ k else 0) := by
        refine tsum_le_tsum fun k => ?_
        by_cases hk : 1 ≤ k
        · simp only [testReqWeight, hk, true_and, ↓reduceIte]
          calc ∑' τ, (if firstCovered T (2 * k) τ = true then (2⁻¹ : ℝ≥0∞) ^ (τ.length - k) else 0)
              ≤ ∑' τ, 2 ^ k * (if firstCovered T (2 * k) τ = true then weight τ else 0) := by
                refine tsum_le_tsum fun τ => ?_
                split
                · exact inv_pow_sub_le _ _
                · simp
            _ = 2 ^ k * ∑' τ, (if firstCovered T (2 * k) τ = true then weight τ else 0) :=
                ENNReal.tsum_mul_left
            _ ≤ 2 ^ k * 2⁻¹ ^ (2 * k) := by
                gcongr
                exact (weight_firstCovered_le T _).trans (T.small _)
            _ = 2⁻¹ ^ k := by rw [two_pow_mul_inv_pow' (by omega), show 2 * k - k = k by omega]
        · simp [testReqWeight, hk]
    _ = ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
        rw [tsum_eq_zero_add' CompleteLattice.summable]
        simp
    _ = 1 := by
        rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

theorem testReq_weight (i : ℕ) : (testReq T i).elim 0 (fun p => (2⁻¹ : ℝ≥0∞) ^ p.1) =
    (Encodable.decode₂ (ℕ × List Bool) i).elim 0 (testReqWeight T) := by
  classical
  unfold testReq
  rcases Encodable.decode₂ (ℕ × List Bool) i with _ | ⟨k, τ⟩
  · rfl
  · by_cases h : 1 ≤ k ∧ firstCovered T (2 * k) τ = true <;> simp [testReqWeight, h]

theorem tsum_testReq_le : ∑' i, (testReq T i).elim 0 (fun p => (2⁻¹ : ℝ≥0∞) ^ p.1) ≤ 1 := by
  rw [tsum_congr (testReq_weight T), ← Function.Injective.tsum_eq
    (Encodable.encode_injective (α := ℕ × List Bool))
    (f := fun i => (Encodable.decode₂ (ℕ × List Bool) i).elim 0 (testReqWeight T))]
  · simpa using tsum_testReqWeight_le T
  · intro i hi
    rcases hd : Encodable.decode₂ (ℕ × List Bool) i with _ | p
    · simp [hd] at hi
    · exact ⟨p, Encodable.mem_decode₂.1 hd⟩

theorem length_of_firstCovered {k : ℕ} {τ : List Bool} (h : firstCovered T k τ = true) : k ≤ τ.length := by
  classical
  have h1 : weight τ ≤ ∑' σ, (if firstCovered T k σ = true then weight σ else 0) := by
    have := le_tsum (fun σ => if firstCovered T k σ = true then weight σ else 0) τ
    simpa [h] using this
  exact le_of_inv_pow_le ((h1.trans (weight_firstCovered_le T k)).trans (T.small k))

end Test

/-- **Schnorr's direction of Levin–Schnorr** for a universal machine `M`. A sequence whose
prefixes are incompressible is Martin-Löf random. -/
theorem UniversalMachine.mlRandom_of_K {M : List Bool →. ℕ} (hM : UniversalMachine M) {x : ℕ → Bool}
    (hx : ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K M (Encodable.encode (prefixOf x n)) + c) :
    MLRandom x := by
  intro T
  by_contra hT
  push Not at hT
  obtain ⟨c₀, hc₀⟩ := hx
  obtain ⟨c₁, hc₁⟩ := hM.kraft_chaitin (testReq_primrec T) (tsum_testReq_le T)
  set k := c₀ + c₁ + 1
  obtain ⟨n, hn⟩ := hT (2 * k)
  obtain ⟨m, hm⟩ := exists_firstCovered_prefixOf T x hn
  have hlen := length_of_firstCovered T hm
  rw [length_prefixOf] at hlen
  have hreq : testReq T (Encodable.encode (k, prefixOf x m)) =
      some (m - k, Encodable.encode (prefixOf x m)) := by
    have h' : (decide (1 ≤ k) && firstCovered T (2 * k) (prefixOf x m)) = true := by simp [hm, k]
    simp only [testReq, Encodable.encodek₂, Option.bind_some, h', Bool.cond_true, length_prefixOf]
  have : (m : ℕ∞) ≤ ((m - k + c₁ + c₀ : ℕ) : ℕ∞) :=
    calc (m : ℕ∞) ≤ K M (Encodable.encode (prefixOf x m)) + c₀ := hc₀ m
      _ ≤ ((m - k + c₁ : ℕ) : ℕ∞) + c₀ := by gcongr; exact hc₁ _ _ _ hreq
      _ = _ := by push_cast; ring
  have := Nat.cast_le.1 this
  omega

/-- **The halting probability of a universal machine is Martin-Löf random.** -/
theorem UniversalMachine.omega_mlRandom {M : List Bool →. ℕ} (hM : UniversalMachine M) :
    MLRandom (binBit (ΩOf M)) :=
  hM.mlRandom_of_K hM.chaitin

end Chaitin.Random
