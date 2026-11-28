import Mathlib.Analysis.SpecificLimits.Basic
import Chaitin.Random.KraftChaitin

/-!
# `Ω` is Martin-Löf random

Schnorr's direction of the Levin–Schnorr theorem, for `Ω`. Suppose a test `T` covers `Ω`.

* `inV T s k σ`: `σ` is enumerated into `T.V k` within `s` steps.
* `WB T j τ`: some prefix of `τ` is enumerated into `T.V j` within `|τ|` steps, and no proper
  prefix of `τ` has that property. These words are prefix-free (`WB_prefixFree`), their weight
  is at most `coverMeasure (T.V j)` (`weight_WB_le`), and if `T.V j` holds of a prefix of `Ω`,
  then of some prefix of `Ω` `WB` holds (`exists_WB_Ωpre`).
* The requests `(|τ| − k, encode τ)` for `WB T (2k) τ`, `k ≥ 1`, have total weight at most
  `∑_{k ≥ 1} 2^k 2^{-2k} = 1`, so Kraft–Chaitin gives `K(τ) ≤ |τ| − k + c'`. For `k` large and
  `τ` a prefix of `Ω`, that contradicts `chaitin`.
-/

open scoped ENNReal

namespace Chaitin.Random

open Chaitin Chaitin.Universal

section Test

variable (T : MLTest)

/-! ## Enumerating a test -/

/-- A code enumerating the test. -/
noncomputable def tcode : Nat.Partrec.Code := Classical.choose (Nat.Partrec.Code.exists_code.1 T.re)

theorem tcode_eval (p : ℕ × Word) :
    (tcode T).eval (Encodable.encode p) =
      (Part.assert (T.V p.1 p.2) fun _ => Part.some ()).map Encodable.encode := by
  have h := Classical.choose_spec (Nat.Partrec.Code.exists_code.1 T.re)
  unfold tcode
  rw [h]
  simp [Encodable.encodek]

/-- `σ` is enumerated into `T.V k` within `s` steps. -/
noncomputable def inV (s k : ℕ) (σ : Word) : Bool :=
  (Nat.Partrec.Code.evaln s (tcode T) (Encodable.encode (k, σ))).isSome

theorem inV_sound {s k : ℕ} {σ : Word} (h : inV T s k σ = true) : T.V k σ := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  have := Nat.Partrec.Code.evaln_sound hx
  rw [tcode_eval] at this
  obtain ⟨u, hu, -⟩ := Part.mem_map_iff _ |>.1 this
  exact (Part.mem_assert_iff.1 hu).1

theorem inV_complete {k : ℕ} {σ : Word} (h : T.V k σ) : ∃ s, inV T s k σ = true := by
  have : Encodable.encode () ∈ (tcode T).eval (Encodable.encode (k, σ)) := by
    rw [tcode_eval]
    exact Part.mem_map _ (Part.mem_assert_iff.2 ⟨h, Part.mem_some _⟩)
  obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.1 this
  exact ⟨s, Option.isSome_iff_exists.2 ⟨_, hs⟩⟩

theorem inV_mono {s s' k : ℕ} {σ : Word} (hs : s ≤ s') (h : inV T s k σ = true) :
    inV T s' k σ = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  exact Option.isSome_iff_exists.2 ⟨x, Nat.Partrec.Code.evaln_mono hs hx⟩

theorem inV_primrec : Primrec fun p : (ℕ × ℕ) × Word => inV T p.1.1 p.1.2 p.2 :=
  Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp (Primrec.pair
    (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.const _))
    (Primrec.encode.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))))

/-! ## Disjoint generators -/

/-- Some prefix of `τ` is enumerated into `T.V j` within `|τ|` steps. -/
noncomputable def covB (j : ℕ) (τ : Word) : Bool :=
  (List.range (τ.length + 1)).any fun m => inV T τ.length j (τ.take m)

/-- `τ` is covered and no proper prefix of `τ` is. -/
noncomputable def WB (j : ℕ) (τ : Word) : Bool :=
  covB T j τ && (List.range τ.length).all fun m => !covB T j (τ.take m)

theorem covB_iff {j : ℕ} {τ : Word} :
    covB T j τ = true ↔ ∃ m ≤ τ.length, inV T τ.length j (τ.take m) = true := by
  simp [covB]

theorem WB_iff {j : ℕ} {τ : Word} :
    WB T j τ = true ↔ covB T j τ = true ∧ ∀ m < τ.length, covB T j (τ.take m) = false := by
  simp [WB]

theorem covB_append {j : ℕ} {τ : Word} (h : covB T j τ = true) (u : Word) :
    covB T j (τ ++ u) = true := by
  obtain ⟨m, hm, hin⟩ := (covB_iff T).1 h
  refine (covB_iff T).2 ⟨m, by simp; omega, ?_⟩
  rw [List.take_append_of_le_length hm]
  exact inV_mono T (by simp) hin

theorem WB_prefixFree (j : ℕ) : PrefixFree fun τ => WB T j τ = true := by
  intro u v hu huv
  by_contra hv
  have h1 := ((WB_iff T).1 hu).1
  have h2 := ((WB_iff T).1 huv).2 u.length (by
    simp only [List.length_append]; have := List.length_pos_of_ne_nil hv; omega)
  rw [List.take_left] at h2
  rw [h1] at h2
  cases h2

theorem exists_prefix_V {j : ℕ} {τ : Word} (h : WB T j τ = true) :
    ∃ m ≤ τ.length, T.V j (τ.take m) := by
  obtain ⟨m, hm, hin⟩ := (covB_iff T).1 ((WB_iff T).1 h).1
  exact ⟨m, hm, inV_sound T hin⟩

open Classical in
/-- The shortest prefix of `τ` in `T.V j`. -/
noncomputable def lowV (j : ℕ) (τ : Word) : Word :=
  if h : ∃ m, m ≤ τ.length ∧ T.V j (τ.take m) then τ.take (Nat.find h) else []

theorem lowV_append_drop (j : ℕ) (τ : Word) : lowV T j τ ++ τ.drop (lowV T j τ).length = τ := by
  classical
  unfold lowV
  split
  · next h =>
    rw [List.length_take, min_eq_left (Nat.find_spec h).1]
    exact List.take_append_drop _ _
  · simp

theorem minimal_lowV {j : ℕ} {τ : Word} (h : WB T j τ = true) : Minimal (T.V j) (lowV T j τ) := by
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
theorem weight_WB_le (j : ℕ) :
    ∑' τ, (if WB T j τ = true then weight τ else 0) ≤ coverMeasure (T.V j) := by
  let ι : Word → Word × Word := fun τ => (lowV T j τ, τ.drop (lowV T j τ).length)
  have hι : Function.Injective ι := by
    intro τ τ' h
    rw [← lowV_append_drop T j τ, ← lowV_append_drop T j τ']
    exact congrArg (fun p : Word × Word => p.1 ++ p.2) h
  let G : Word × Word → ℝ≥0∞ := fun p =>
    if Minimal (T.V j) p.1 ∧ WB T j (p.1 ++ p.2) = true then weight (p.1 ++ p.2) else 0
  calc ∑' τ, (if WB T j τ = true then weight τ else 0)
      ≤ ∑' τ, G (ι τ) := by
        refine tsum_le_tsum fun τ => ?_
        by_cases hτ : WB T j τ = true
        · have h1 : lowV T j τ ++ τ.drop (lowV T j τ).length = τ := lowV_append_drop T j τ
          simp only [G, ι, h1, hτ, minimal_lowV T hτ, and_self, ↓reduceIte, le_refl]
        · simp [hτ]
    _ ≤ ∑' p, G p := tsum_comp_le_tsum_of_injective hι G
    _ = ∑' μ, ∑' u, G (μ, u) := tsum_prod'
    _ ≤ ∑' μ, (if Minimal (T.V j) μ then weight μ else 0) := by
        refine tsum_le_tsum fun μ => ?_
        by_cases hμ : Minimal (T.V j) μ
        · simp only [G, hμ, true_and, ↓reduceIte]
          calc ∑' u, (if WB T j (μ ++ u) = true then weight (μ ++ u) else 0)
              = weight μ * ∑' u, (if WB T j (μ ++ u) = true then weight u else 0) := by
                rw [← ENNReal.tsum_mul_left]
                refine tsum_congr fun u => ?_
                split <;> simp [weight_append]
            _ ≤ weight μ * 1 := by
                gcongr
                convert kraft (fun u => WB T j (μ ++ u) = true) ?_
                intro u v hu huv
                exact WB_prefixFree T j (μ ++ u) v hu (by simpa using huv)
            _ = weight μ := mul_one _
        · simp [G, hμ]
    _ = coverMeasure (T.V j) := rfl

theorem take_prefixOf (x : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    (prefixOf x n).take m = prefixOf x m := by
  simp [prefixOf, ← List.map_take, List.take_range, min_eq_left h]

/-- If `T.V j` holds of a prefix of `Ω`, then `WB T j` does. -/
theorem exists_WB_Ωpre {j n : ℕ} (h : T.V j (Ωpre n)) : ∃ m, WB T j (Ωpre m) = true := by
  classical
  obtain ⟨s, hs⟩ := inV_complete T h
  have hcov : ∃ L, covB T j (Ωpre L) = true := by
    refine ⟨max s n, (covB_iff T).2 ⟨n, by simp [Ωpre, length_prefixOf], ?_⟩⟩
    rw [Ωpre, take_prefixOf _ (le_max_right _ _), ← Ωpre, Ωpre, length_prefixOf, ← Ωpre]
    exact inV_mono T (le_max_left _ _) hs
  refine ⟨Nat.find hcov, (WB_iff T).2 ⟨Nat.find_spec hcov, fun m hm => ?_⟩⟩
  rw [Ωpre, length_prefixOf] at hm
  rw [Ωpre, take_prefixOf _ hm.le, ← Ωpre]
  simpa using Nat.find_min hcov hm

/-! ## The requests -/

/-- Request `(|τ| − k, encode τ)` for each `τ` with `WB T (2k) τ` and `k ≥ 1`. -/
noncomputable def mlReq (i : ℕ) : Option (ℕ × ℕ) :=
  (Encodable.decode₂ (ℕ × Word) i).bind fun p =>
    bif decide (1 ≤ p.1) && WB T (2 * p.1) p.2 then some (p.2.length - p.1, Encodable.encode p.2)
    else none

theorem covB_primrec : Primrec₂ (covB T) :=
  Primrec.list_any (Primrec.list_range.comp (Primrec.succ.comp
    (Primrec.list_length.comp Primrec.snd)))
    ((inV_primrec T).comp (Primrec.pair (Primrec.pair
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.fst))
      (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))).to₂

theorem WB_primrec : Primrec₂ (WB T) :=
  Primrec.and.comp (covB_primrec T) (Primrec.list_all (Primrec.list_range.comp
    (Primrec.list_length.comp Primrec.snd))
    (Primrec.not.comp ((covB_primrec T).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))).to₂)

theorem mlReq_primrec : Primrec (mlReq T) :=
  Primrec.option_bind Primrec.decode₂ (Primrec.cond
    (Primrec.and.comp (Primrec.nat_le.comp (Primrec.const 1)
      (Primrec.fst.comp Primrec.snd)).decide
      ((WB_primrec T).comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)))
    (Primrec.option_some.comp (Primrec.pair (Primrec.nat_sub.comp
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp Primrec.snd))
      (Primrec.encode.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.const none)).to₂

theorem inv_pow_sub_le (a k : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ (a - k) ≤ 2 ^ k * 2⁻¹ ^ a := by
  rcases le_or_gt k a with h | h
  · rw [show a = (a - k) + k by omega, pow_add, Nat.add_sub_cancel, mul_comm, mul_assoc,
      mul_comm (2⁻¹ ^ k), pow_mul_inv_pow, mul_one]
  · rw [show a - k = 0 by omega, pow_zero, show k = (k - a) + a by omega, pow_add, mul_assoc,
      pow_mul_inv_pow, mul_one]
    exact one_le_pow₀ (by norm_num)

open Classical in
/-- The weight of the requests. -/
noncomputable def reqW (p : ℕ × Word) : ℝ≥0∞ :=
  if 1 ≤ p.1 ∧ WB T (2 * p.1) p.2 = true then 2⁻¹ ^ (p.2.length - p.1) else 0

theorem tsum_reqW_le : ∑' p, reqW T p ≤ 1 := by
  classical
  rw [tsum_prod']
  calc ∑' k, ∑' τ, reqW T (k, τ)
      ≤ ∑' k : ℕ, (if 1 ≤ k then (2⁻¹ : ℝ≥0∞) ^ k else 0) := by
        refine tsum_le_tsum fun k => ?_
        by_cases hk : 1 ≤ k
        · simp only [reqW, hk, true_and, ↓reduceIte]
          calc ∑' τ, (if WB T (2 * k) τ = true then (2⁻¹ : ℝ≥0∞) ^ (τ.length - k) else 0)
              ≤ ∑' τ, 2 ^ k * (if WB T (2 * k) τ = true then weight τ else 0) := by
                refine tsum_le_tsum fun τ => ?_
                split
                · exact inv_pow_sub_le _ _
                · simp
            _ = 2 ^ k * ∑' τ, (if WB T (2 * k) τ = true then weight τ else 0) :=
                ENNReal.tsum_mul_left
            _ ≤ 2 ^ k * 2⁻¹ ^ (2 * k) := by
                gcongr
                exact (weight_WB_le T _).trans (T.small _)
            _ = 2⁻¹ ^ k := by
                rw [two_mul, pow_add, ← mul_assoc, pow_mul_inv_pow, one_mul]
        · simp [reqW, hk]
    _ = ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
        rw [tsum_eq_zero_add' CompleteLattice.summable]
        simp
    _ = 1 := by
        rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

theorem ofReal_wt (i : ℕ) :
    ENNReal.ofReal (wt (mlReq T) i) = (Encodable.decode₂ (ℕ × Word) i).elim 0 (reqW T) := by
  classical
  unfold wt dOf mlReq
  rcases Encodable.decode₂ (ℕ × Word) i with _ | ⟨k, τ⟩
  · simp
  · simp only [Option.bind_some, Option.elim_some]
    cases hb : (decide (1 ≤ k) && WB T (2 * k) τ)
    · have hn : ¬ (1 ≤ k ∧ WB T (2 * k) τ = true) := by
        intro hc; simp [hc.1, hc.2] at hb
      simp [reqW, hn]
    · have hy : 1 ≤ k ∧ WB T (2 * k) τ = true := by simpa using hb
      simp only [Bool.cond_true, Option.isSome_some, ↓reduceIte, Option.map_some,
        Option.getD_some, reqW, hy, and_self]
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num

theorem S_mlReq_le (n : ℕ) : S (mlReq T) n ≤ 1 := by
  have hnn : ∀ i ∈ Finset.range n, 0 ≤ wt (mlReq T) i := fun i _ => wt_nonneg _ i
  have h : ENNReal.ofReal (S (mlReq T) n) ≤ 1 := by
    rw [S, ENNReal.ofReal_sum_of_nonneg hnn]
    calc ∑ i ∈ Finset.range n, ENNReal.ofReal (wt (mlReq T) i)
        ≤ ∑' i, ENNReal.ofReal (wt (mlReq T) i) := sum_le_tsum _
      _ = ∑' i, (Encodable.decode₂ (ℕ × Word) i).elim 0 (reqW T) := tsum_congr (ofReal_wt T)
      _ = ∑' p, reqW T p := by
          rw [← Function.Injective.tsum_eq (Encodable.encode_injective (α := ℕ × Word)) (f := fun i =>
            (Encodable.decode₂ (ℕ × Word) i).elim 0 (reqW T))]
          · simp
          · intro i hi
            rcases hd : Encodable.decode₂ (ℕ × Word) i with _ | p
            · simp [hd] at hi
            · exact ⟨p, Encodable.mem_decode₂.1 hd⟩
      _ ≤ 1 := tsum_reqW_le T
  exact ENNReal.ofReal_le_one.1 h

theorem le_of_inv_pow_le {a b : ℕ} (h : (2 : ℝ≥0∞)⁻¹ ^ a ≤ 2⁻¹ ^ b) : b ≤ a := by
  by_contra hlt
  push Not at hlt
  have h2 : (2 : ℝ≥0∞) ^ b * 2⁻¹ ^ a ≤ 1 :=
    calc (2 : ℝ≥0∞) ^ b * 2⁻¹ ^ a ≤ 2 ^ b * 2⁻¹ ^ b := by gcongr
      _ = 1 := pow_mul_inv_pow b
  have h3 : (2 : ℝ≥0∞) ^ b * 2⁻¹ ^ a = 2 ^ (b - a) := by
    conv_lhs => rw [show b = (b - a) + a by omega]
    rw [pow_add, mul_assoc, pow_mul_inv_pow, mul_one]
  have h4 : (2 : ℝ≥0∞) ≤ 2 ^ (b - a) :=
    calc (2 : ℝ≥0∞) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (b - a) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [h3] at h2
  exact absurd (h4.trans h2) (by norm_num)

theorem length_of_WB {k : ℕ} {τ : Word} (h : WB T k τ = true) : k ≤ τ.length := by
  classical
  have h1 : weight τ ≤ ∑' σ, (if WB T k σ = true then weight σ else 0) := by
    have := le_tsum (fun σ => if WB T k σ = true then weight σ else 0) τ
    simpa [h] using this
  exact le_of_inv_pow_le ((h1.trans (weight_WB_le T k)).trans (T.small k))

end Test

/-- **`Ω` is Martin-Löf random.** -/
theorem omega_mlRandom : MLRandom Ωbit := by
  intro T
  by_contra hT
  push Not at hT
  obtain ⟨c₀, hc₀⟩ := chaitin
  obtain ⟨c₁, hc₁⟩ := kraft_chaitin (mlReq_primrec T) (S_mlReq_le T)
  obtain ⟨n, hn⟩ := hT (2 * (c₀ + c₁ + 2))
  obtain ⟨m, hm⟩ := exists_WB_Ωpre T (j := 2 * (c₀ + c₁ + 2)) hn
  have hlen := length_of_WB T hm
  rw [Ωpre, length_prefixOf] at hlen
  have hreq : mlReq T (Encodable.encode (c₀ + c₁ + 2, Ωpre m)) =
      some (m - (c₀ + c₁ + 2), Encodable.encode (Ωpre m)) := by
    have h' : (decide (1 ≤ c₀ + c₁ + 2) && WB T (2 * (c₀ + c₁ + 2)) (Ωpre m)) = true := by
      simp [hm]
    simp only [mlReq, Encodable.encodek₂, Option.bind_some, h', Bool.cond_true]
    rw [Ωpre, length_prefixOf]
  have hK := hc₁ _ _ _ hreq
  have hC := hc₀ m
  have : (m : ℕ∞) ≤ ((m - (c₀ + c₁ + 2) + 1 + c₁ + c₀ : ℕ) : ℕ∞) := by
    calc (m : ℕ∞) ≤ K Uf (Encodable.encode (Ωpre m)) + c₀ := hC
      _ ≤ ((m - (c₀ + c₁ + 2) + 1 + c₁ : ℕ) : ℕ∞) + c₀ := by gcongr
      _ = _ := by push_cast; ring
  have := Nat.cast_le.1 this
  omega

end Chaitin.Random
