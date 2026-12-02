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
left-c.e. (`exists_computable_tendsto_Ω_U2`).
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
