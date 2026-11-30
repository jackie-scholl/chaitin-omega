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
the only binary expansion of `Ω_U2` (`bitsValue_binBit_Ω_U2`, `eq_binBit_Ω_U2_of_bitsValue`).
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

end Chaitin.U2
