import Chaitin.Computability.RandomFacts
import Chaitin.U2.Random.MartinLof

/-!
# Corollaries of the randomness of Ω_U2

The general theorems of `Chaitin.Computability.LevinSchnorr` and
`Chaitin.Computability.RandomFacts`, for U2: `Ω_U2` is positive (`omega2_pos`), the Levin–Schnorr
theorem (`mlRandom_iff_K`), the bits of `Ω_U2` are not computable (`Ω2bit_not_computable`),
`Ω_U2` is irrational (`omega2_irrational`) and not dyadic (`omega2_ne_dyadic`), the
floor bounds of `Ω2pre` are strict (`bitsVal_Ω2pre_lt`), and `Ω2bit` is the only binary expansion
of `Ω_U2` (`bitsValue_Ω2bit`, `eq_Ω2bit_of_bitsValue`).
-/

open scoped ENNReal

namespace Chaitin.U2

open Chaitin.AIT Chaitin.Random

theorem omega2_pos : 0 < Ω_U2 := haltingProb_Uf ▸ Uf_isOptimal.haltingProb_pos

/-- **The Levin–Schnorr theorem for U2.** -/
theorem mlRandom_iff_K {x : ℕ → Bool} :
    MLRandom x ↔ ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K Uf (Encodable.encode (prefixOf x n)) + c :=
  Uf_isOptimal.mlRandom_iff_K

/-- **The bits of `Ω_U2` are not computable.** -/
theorem Ω2bit_not_computable : ¬ Computable Ω2bit := omega_mlRandom.not_computable

/-- **`Ω_U2` is irrational.** -/
theorem omega2_irrational : Irrational Ω_U2.toReal :=
  haltingProb_Uf ▸ Uf_isOptimal.haltingProb_irrational

theorem omega2_ne_dyadic (m k : ℕ) : Ω_U2 ≠ (m : ℝ≥0∞) / 2 ^ k :=
  haltingProb_Uf ▸ Uf_isOptimal.haltingProb_ne_dyadic m k

/-- `bitsVal (Ω2pre n) < 2ⁿ Ω_U2`: the bits of `Ω2bit` after any prefix are not all `0`. -/
theorem bitsVal_Ω2pre_lt (n : ℕ) : (bitsVal (Ω2pre n) : ℝ≥0∞) < Ω_U2 * 2 ^ n :=
  bitsVal_binPre omega2_lt_one n ▸ haltingProb_Uf ▸ Uf_isOptimal.binFloor_lt n

/-- `Ω2bit` is a binary expansion of `Ω_U2`. -/
theorem bitsValue_Ω2bit : bitsValue Ω2bit = Ω_U2 := bitsValue_binBit omega2_lt_one

/-- **`Ω2bit` is the only binary expansion of `Ω_U2`.** -/
theorem eq_Ω2bit_of_bitsValue {b : ℕ → Bool} (h : bitsValue b = Ω_U2) : b = Ω2bit :=
  by
    have := Uf_isOptimal.eq_binBit_of_bitsValue (h.trans haltingProb_Uf.symm)
    rw [haltingProb_Uf] at this
    exact this

end Chaitin.U2
