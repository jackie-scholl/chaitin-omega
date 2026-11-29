import Chaitin.Computability.Random
import Chaitin.U.Omega
import Chaitin.U.Universal.Uf

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# Milestone 3: the statements for `U`

* `omega_pos`, `omega_lt_one`: `0 < Ω < 1`, so `Ω` is a real number in `(0, 1)`.
* `Ωbit`, `Ωpre`: the binary expansion of `Ω` (`binBit`, `binPre` of
  `Chaitin.Computability.Random`): `val (Ωpre n) ≤ 2ⁿ Ω < val (Ωpre n) + 1` for every `n`
  (`val_Ωpre_le`, `lt_val_Ωpre`). Since a random sequence does not end in zeros, randomness of
  `Ωbit` implies that `Ω` is not dyadic (not formalized here).
-/

open scoped ENNReal

namespace Chaitin.U.Random

open Chaitin Chaitin.Universal Chaitin.Random Chaitin.U.Universal

/-! ## `0 < Ω < 1` -/

theorem omega_le_one : Ω ≤ 1 := by
  classical
  simpa [Ω, tail] using kraft Halts halts_prefixFree

theorem omega_ne_top : Ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top omega_le_one

theorem halts_pct : Halts prog!"%" := halts_of_haltsWithin (n := 1) (by decide)

@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
theorem omega_pos : 0 < Ω := by
  have h := weight_le_omega_of_finset {prog!"%"} (by simpa using halts_pct)
  rw [Finset.sum_singleton] at h
  exact lt_of_lt_of_le (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _) h

/-- Seven zero bits: the character `NUL`, which no program contains. -/
def nul : Word := List.replicate 7 false

theorem decode_replicate_false : ∀ k < 8, decode (List.replicate k false) = none := by decide

theorem not_halts_of_prefix_nul {u v : Word} (h : u ++ v = nul) : ¬ Halts u := by
  rintro ⟨P, d, hd, -⟩
  have hu : u = List.replicate u.length false := by
    have := congrArg (List.take u.length) h
    simp only [List.take_left, nul, List.take_replicate] at this
    rw [this]; simp
  have hlen : u.length < 8 := by
    have := congrArg List.length h; simp [nul] at this; omega
  rw [hu, decode_replicate_false _ hlen] at hd
  cases hd

theorem parse_nul : parse nul = none := by decide

theorem not_halts_nul_append (v : Word) : ¬ Halts (nul ++ v) := by
  rintro ⟨P, d, hd, -⟩
  simp [decode, parse_eq_none_append parse_nul] at hd

@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
theorem omega_lt_one : Ω < 1 := by
  classical
  let S : Word → Prop := fun w => Halts w ∨ w = nul
  have hS : PrefixFree S := by
    rintro u v (hu | rfl) (huv | huv)
    · exact halts_prefixFree u v hu huv
    · exact absurd hu (not_halts_of_prefix_nul huv)
    · exact absurd huv (not_halts_nul_append v)
    · simpa using huv
  have hk := kraft S hS
  have hsplit : ∀ w, (if S w then weight w else 0) =
      (if Halts w then weight w else 0) + (if w = nul then weight w else 0) := by
    intro w
    by_cases hw : w = nul
    · subst hw
      have : ¬ Halts nul := by simpa using not_halts_nul_append []
      simp [S, this]
    · simp [S, hw]
  have hΩ : ∑' w, (if Halts w then weight w else 0) = Ω := by simp [Ω, tail]
  have heq : Ω + weight nul = ∑' w, (if S w then weight w else 0) := by
    rw [tsum_congr hsplit, tsum_add, hΩ, tsum_ite_eq]
  have hle : Ω + weight nul ≤ 1 := by rw [heq]; convert hk
  refine lt_of_lt_of_le (ENNReal.lt_add_right omega_ne_top ?_) hle
  simp [weight, nul]

/-! ## The binary expansion of `Ω` -/

noncomputable def ΩR : ℝ := Ω.toReal

theorem ΩR_nonneg : 0 ≤ ΩR := ENNReal.toReal_nonneg

/-- `⌊2ⁿ Ω⌋`. -/
noncomputable def ΩA (n : ℕ) : ℕ := binA Ω n

/-- Bit `n` of `Ω` (bit `0` is the coefficient of `1/2`). -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
noncomputable def Ωbit (n : ℕ) : Bool := binBit Ω n

/-- The first `n` bits of `Ω`. -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
noncomputable def Ωpre (n : ℕ) : Word := binPre Ω n

theorem ΩA_succ (n : ℕ) : ΩA (n + 1) = 2 * ΩA n + (Ωbit n).toNat := binA_succ Ω n

theorem ΩR_lt_one : ΩR < 1 := by
  rw [ΩR, ← ENNReal.toReal_one]
  exact ENNReal.toReal_strict_mono ENNReal.one_ne_top omega_lt_one

theorem val_Ωpre (n : ℕ) : val (Ωpre n) = ΩA n := val_binPre omega_lt_one n

theorem ofReal_ΩR_mul (n : ℕ) : ENNReal.ofReal (ΩR * 2 ^ n) = Ω * 2 ^ n :=
  ofReal_toReal_mul omega_ne_top n

theorem ΩA_le (n : ℕ) : (ΩA n : ℝ≥0∞) ≤ Ω * 2 ^ n := binA_le omega_ne_top n

theorem lt_ΩA (n : ℕ) : Ω * 2 ^ n < ΩA n + 1 := lt_binA omega_ne_top n

theorem val_Ωpre_le (n : ℕ) : (val (Ωpre n) : ℝ≥0∞) ≤ Ω * 2 ^ n := val_Ωpre n ▸ ΩA_le n

theorem lt_val_Ωpre (n : ℕ) : Ω * 2 ^ n < val (Ωpre n) + 1 := val_Ωpre n ▸ lt_ΩA n

end Chaitin.U.Random
