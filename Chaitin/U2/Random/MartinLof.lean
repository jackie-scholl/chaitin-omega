import Chaitin.Computability.MartinLof
import Chaitin.U2.Random.Computable
import Chaitin.U2.Omega

/-!
# Ω_U2 is Martin-Löf random

U2 is a `UniversalMachine` (`U2_universal`): it is partial computable (`Uf_partrec`), its domain
is prefix-free (`halts_prefixFree`), and `K_invariance` holds with overhead `4·|σ|`. The
general `UniversalMachine.omega_lt_one` then gives `Ω_U2 < 1`; `omega2_lt_one` is a direct proof
(no word starting with the bit `0` is a program, so `Ω_U2 ≤ 1/2`). The
general theorems of `Chaitin.Random` apply: Chaitin's bound (`chaitin`), Kraft–Chaitin
(`kraft_chaitin`), Schnorr's direction of Levin–Schnorr (`mlRandom_of_K`), and the
Martin-Löf randomness of the binary expansion `Ω2bit` of `Ω_U2` (`omega_mlRandom`).
-/

open scoped ENNReal

namespace Chaitin.U2

open Chaitin.Random Chaitin.U2.Universal
open Chaitin.Universal (K)

/-! ## `Ω_U2 < 1` -/

theorem parse_false : parse [false] = none := by decide

theorem not_halts_nil : ¬ Halts [] := not_halts_of_decode_none (by decide)

theorem not_halts_false_append (u : Word) : ¬ Halts ([false] ++ u) :=
  not_halts_of_parse_none parse_false u

theorem not_halts_of_prefix_false {u v : Word} (h : u ++ v = [false]) : ¬ Halts u := by
  rcases u with _ | ⟨b, u⟩
  · exact not_halts_nil
  · obtain ⟨rfl, hu⟩ := List.cons_eq_cons.1 h
    obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 hu
    simpa using not_halts_false_append []

theorem omega2_lt_one : Ω_U2 < 1 := by
  classical
  let S : Word → Prop := fun w => Halts w ∨ w = [false]
  have hS : PrefixFree S := by
    rintro u v (hu | rfl) (huv | huv)
    · exact halts_prefixFree u v hu huv
    · exact absurd hu (not_halts_of_prefix_false huv)
    · exact absurd huv (not_halts_false_append v)
    · simpa using huv
  have hk := kraft S hS
  have hsplit : ∀ w, (if S w then weight w else 0) =
      (if Halts w then weight w else 0) + (if w = [false] then weight w else 0) := by
    intro w
    by_cases hw : w = [false]
    · subst hw
      have : ¬ Halts [false] := by simpa using not_halts_false_append []
      simp [S, this]
    · simp [S, hw]
  have hΩ : ∑' w, (if Halts w then weight w else 0) = Ω_U2 := by simp [Ω_U2, tailOf]
  have heq : Ω_U2 + weight [false] = ∑' w, (if S w then weight w else 0) := by
    rw [tsum_congr hsplit, tsum_add, hΩ, tsum_ite_eq]
  have hle : Ω_U2 + weight [false] ≤ 1 := by rw [heq]; convert hk
  refine lt_of_lt_of_le (ENNReal.lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top
    omega2_le_one) ?_) hle
  simp [weight]

/-! ## U2 is a universal machine -/

theorem U2_universal : UniversalMachine Uf where
  partrec := Uf_partrec
  prefixFree := halts_prefixFree
  invariance C hC hpf := by
    obtain ⟨σ, hσ⟩ := K_invariance C hC hpf
    exact ⟨4 * σ.length, fun y => by exact_mod_cast hσ y⟩

/-! ## The binary expansion of `Ω_U2` -/

/-- Bit `n` of `Ω_U2` (bit `0` is the coefficient of `1/2`). -/
noncomputable def Ω2bit (n : ℕ) : Bool := binBit Ω_U2 n

/-- The first `n` bits of `Ω_U2`. -/
noncomputable def Ω2pre (n : ℕ) : Word := binPre Ω_U2 n

theorem val_Ω2pre_le (n : ℕ) : (val (Ω2pre n) : ℝ≥0∞) ≤ Ω_U2 * 2 ^ n :=
  val_binPre omega2_lt_one n ▸ binA_le (ne_top_of_lt omega2_lt_one) n

theorem lt_val_Ω2pre (n : ℕ) : Ω_U2 * 2 ^ n < val (Ω2pre n) + 1 :=
  val_binPre omega2_lt_one n ▸ lt_binA (ne_top_of_lt omega2_lt_one) n

/-! ## Randomness -/

/-- **Chaitin's theorem for U2.** The first `n` bits of `Ω_U2` have prefix complexity at least
`n − c` on U2. -/
theorem chaitin : ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K Uf (Encodable.encode (Ω2pre n)) + c :=
  U2_universal.chaitin

/-- **Kraft–Chaitin for U2.** -/
theorem kraft_chaitin {req : ℕ → Option (ℕ × ℕ)} (hreq : Primrec req)
    (hW : ∑' i, (req i).elim 0 (fun p => (2⁻¹ : ℝ≥0∞) ^ p.1) ≤ 1) :
    ∃ c : ℕ, ∀ i d y, req i = some (d, y) → K Uf y ≤ (d + c : ℕ) :=
  U2_universal.kraft_chaitin hreq hW

/-- **Schnorr's direction of Levin–Schnorr, for U2.** -/
theorem mlRandom_of_K {x : ℕ → Bool}
    (hx : ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K Uf (Encodable.encode (prefixOf x n)) + c) :
    MLRandom x :=
  U2_universal.mlRandom_of_K hx

/-- **`Ω_U2` is Martin-Löf random.** -/
theorem omega_mlRandom : MLRandom Ω2bit := mlRandom_of_K chaitin

end Chaitin.U2
