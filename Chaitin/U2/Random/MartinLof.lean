import Chaitin.Computability.MartinLof
import Chaitin.U2.Random.Computable
import Chaitin.U2.Universal.AIT
import Chaitin.U2.Digits

/-!
# Ω_U2 is Martin-Löf random

U2 is a `UniversalMachine` (`U2_universal`): it is partial computable (`Uf_partrec`), its domain
is prefix-free (`halts_prefixFree`), and `K_invariance` holds with overhead `4·|σ|`. The
general theorems of `Chaitin.Random` apply: Chaitin's bound (`chaitin`), Kraft–Chaitin
(`kraft_chaitin`), Schnorr's direction of Levin–Schnorr (`mlRandom_of_K`), and the
Martin-Löf randomness of the binary expansion `Ω2bit` of `Ω_U2` (`omega_mlRandom`).
-/

open scoped ENNReal

namespace Chaitin.U2

open Chaitin.Random Chaitin.U2.Universal

/-! ## U2 is a universal machine -/

theorem U2_universal : UniversalMachine Uf where
  partrec := Uf_partrec
  prefixFree := halts_prefixFree
  invariance C hC hpf := by
    obtain ⟨σ, hσ⟩ := K_invariance C hC hpf
    exact ⟨4 * σ.length, fun y => by exact_mod_cast hσ y⟩

/-- The halting probability of `Uf` is `Ω_U2`. -/
theorem ΩOf_Uf : ΩOf Uf = Ω_U2 := rfl

/-! ## Randomness -/

/-- **Chaitin's theorem for U2.** The first `n` bits of `Ω_U2` have prefix complexity at least
`n − c` on U2. -/
theorem chaitin : ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K Uf (Encodable.encode (Ω2pre n)) + c := by
  simpa only [ΩOf_Uf, Ω2pre] using U2_universal.chaitin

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
