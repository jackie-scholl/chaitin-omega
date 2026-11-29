import Chaitin.Computability.MartinLof
import Chaitin.Computability.Measure
import Chaitin.U2.Random.Computable
import Chaitin.U2.Universal.AIT
import Chaitin.U2.Digits

/-!
# Ω_U2 is Martin-Löf random

U2 is an optimal machine, `IsOptimal` (`U2_universal`): it is partial computable
(`Uf_partrec`), its domain is prefix-free (`halts_prefixFree`), and it runs every partial
computable prefix-free machine after a fixed program (`U2_ait_universal`). The
general theorems of `Chaitin.Random` apply: Chaitin's bound (`chaitin`), Kraft–Chaitin
(`kraft_chaitin`), Schnorr's direction of Levin–Schnorr (`mlRandom_of_K`), and the
Martin-Löf randomness of the binary expansion `Ω2bit` of `Ω_U2` (`omega_mlRandom`, and against
the fair-coin measure on Cantor space, `omega_mlRandom_cantor`).
-/

open scoped ENNReal

namespace Chaitin.U2

open Chaitin.Random Chaitin.U2.Universal

/-! ## U2 is an optimal machine -/

theorem U2_universal : IsOptimal Uf :=
  .of_simulation Uf_partrec (by simpa only [dom_Uf] using halts_prefixFree) fun C hC hpf =>
    let ⟨σ, hσ⟩ := U2_ait_universal C hC hpf
    ⟨σ.toBits, hσ⟩

/-- The halting probability of `Uf` is `Ω_U2`. -/
theorem ΩOf_Uf : ΩOf Uf = Ω_U2 := by
  rw [ΩOf_eq_tailOf, show (fun w => (Uf w).Dom) = Halts from funext fun _ => propext dom_Uf]
  rfl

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

/-- **`Ω_U2` is Martin-Löf random**, in the textbook form: for every uniformly c.e. family of open
sets `Vₖ` of fair-coin measure at most `2^{-k}`, the binary expansion of `Ω_U2` is outside some
`Vₖ`. -/
theorem omega_mlRandom_cantor (V : ℕ → List Bool → Prop)
    (re : REPred fun p : ℕ × List Bool => V p.1 p.2)
    (small : ∀ k, cantor {x | ∃ n, V k (prefixOf x n)} ≤ 2⁻¹ ^ k) :
    Ω2bit ∉ ⋂ k, {x | ∃ n, V k (prefixOf x n)} :=
  (mlRandom_iff_forall_not_mem _).1 omega_mlRandom (MLTest.ofCantor V re small)

end Chaitin.U2
