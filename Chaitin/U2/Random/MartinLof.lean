module

public import Chaitin.Computability.MartinLof
public import Chaitin.Computability.Measure
public import Chaitin.U2.Random.Computable
public import Chaitin.U2.Universal.AIT
public import Chaitin.U2.Digits

/-!
# Ω_U2 is Martin-Löf random

U2 is an optimal machine, `IsOptimal` (`Uf_isOptimal`): it is partial computable
(`Uf_partrec`), its domain is prefix-free (`halts_prefixFree`), and it runs every partial
computable prefix-free machine after a fixed program (`ait_universal`). The
general theorems of `Chaitin.AIT` and `Chaitin.Random` apply: Chaitin's bound
(`exists_le_K_binPrefix_Ω_U2_add`), Kraft–Chaitin (`kraft_chaitin`), Schnorr's direction of
Levin–Schnorr (`mlRandom_of_K`), and the Martin-Löf randomness of the binary expansion
`binBit Ω_U2` of `Ω_U2` (`mlRandom_binBit_Ω_U2`, and against the fair-coin measure on Cantor space,
`mlRandom_binBit_Ω_U2_cantor`).
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

open Chaitin.AIT Chaitin.Random Chaitin.U2.Universal

/-! ## U2 is an optimal machine -/

theorem Uf_isOptimal : IsOptimal Uf :=
  .of_simulation Uf_partrec (by simpa only [dom_Uf] using halts_prefixFree) fun C hC hpf =>
    let ⟨σ, hσ⟩ := ait_universal C hC hpf
    ⟨σ.toBits, hσ⟩

/-- The halting probability of `Uf` is `Ω_U2`. -/
theorem haltingProb_Uf : haltingProb Uf = Ω_U2 := by
  rw [haltingProb_eq_tailOf, show (fun w => (Uf w).Dom) = Halts from funext fun _ => propext dom_Uf]
  rfl

/-! ## Randomness -/

/-- **Chaitin's theorem for U2.** The first `n` bits of `Ω_U2` have prefix complexity at least
`n − c` on U2. -/
theorem exists_le_K_binPrefix_Ω_U2_add :
    ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K Uf (Encodable.encode (binPrefix Ω_U2 n)) + c := by
  simpa only [haltingProb_Uf] using Uf_isOptimal.exists_le_K_binPrefix_add

/-- **Kraft–Chaitin for U2.** -/
theorem kraft_chaitin {req : ℕ → Option (ℕ × ℕ)} (hreq : Primrec req)
    (hW : ∑' i, reqWeight (req i) ≤ 1) :
    ∃ c : ℕ, ∀ i d y, req i = some (d, y) → K Uf y ≤ (d + c : ℕ) :=
  Uf_isOptimal.kraft_chaitin hreq hW

/-- **Schnorr's direction of Levin–Schnorr, for U2.** -/
theorem mlRandom_of_K {x : ℕ → Bool}
    (hx : ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K Uf (Encodable.encode (prefixOf x n)) + c) :
    MLRandom x :=
  Uf_isOptimal.mlRandom_of_K hx

/-- **`Ω_U2` is Martin-Löf random.** -/
theorem mlRandom_binBit_Ω_U2 : MLRandom (binBit Ω_U2) :=
  mlRandom_of_K exists_le_K_binPrefix_Ω_U2_add

/-- **`Ω_U2` is Martin-Löf random**, in the textbook form: for every uniformly c.e. family of open
sets `Vₖ` of fair-coin measure at most `2^{-k}`, the binary expansion of `Ω_U2` is outside some
`Vₖ`. -/
theorem mlRandom_binBit_Ω_U2_cantor (V : ℕ → List Bool → Prop)
    (re : REPred fun p : ℕ × List Bool => V p.1 p.2)
    (small : ∀ k, cantor {x | ∃ n, V k (prefixOf x n)} ≤ 2⁻¹ ^ k) :
    binBit Ω_U2 ∉ ⋂ k, {x | ∃ n, V k (prefixOf x n)} :=
  (mlRandom_iff_forall_not_mem _).1 mlRandom_binBit_Ω_U2 (MLTest.ofCantor V re small)

end Chaitin.U2
