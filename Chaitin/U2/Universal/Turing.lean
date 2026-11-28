import Chaitin.U2.Universal.AIT
import Chaitin.Universal.Turing

/-!
# U2 is Turing universal

The data for input `n` is `encIn n`, as for `U` (`Chaitin.Universal.Turing`). A partial
computable `g : ℕ →. ℕ` read from `encIn n` has a prefix-free domain, so `U2_ait_universal`
gives a U2 text for it.
-/

namespace Chaitin.U2.Universal

open Chaitin.U2
open Chaitin.Universal (outVal encIn onEncIn onEncIn_encIn onEncIn_partrec onEncIn_prefixFree)

/-- **U2 is Turing universal.** Every partial computable `g : ℕ →. ℕ` has a U2 text `t` such
that U2 halts on `t` followed by the data `encIn n` exactly when `g n` is defined, and then
register `a` holds `outVal (g n)`. -/
theorem U2_turing_universal (g : ℕ →. ℕ) (hg : Partrec g) :
    ∃ t : Text, ∀ n : ℕ,
      (Halts (t.toBits ++ encIn n) ↔ (g n).Dom) ∧
      ∀ m ∈ g n, HaltsWith (t.toBits ++ encIn n) (outVal m) := by
  obtain ⟨σ, hσ⟩ := U2_ait_universal _ (onEncIn_partrec hg) (onEncIn_prefixFree g)
  exact ⟨σ, fun n => by simpa [onEncIn_encIn] using hσ (encIn n)⟩

/-- Turing universality as an equation of partial functions. -/
theorem U2_computes (g : ℕ →. ℕ) (hg : Partrec g) :
    ∃ t : Text, ∀ n : ℕ, Uf (t.toBits ++ encIn n) = g n := by
  obtain ⟨σ, hσ⟩ := U2_ait_computes _ (onEncIn_partrec hg) (onEncIn_prefixFree g)
  exact ⟨σ, fun n => by rw [hσ, onEncIn_encIn]⟩

end Chaitin.U2.Universal
