import Chaitin.Computability.EncIn
import Chaitin.U.Universal.AIT

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# `U` is Turing universal

The data for input `n` is `encIn n` (`Chaitin.Computability.EncIn`). A partial computable
`g : ℕ →. ℕ` read from the data `encIn n` is a partial computable function with a prefix-free
domain, so `U_ait_universal` gives a program for it.
-/

namespace Chaitin.U.Universal

open Chaitin Chaitin.Universal

/-- **`U` is Turing universal.** Every partial computable `g : ℕ →. ℕ` has a program text `t`
such that `U` halts on `t` followed by the data `encIn n` exactly when `g n` is defined, and
then register `a` holds `outVal (g n)`. -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
theorem U_turing_universal (g : ℕ →. ℕ) (hg : Partrec g) :
    ∃ t : Text, ∀ n : ℕ,
      (Halts (t.toBits ++ encIn n) ↔ (g n).Dom) ∧
      ∀ m ∈ g n, HaltsWith (t.toBits ++ encIn n) (outVal m) := by
  obtain ⟨σ, hσ⟩ := U_ait_universal _ (onEncIn_partrec hg) (onEncIn_prefixFree g)
  exact ⟨σ, fun n => by simpa [onEncIn_encIn] using hσ (encIn n)⟩

/-- Milestone 1 as an equation of partial functions. -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
theorem U_computes (g : ℕ →. ℕ) (hg : Partrec g) :
    ∃ t : Text, ∀ n : ℕ, Uf (t.toBits ++ encIn n) = g n := by
  obtain ⟨σ, hσ⟩ := U_ait_computes _ (onEncIn_partrec hg) (onEncIn_prefixFree g)
  exact ⟨σ, fun n => by rw [hσ, onEncIn_encIn]⟩

end Chaitin.U.Universal
