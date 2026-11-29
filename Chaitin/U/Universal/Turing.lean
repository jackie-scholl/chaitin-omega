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
      ∀ m ∈ g n, HaltsWith (t.toBits ++ encIn n) (outVal m) :=
  turing_of_ait (Φ := fun (t : Text) x f => (Halts (t.toBits ++ x) ↔ f.Dom) ∧
    ∀ m ∈ f, HaltsWith (t.toBits ++ x) (outVal m)) U_ait_universal hg

/-- Milestone 1 as an equation of partial functions. -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
theorem U_computes (g : ℕ →. ℕ) (hg : Partrec g) :
    ∃ t : Text, ∀ n : ℕ, Uf (t.toBits ++ encIn n) = g n :=
  turing_of_ait (Φ := fun (t : Text) x f => Uf (t.toBits ++ x) = f) U_ait_computes hg

end Chaitin.U.Universal
