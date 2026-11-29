import Chaitin.U2.Universal.AIT
import Chaitin.Computability.EncIn

/-!
# U2 is Turing universal

The data for input `n` is `encIn n` (`Chaitin.Computability.EncIn`). A partial
computable `g : ℕ →. ℕ` read from `encIn n` has a prefix-free domain, so `U2_ait_universal`
gives a U2 text for it (`turing_of_ait`).
-/

namespace Chaitin.U2.Universal

open Chaitin.U2
open Chaitin.Universal (outVal)

/-- Every partial computable `g : ℕ →. ℕ` has a U2 text `t` such that U2 halts on `t` followed
by the data `encIn n` exactly when `g n` is defined, and then register `a` holds
`outVal (g n)`. -/
theorem U2_turing_haltsWith (g : ℕ →. ℕ) (hg : Partrec g) :
    ∃ t : Text, ∀ n : ℕ,
      (Halts (t.toBits ++ encIn n) ↔ (g n).Dom) ∧
      ∀ m ∈ g n, HaltsWith (t.toBits ++ encIn n) (outVal m) :=
  turing_of_ait (Φ := fun (t : Text) x f => (Halts (t.toBits ++ x) ↔ f.Dom) ∧
    ∀ m ∈ f, HaltsWith (t.toBits ++ x) (outVal m)) U2_ait_haltsWith hg

/-- **U2 is Turing universal.** Every partial computable `g : ℕ →. ℕ` has a U2 text `t` with
`Uf (t.toBits ++ encIn n) = g n` for every `n`. -/
theorem U2_turing_universal (g : ℕ →. ℕ) (hg : Partrec g) :
    ∃ t : Text, ∀ n : ℕ, Uf (t.toBits ++ encIn n) = g n :=
  turing_of_ait (Φ := fun (t : Text) x f => Uf (t.toBits ++ x) = f) U2_ait_universal hg

end Chaitin.U2.Universal
