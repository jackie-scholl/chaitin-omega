module

public import Chaitin.U2.Universal.AIT
public import Chaitin.Computability.EncIn

/-!
# U2 is Turing universal

The data for input `n` is `encIn n` (`Chaitin.Computability.EncIn`). A partial
computable `g : ℕ →. ℕ` read from `encIn n` has a prefix-free domain, so `ait_universal`
gives a U2 text for it (`turing_of_ait`).
-/

@[expose] public section

namespace Chaitin.U2.Universal

open Chaitin.U2

/-- Every partial computable `g : ℕ →. ℕ` has a U2 text `t` such that U2 halts on `t` followed
by the data `encIn n` exactly when `g n` is defined, and then register `a` holds
`g n`. -/
theorem turing_haltsWith (g : ℕ →. ℕ) (hg : Partrec g) :
    ∃ t : Text, ∀ n : ℕ,
      (Halts (t.toBits ++ encIn n) ↔ (g n).Dom) ∧
      ∀ m ∈ g n, HaltsWith (t.toBits ++ encIn n) m :=
  turing_of_ait (Φ := fun (t : Text) x f => (Halts (t.toBits ++ x) ↔ f.Dom) ∧
    ∀ m ∈ f, HaltsWith (t.toBits ++ x) m) ait_haltsWith hg

/-- The function a U2 text `t` computes: U2 on `t` followed by the data `encIn n`. -/
noncomputable def _root_.Chaitin.U2.evalNat (t : Text) : ℕ →. ℕ := fun n => Uf (t.toBits ++ encIn n)

/-- **U2 is Turing universal.** Every partial computable `g : ℕ →. ℕ` is computed by a U2 text:
`Uf (t.toBits ++ encIn n) = g n` for every `n`. -/
theorem turing_universal (g : ℕ →. ℕ) (hg : Partrec g) : ∃ t : Text, evalNat t = g := by
  obtain ⟨t, ht⟩ := turing_of_ait (Φ := fun (t : Text) x f => Uf (t.toBits ++ x) = f)
    ait_universal hg
  exact ⟨t, funext ht⟩

end Chaitin.U2.Universal
