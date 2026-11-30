module

public import Chaitin.U2.Omega
public import Chaitin.U2.Random.Computable
public import Chaitin.U2.Universal.Turing

/-!
# Universality as characterizations

The texts of U2 compute exactly the partial computable functions (`turing_universal_iff`),
and the machines `x ↦ Uf (σ.toBits ++ x)` are exactly the partial computable functions with a
prefix-free domain (`ait_universal_iff`), in the style of Mathlib's
`Nat.Partrec.Code.exists_code`. One direction is universality (`Chaitin.U2.Universal.AIT`,
`Chaitin.U2.Universal.Turing`), the other that U2 is effective (`Uf_partrec`) and has a
prefix-free domain (`halts_prefixFree`).
-/

@[expose] public section

namespace Chaitin.U2.Universal

open InformationTheory (IsPrefixFree)

open Chaitin.U2

theorem partrec_run (σ : Text) : Partrec fun x : Word => Uf (σ.toBits ++ x) :=
  Uf_partrec.comp (Primrec.list_append.to_comp.comp (Computable.const σ.toBits) Computable.id)

/-- **U2 is universal for prefix-free machines**, as a characterization: `C` is partial
computable with a prefix-free domain exactly when some U2 text `σ` runs it. -/
theorem ait_universal_iff (C : Word →. ℕ) :
    (Partrec C ∧ IsPrefixFree {x | (C x).Dom}) ↔ ∃ σ : Text, ∀ x, Uf (σ.toBits ++ x) = C x := by
  refine ⟨fun ⟨hC, hpf⟩ => ait_universal C hC hpf, fun ⟨σ, hσ⟩ => ?_⟩
  have hC : C = fun x => Uf (σ.toBits ++ x) := funext fun x => (hσ x).symm
  subst hC
  refine ⟨partrec_run σ, isPrefixFree_iff.2 fun u v hu huv => ?_⟩
  simp only [dom_Uf] at hu huv
  exact isPrefixFree_iff.1 halts_prefixFree _ v hu (by rwa [List.append_assoc])

/-- **U2 is Turing universal**, as a characterization: the functions computed by U2 texts are
exactly the partial computable ones. -/
theorem turing_universal_iff (g : ℕ →. ℕ) : Partrec g ↔ ∃ t : Text, evalNat t = g := by
  refine ⟨turing_universal g, fun ⟨t, ht⟩ => ?_⟩
  subst ht
  exact (partrec_run t).comp encIn_primrec.to_comp

end Chaitin.U2.Universal
