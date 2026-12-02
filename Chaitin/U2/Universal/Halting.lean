module

public import Mathlib.Computability.Halting
public import Chaitin.U2.Universal.Acceptable

/-!
# Halting on U2 is undecidable

The domain of U2 is c.e. (`halts_re`) but not computable (`halting_problem`): the compiler of
`exists_primrec_compiler` reduces Mathlib's halting problem for `Nat.Partrec.Code`
(`ComputablePred.halting_problem`) to it. So no computable `f` bounds the halting times of the
words of each length (`not_computable_halting_time_bound`): halting within `f |w|` steps is
computable.
-/

@[expose] public section

namespace Chaitin.U2

open Universal

/-- **Halting on U2 is undecidable**: the domain of U2 is c.e. (`halts_re`) but not computable. -/
theorem halting_problem : ¬ ComputablePred Halts := by
  rintro ⟨D, hD⟩
  obtain ⟨comp, hcomp, hc⟩ := exists_primrec_compiler
  have hf : Computable fun c : Nat.Partrec.Code => (comp c).toBits ++ encIn 0 :=
    (Primrec.list_append.comp (toBits_primrec.comp hcomp) (Primrec.const _)).to_comp
  refine ComputablePred.halting_problem 0
    (ComputablePred.of_eq ⟨fun _ => D _, hD.comp hf⟩ fun c => ?_)
  rw [← hc c]
  exact dom_Uf.symm

theorem haltsWithin_primrec : Primrec₂ haltsWithin := by
  unfold haltsWithin; primrec

/-- **No computable bound on halting times**: for every computable `f`, some word `w` that halts
on U2 runs more than `f |w|` steps. -/
theorem not_computable_halting_time_bound :
    ¬ ∃ f : ℕ → ℕ, Computable f ∧
      ∀ w, Halts w → ∃ P d, decode w = some (P, d) ∧ run P (f w.length) (P.start d) = .halt := by
  rintro ⟨f, hf, h⟩
  refine halting_problem (ComputablePred.of_eq (q := Halts)
    (p := fun w => haltsWithin (f w.length) w = true) ⟨inferInstance, ?_⟩ fun w =>
      ⟨halts_of_haltsWithin, fun hw => ?_⟩)
  · simpa using haltsWithin_primrec.to_comp.comp (hf.comp Computable.list_length) Computable.id
  · obtain ⟨P, d, hd, hr⟩ := h w hw
    simp [haltsWithin, hd, hr]

end Chaitin.U2
