import Chaitin.Random.Chaitin
import Chaitin.Random.ParserPrimrec

/-!
# `U` is effective, and Chaitin's theorem

`haltReg` is primitive recursive (from `decode_primrec` and `run_primrec`), so `U` is a
partial computable function (`Uf_partrec`), its domain is c.e. (`halts_re`), and Chaitin's
lower bound `K(Ω↾n) ≥ n − c` holds without hypotheses (`chaitin`).
-/

namespace Chaitin.Random

open Chaitin Chaitin.Universal

theorem haltReg_primrec : Primrec₂ haltReg := by
  refine Primrec₂.of_eq (f := fun (s : ℕ) (w : Word) => Option.casesOn (motive := fun _ => Option ℕ)
    (decode w) none fun x => (run x.1 s (x.1.start x.2)).elim
      (fun c => if Chaitin.step x.1 c = .halt then some (c.get 0) else none) none none none) ?_
    fun s w => ?_
  · refine Primrec.option_casesOn (decode_primrec.comp Primrec.snd) (Primrec.const none) ?_
    have hP : Primrec fun q : (ℕ × Word) × (Program × List Bool) => q.2.1 :=
      Primrec.fst.comp Primrec.snd
    refine Primrec.result_elim (run_primrec.comp (Primrec.pair hP (Primrec.pair
      (Primrec.fst.comp Primrec.fst) (start_primrec.comp hP (Primrec.snd.comp Primrec.snd)))))
      ?_ (Primrec.const none) (Primrec.const none) (Primrec.const none)
    exact Primrec.ite (Primrec.eq.comp (step_primrec.comp (hP.comp Primrec.fst) Primrec.snd)
        (Primrec.const Result.halt))
      (Primrec.option_some.comp ((Primrec.array_getD 0).comp
        (Primrec.config_regs.comp Primrec.snd) (Primrec.const 0)))
      (Primrec.const none)
  · unfold haltReg
    rcases decode w with _ | ⟨P, d⟩
    · rfl
    · simp only
      cases run P s (P.start d) <;> rfl

/-- `U` is a partial computable function. -/
theorem Uf_partrec' : Partrec Uf := Uf_partrec haltReg_primrec.to_comp

/-- The domain of `U` is computably enumerable. -/
theorem halts_re : REPred Halts := by
  have h : Partrec fun w => (Nat.rfindOpt fun s => haltReg s w).map fun _ => () :=
    (Partrec.rfindOpt (haltReg_primrec.to_comp.comp Computable.snd Computable.fst).to₂).map
      (Computable.const ()).to₂
  refine h.of_eq fun w => ?_
  refine Part.ext fun u => ?_
  simp only [Part.mem_map_iff, Part.mem_assert_iff, Part.mem_some_iff]
  constructor
  · rintro ⟨r, hr, -⟩
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hr
    exact ⟨halts_iff.2 ⟨s, r, hs⟩, trivial⟩
  · rintro ⟨hw, -⟩
    obtain ⟨s, y, hs⟩ := halts_iff.1 hw
    obtain ⟨r, hr⟩ := Part.dom_iff_mem.1
      ((Nat.rfindOpt_dom (f := fun s => haltReg s w)).2 ⟨s, y, hs⟩)
    exact ⟨r, hr, trivial⟩

/-- **Chaitin's theorem.** The first `n` bits of `Ω` have prefix complexity at least `n − c`:
`Ω` is incompressible. -/
theorem chaitin : ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K Uf (Encodable.encode (Ωpre n)) + c :=
  chaitin_of haltReg_primrec

end Chaitin.Random
