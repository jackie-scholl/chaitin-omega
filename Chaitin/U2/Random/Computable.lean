import Chaitin.Computability.Random
import Chaitin.Computability.Primrec
import Chaitin.U2.Random.ParserPrimrec
import Chaitin.U2.Universal.AIT

/-!
# U2 is effective

As for `U` (`Chaitin.Random.Computable`): `haltReg s w` is register `a` when `w` halts at step
`s + 1`, and `none` otherwise. It is primitive recursive (from `decode_primrec` and
`run_primrec`), so U2 is a partial computable function (`Uf_partrec`) and its domain is c.e.
(`halts_re`).
-/

namespace Chaitin.U2

open Chaitin.U2.Universal
open Chaitin.Universal (outDec)

/-- Register `a`, if `w` halts at step `s + 1`. -/
def haltReg (s : ℕ) (w : Word) : Option ℕ :=
  (decode w).bind fun x =>
    (run x.1 s (x.1.start x.2)).elim
      (fun c => if U2.step x.1 c = .halt then some (c.get 0) else none) none none none

theorem haltReg_eq_some {s : ℕ} {w : Word} {y : ℕ} : haltReg s w = some y ↔
    ∃ P d, decode w = some (P, d) ∧ ∃ c, run P s (P.start d) = .next c ∧
      U2.step P c = .halt ∧ c.get 0 = y := by
  unfold haltReg
  constructor
  · intro h
    obtain ⟨⟨P, d⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
    refine ⟨P, d, hd, ?_⟩
    cases hc : run P s (P.start d) with
    | next c =>
      rw [hc] at h
      simp only [Result.elim] at h
      split at h
      · next hs => exact ⟨c, rfl, hs, Option.some.inj h⟩
      · cases h
    | _ => rw [hc] at h; cases h
  · rintro ⟨P, d, hd, c, hc, hs, rfl⟩
    simp [hd, hc, hs, Result.elim]

theorem haltsWith_iff {w : Word} {y : ℕ} : HaltsWith w y ↔ ∃ s, haltReg s w = some y := by
  simp only [HaltsWith, haltReg_eq_some]
  constructor
  · rintro ⟨P, d, hd, n, c, h1, h2, h3⟩; exact ⟨n, P, d, hd, c, h1, h2, h3⟩
  · rintro ⟨n, P, d, hd, c, h1, h2, h3⟩; exact ⟨P, d, hd, n, c, h1, h2, h3⟩

theorem haltReg_unique {s s' : ℕ} {w : Word} {y y' : ℕ} (h : haltReg s w = some y)
    (h' : haltReg s' w = some y') : y = y' :=
  (haltsWith_iff.2 ⟨s, h⟩).unique (haltsWith_iff.2 ⟨s', h'⟩)

theorem haltReg_primrec : Primrec₂ haltReg := by
  refine Primrec.option_bind (decode_primrec.comp Primrec.snd) ?_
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

theorem Uf_eq (w : Word) : Uf w = (Nat.rfindOpt fun s => haltReg s w).map outDec := by
  refine Part.ext fun m => ?_
  rw [mem_Uf, Part.mem_map_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs⟩ := haltsWith_iff.1 hy
    obtain ⟨r, hr⟩ := Part.dom_iff_mem.1 ((Nat.rfindOpt_dom (f := fun s => haltReg s w)).2 ⟨s, y, hs⟩)
    obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec hr
    obtain rfl := haltReg_unique hs hs'
    exact ⟨_, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hr
    exact ⟨r, haltsWith_iff.2 ⟨s, hs⟩, rfl⟩

/-- U2 is a partial computable function. -/
theorem Uf_partrec : Partrec Uf := by
  rw [funext Uf_eq]
  exact (Partrec.rfindOpt (haltReg_primrec.to_comp.comp Computable.snd Computable.fst).to₂).map
    (Chaitin.Random.outDec_primrec.to_comp.comp Computable.snd).to₂

/-- The domain of U2 is computably enumerable. -/
theorem halts_re : REPred Halts := Uf_partrec.dom_re.of_eq fun _ => Iff.rfl

end Chaitin.U2
