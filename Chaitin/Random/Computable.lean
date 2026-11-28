import Chaitin.Random.Defs
import Chaitin.Random.ParserPrimrec

/-!
# `U` is effective

`haltReg s w` is register `a` when `w` halts at step `s + 1`, and `none` otherwise. It is
primitive recursive (from `decode_primrec` and `run_primrec`), so `U` is a partial computable
function (`Uf_partrec`) and its domain is c.e. (`halts_re`).
-/

namespace Chaitin.Random

open Chaitin Chaitin.Universal

/-! ## Halting with a register value -/

/-- Register `a`, if `w` halts at step `s + 1`. -/
def haltReg (s : ℕ) (w : Word) : Option ℕ :=
  match decode w with
  | some (P, d) =>
    match run P s (P.start d) with
    | .next c => if Chaitin.step P c = .halt then some (c.get 0) else none
    | _ => none
  | none => none

theorem haltReg_eq_some {s : ℕ} {w : Word} {y : ℕ} : haltReg s w = some y ↔
    ∃ P d, decode w = some (P, d) ∧ ∃ c, run P s (P.start d) = .next c ∧
      Chaitin.step P c = .halt ∧ c.get 0 = y := by
  unfold haltReg
  constructor
  · intro h
    split at h
    · next P d hd =>
      split at h
      · next c hc =>
        split at h
        · next hs => exact ⟨P, d, hd, c, hc, hs, Option.some.inj h⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨P, d, hd, c, hc, hs, rfl⟩
    simp [hd, hc, hs]

theorem haltsWith_iff {w : Word} {y : ℕ} : HaltsWith w y ↔ ∃ s, haltReg s w = some y := by
  simp only [HaltsWith, haltReg_eq_some]
  constructor
  · rintro ⟨P, d, hd, n, c, h1, h2, h3⟩; exact ⟨n, P, d, hd, c, h1, h2, h3⟩
  · rintro ⟨n, P, d, hd, c, h1, h2, h3⟩; exact ⟨P, d, hd, n, c, h1, h2, h3⟩

theorem haltReg_unique {s s' : ℕ} {w : Word} {y y' : ℕ} (h : haltReg s w = some y)
    (h' : haltReg s' w = some y') : s = s' ∧ y = y' := by
  obtain ⟨P, d, hd, c, hc, hs, rfl⟩ := haltReg_eq_some.1 h
  obtain ⟨P', d', hd', c', hc', hs', rfl⟩ := haltReg_eq_some.1 h'
  rw [hd] at hd'; cases hd'
  obtain ⟨rfl, rfl⟩ := halt_config_unique hc hs hc' hs'
  exact ⟨rfl, rfl⟩

theorem halts_iff {w : Word} : Halts w ↔ ∃ s y, haltReg s w = some y := by
  simp only [halts_iff_haltsWith, haltsWith_iff]
  exact exists_comm

/-! ## `haltReg` is primitive recursive -/

/-- `haltReg` with eliminators. -/
def haltRegS (s : ℕ) (w : Word) : Option ℕ :=
  Option.casesOn (motive := fun _ => Option ℕ) (decode w) none fun x =>
    (run x.1 s (x.1.start x.2)).elim
      (fun c => if Chaitin.step x.1 c = .halt then some (c.get 0) else none) none none none

theorem haltReg_eq (s : ℕ) (w : Word) : haltReg s w = haltRegS s w := by
  unfold haltReg haltRegS
  rcases decode w with _ | ⟨P, d⟩
  · rfl
  · simp only
    cases run P s (P.start d) <;> rfl

theorem haltReg_primrec : Primrec₂ haltReg := by
  refine Primrec₂.of_eq (f := haltRegS) ?_ fun s w => (haltReg_eq s w).symm
  unfold haltRegS
  refine Primrec.option_casesOn (decode_primrec.comp Primrec.snd) (Primrec.const none) ?_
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

/-! ## `U` is partial computable -/

theorem outDec_primrec : Primrec outDec := by
  have hg : Primrec₂ fun (_ : Unit) (L : List ℕ) =>
      if L.length % 128 = 3 ∨ L.length % 128 = 4 then
        (L[L.length / 128]?).map fun v => 2 * v + (L.length % 128 - 3)
      else some 0 := by
    have hmod : Primrec fun p : Unit × List ℕ => p.2.length % 128 :=
      Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 128)
    refine Primrec.ite
      (PrimrecPred.or (Primrec.eq.comp hmod (Primrec.const 3)) (Primrec.eq.comp hmod (Primrec.const 4)))
      (Primrec.option_map
        (Primrec.list_getElem?.comp Primrec.snd
          (Primrec.nat_div.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 128)))
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
          (Primrec.nat_sub.comp (hmod.comp Primrec.fst) (Primrec.const 3))).to₂)
      (Primrec.const _)
  have := Primrec.nat_strong_rec (fun (_ : Unit) n => outDec n) hg fun _ n => by
    simp only [List.length_map, List.length_range]
    rw [outDec_eq n]
    split
    · next h =>
      rw [List.getElem?_map, List.getElem?_range (by omega)]
      simp
    · rfl
  exact this.comp (Primrec.const ()) Primrec.id

theorem Uf_eq (w : Word) : Uf w = (Nat.rfindOpt fun s => haltReg s w).map outDec := by
  refine Part.ext fun m => ?_
  rw [mem_Uf, Part.mem_map_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs⟩ := haltsWith_iff.1 hy
    obtain ⟨r, hr⟩ := Part.dom_iff_mem.1 ((Nat.rfindOpt_dom (f := fun s => haltReg s w)).2 ⟨s, y, hs⟩)
    obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec hr
    obtain ⟨-, rfl⟩ := haltReg_unique hs hs'
    exact ⟨_, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hr
    exact ⟨r, haltsWith_iff.2 ⟨s, hs⟩, rfl⟩

/-- `U` is a partial computable function. -/
theorem Uf_partrec : Partrec Uf := by
  rw [funext Uf_eq]
  exact (Partrec.rfindOpt (haltReg_primrec.to_comp.comp Computable.snd Computable.fst).to₂).map
    (outDec_primrec.to_comp.comp Computable.snd).to₂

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

end Chaitin.Random
