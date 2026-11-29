import Mathlib.Computability.RE
import Chaitin.Computability.PartrecTM2

/-!
# A machine as a partial function

A machine halts on some words, and at the halt its output register holds a number `y`
(`HaltSpec`). Read with `outDec`, it is the partial function `HaltSpec.fn`, defined exactly
where the machine halts, so a word that halts with `outVal m` computes `m`
(`HaltSpec.fn_eq_of`). When the output register at step `s` is primitive recursive in
`(s, w)`, the function is partial computable (`HaltSpec.fn_partrec`) and the halting words are
c.e. (`HaltSpec.halts_re`).
-/

namespace Chaitin

open Chaitin.Universal (outDec outVal outDec_outVal outDec_primrec)

/-- The halting behaviour of a machine: `HaltsWith w y` says that `w` halts with `y` in the
output register. -/
structure HaltSpec where
  Halts : List Bool → Prop
  HaltsWith : List Bool → ℕ → Prop
  halts_iff : ∀ w, Halts w ↔ ∃ y, HaltsWith w y
  unique : ∀ {w y y'}, HaltsWith w y → HaltsWith w y' → y = y'

namespace HaltSpec

variable (H : HaltSpec)

/-- The machine as a partial function: defined exactly when `w` halts, with value `outDec` of
the output register at the halt. -/
noncomputable def fn (w : List Bool) : Part ℕ :=
  ⟨H.Halts w, fun h => outDec (Classical.choose ((H.halts_iff w).1 h))⟩

variable {H}

theorem mem_fn {w : List Bool} {m : ℕ} : m ∈ H.fn w ↔ ∃ y, H.HaltsWith w y ∧ outDec y = m := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨_, Classical.choose_spec ((H.halts_iff w).1 h), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hh := (H.halts_iff w).2 ⟨y, hy⟩
    exact ⟨hh, congrArg outDec (H.unique (Classical.choose_spec ((H.halts_iff w).1 hh)) hy)⟩

theorem mem_fn_of {w : List Bool} {m : ℕ} (h : H.HaltsWith w (outVal m)) : m ∈ H.fn w :=
  mem_fn.2 ⟨_, h, outDec_outVal m⟩

/-- A word that halts exactly when `f` is defined, with `outVal` of its value, computes `f`. -/
theorem fn_eq_of {w : List Bool} {f : Part ℕ} (h1 : H.Halts w ↔ f.Dom)
    (h2 : ∀ m ∈ f, H.HaltsWith w (outVal m)) : H.fn w = f := by
  refine Part.ext fun m => ⟨fun h => ?_, fun h => mem_fn_of (h2 m h)⟩
  obtain ⟨y, hy, rfl⟩ := mem_fn.1 h
  obtain ⟨m', hm'⟩ := Part.dom_iff_mem.1 (h1.1 ((H.halts_iff w).2 ⟨y, hy⟩))
  rwa [H.unique hy (h2 m' hm'), outDec_outVal]

variable {r : ℕ → List Bool → Option ℕ} (hr : ∀ w y, H.HaltsWith w y ↔ ∃ s, r s w = some y)
include hr

/-- With `r s w` the output register when `w` halts at step `s`, the machine searches for the
halting step. -/
theorem fn_eq_rfindOpt (w : List Bool) : H.fn w = (Nat.rfindOpt fun s => r s w).map outDec := by
  refine Part.ext fun m => ?_
  rw [mem_fn, Part.mem_map_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs⟩ := (hr w y).1 hy
    obtain ⟨y', hy'⟩ := Part.dom_iff_mem.1 ((Nat.rfindOpt_dom (f := fun s => r s w)).2 ⟨s, y, hs⟩)
    obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec hy'
    obtain rfl := H.unique hy ((hr w y').2 ⟨s', hs'⟩)
    exact ⟨_, hy', rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hy
    exact ⟨y, (hr w y).2 ⟨s, hs⟩, rfl⟩

theorem fn_partrec (hp : Primrec₂ r) : Partrec H.fn := by
  rw [funext (fn_eq_rfindOpt hr)]
  exact (Partrec.rfindOpt (hp.to_comp.comp Computable.snd Computable.fst).to₂).map
    (outDec_primrec.to_comp.comp Computable.snd).to₂

theorem halts_re (hp : Primrec₂ r) : REPred H.Halts :=
  (fn_partrec hr hp).dom_re.of_eq fun _ => Iff.rfl

end HaltSpec

end Chaitin
