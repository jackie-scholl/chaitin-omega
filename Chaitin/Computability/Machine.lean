module

public import Mathlib.Computability.RE

/-!
# A machine as a partial function

A machine halts on some words, and at the halt its output register holds a number `y`
(`HaltSpec`). It is the partial function `HaltSpec.fn`, defined exactly where the machine halts,
with the output register as its value (`HaltSpec.fn_eq_of`). When the output register at step
`s` is computable in `(s, w)`, the function is partial computable (`HaltSpec.fn_partrec`) and the
halting words are c.e. (`HaltSpec.halts_re`).
-/

@[expose] public section

namespace Chaitin

/-- The halting behaviour of a machine: `HaltsWith w y` says that `w` halts with `y` in the
output register. -/
structure HaltSpec where
  /-- The machine halts on input `w` with `y` in its output register. -/
  HaltsWith : List Bool → ℕ → Prop
  /-- The output at the halt is unique. -/
  unique : ∀ {w y y'}, HaltsWith w y → HaltsWith w y' → y = y'

namespace HaltSpec

variable (H : HaltSpec)

/-- The machine halts on input `w`. -/
def Halts (w : List Bool) : Prop := ∃ y, H.HaltsWith w y

/-- The machine as a partial function: defined exactly when `w` halts, with the output register
at the halt as its value. -/
noncomputable def fn (w : List Bool) : Part ℕ := ⟨H.Halts w, Classical.choose⟩

variable {H}

theorem mem_fn {w : List Bool} {m : ℕ} : m ∈ H.fn w ↔ H.HaltsWith w m := by
  constructor
  · rintro ⟨h, rfl⟩
    exact Classical.choose_spec h
  · intro hm
    exact ⟨⟨m, hm⟩, H.unique (Classical.choose_spec (⟨m, hm⟩ : H.Halts w)) hm⟩

/-- A word that halts exactly when `f` is defined, with its value, computes `f`. -/
theorem fn_eq_of {w : List Bool} {f : Part ℕ} (h1 : H.Halts w ↔ f.Dom)
    (h2 : ∀ m ∈ f, H.HaltsWith w m) : H.fn w = f := by
  refine Part.ext fun m => ⟨fun h => ?_, fun h => mem_fn.2 (h2 m h)⟩
  have hy := mem_fn.1 h
  obtain ⟨m', hm'⟩ := Part.dom_iff_mem.1 (h1.1 ⟨m, hy⟩)
  rwa [H.unique hy (h2 m' hm')]

variable {r : ℕ → List Bool → Option ℕ} (hr : ∀ w y, H.HaltsWith w y ↔ ∃ s, r s w = some y)
include hr

/-- With `r s w` the output register when `w` halts at step `s`, the machine searches for the
halting step. -/
theorem fn_eq_rfindOpt (w : List Bool) : H.fn w = Nat.rfindOpt fun s => r s w := by
  refine Part.ext fun m => ?_
  rw [mem_fn]
  constructor
  · intro hy
    obtain ⟨s, hs⟩ := (hr w m).1 hy
    obtain ⟨y', hy'⟩ := Part.dom_iff_mem.1 ((Nat.rfindOpt_dom (f := fun s => r s w)).2 ⟨s, m, hs⟩)
    obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec hy'
    rwa [H.unique hy ((hr w y').2 ⟨s', hs'⟩)]
  · intro hy
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hy
    exact (hr w m).2 ⟨s, hs⟩

theorem fn_partrec (hp : Computable₂ r) : Partrec H.fn := by
  rw [funext (fn_eq_rfindOpt hr)]
  exact Partrec.rfindOpt (hp.comp Computable.snd Computable.fst).to₂

theorem halts_re (hp : Computable₂ r) : REPred H.Halts :=
  (fn_partrec hr hp).dom_re.of_eq fun _ => Iff.rfl

end HaltSpec

end Chaitin
