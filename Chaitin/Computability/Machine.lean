import Mathlib.Computability.RE

/-!
# A machine as a partial function

A machine halts on some words, and at the halt its output register holds a number `y`
(`HaltSpec`). Read with a decoder `dec`, it is the partial function `HaltSpec.fn dec`, defined
exactly where the machine halts, so a word that halts with `enc m` computes `m` when `dec`
inverts `enc` (`HaltSpec.fn_eq_of`). When the output register at step `s` is computable in
`(s, w)`, the function is partial computable (`HaltSpec.fn_partrec`) and the halting words are
c.e. (`HaltSpec.halts_re`).
-/

namespace Chaitin

/-- The halting behaviour of a machine: `HaltsWith w y` says that `w` halts with `y` in the
output register. -/
structure HaltSpec where
  /-- The machine halts on input `w`. -/
  Halts : List Bool → Prop
  /-- The machine halts on input `w` with `y` in its output register. -/
  HaltsWith : List Bool → ℕ → Prop
  /-- The machine halts exactly when it halts with some output. -/
  halts_iff : ∀ w, Halts w ↔ ∃ y, HaltsWith w y
  /-- The output at the halt is unique. -/
  unique : ∀ {w y y'}, HaltsWith w y → HaltsWith w y' → y = y'

namespace HaltSpec

variable (H : HaltSpec) (dec : ℕ → ℕ)

/-- The machine as a partial function: defined exactly when `w` halts, with value `dec` of
the output register at the halt. -/
noncomputable def fn (w : List Bool) : Part ℕ :=
  ⟨H.Halts w, fun h => dec (Classical.choose ((H.halts_iff w).1 h))⟩

variable {H dec}

theorem mem_fn {w : List Bool} {m : ℕ} : m ∈ H.fn dec w ↔ ∃ y, H.HaltsWith w y ∧ dec y = m := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨_, Classical.choose_spec ((H.halts_iff w).1 h), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hh := (H.halts_iff w).2 ⟨y, hy⟩
    exact ⟨hh, congrArg dec (H.unique (Classical.choose_spec ((H.halts_iff w).1 hh)) hy)⟩

/-- With `dec` a left inverse of `enc`, a word that halts exactly when `f` is defined, with
`enc` of its value, computes `f`. -/
theorem fn_eq_of {enc : ℕ → ℕ} (henc : ∀ m, dec (enc m) = m) {w : List Bool} {f : Part ℕ}
    (h1 : H.Halts w ↔ f.Dom) (h2 : ∀ m ∈ f, H.HaltsWith w (enc m)) : H.fn dec w = f := by
  refine Part.ext fun m => ⟨fun h => ?_, fun h => mem_fn.2 ⟨_, h2 m h, henc m⟩⟩
  obtain ⟨y, hy, rfl⟩ := mem_fn.1 h
  obtain ⟨m', hm'⟩ := Part.dom_iff_mem.1 (h1.1 ((H.halts_iff w).2 ⟨y, hy⟩))
  rwa [H.unique hy (h2 m' hm'), henc]

variable {r : ℕ → List Bool → Option ℕ} (hr : ∀ w y, H.HaltsWith w y ↔ ∃ s, r s w = some y)
include hr

/-- With `r s w` the output register when `w` halts at step `s`, the machine searches for the
halting step. -/
theorem fn_eq_rfindOpt (w : List Bool) : H.fn dec w = (Nat.rfindOpt fun s => r s w).map dec := by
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

theorem fn_partrec (hdec : Computable dec) (hp : Computable₂ r) : Partrec (H.fn dec) := by
  rw [funext (fn_eq_rfindOpt hr)]
  exact (Partrec.rfindOpt (hp.comp Computable.snd Computable.fst).to₂).map
    (hdec.comp Computable.snd).to₂

theorem halts_re (hp : Computable₂ r) : REPred H.Halts :=
  (fn_partrec (dec := id) hr Computable.id hp).dom_re.of_eq fun _ => Iff.rfl

end HaltSpec

end Chaitin
