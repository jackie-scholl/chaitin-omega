import Mathlib.Computability.PartrecCode

/-!
# Running a partial computable function for a bounded time

`boundedEval hf s a` runs a fixed code for the partial computable `f` on `a` for `s` steps
(`Nat.Partrec.Code.evaln`). It is sound, complete and monotone in `s`, and primitive recursive
in `(s, a)`, so it enumerates the graph of `f`.
-/

namespace Chaitin

open Encodable (encode decode)

variable {α σ : Type*} [Primcodable α] [Primcodable σ] {f : α →. σ}

/-- `f a`, if a code for `f` computes it within `s` steps. -/
noncomputable def boundedEval (hf : Partrec f) (s : ℕ) (a : α) : Option σ :=
  (Nat.Partrec.Code.evaln s (Classical.choose (Nat.Partrec.Code.exists_code.1 hf)) (encode a)).bind
    decode

variable (hf : Partrec f)
include hf

private theorem eval_code (a : α) :
    (Classical.choose (Nat.Partrec.Code.exists_code.1 hf)).eval (encode a) = (f a).map encode := by
  rw [Classical.choose_spec (Nat.Partrec.Code.exists_code.1 hf)]
  simp [Encodable.encodek]

theorem boundedEval_sound {s : ℕ} {a : α} {y : σ} (h : boundedEval hf s a = some y) : y ∈ f a := by
  obtain ⟨n, hn, hy⟩ := Option.bind_eq_some_iff.1 h
  have := Nat.Partrec.Code.evaln_sound hn
  rw [eval_code hf] at this
  obtain ⟨y', hy', rfl⟩ := (Part.mem_map_iff _).1 this
  rw [Encodable.encodek] at hy
  exact Option.some.inj hy ▸ hy'

theorem boundedEval_complete {a : α} {y : σ} (h : y ∈ f a) : ∃ s, boundedEval hf s a = some y := by
  have : encode y ∈ (Classical.choose (Nat.Partrec.Code.exists_code.1 hf)).eval (encode a) := by
    rw [eval_code hf]
    exact Part.mem_map _ h
  obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.1 this
  exact ⟨s, by rw [boundedEval, Option.mem_def.1 hs, Option.bind_some, Encodable.encodek]⟩

theorem boundedEval_mono {s s' : ℕ} {a : α} {y : σ} (hs : s ≤ s')
    (h : boundedEval hf s a = some y) : boundedEval hf s' a = some y := by
  obtain ⟨n, hn, hy⟩ := Option.bind_eq_some_iff.1 h
  exact Option.bind_eq_some_iff.2 ⟨n, Nat.Partrec.Code.evaln_mono hs hn, hy⟩

theorem boundedEval_primrec : Primrec₂ (boundedEval hf) :=
  Primrec.option_bind (Nat.Partrec.Code.primrec_evaln.comp (Primrec.pair
    (Primrec.pair Primrec.fst (Primrec.const _)) (Primrec.encode.comp Primrec.snd)))
    (Primrec.decode.comp Primrec.snd).to₂

theorem dom_iff_boundedEval {a : α} : (f a).Dom ↔ ∃ s, (boundedEval hf s a).isSome := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := boundedEval_complete hf (Part.get_mem h)
    exact ⟨s, by simp [hs]⟩
  · rintro ⟨s, hs⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
    exact Part.dom_iff_mem.2 ⟨y, boundedEval_sound hf hy⟩

end Chaitin
