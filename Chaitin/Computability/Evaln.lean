module

public import Mathlib.Computability.RE
public import Chaitin.Computability.Primrec

/-!
# Running a partial computable function for a bounded time

`boundedEval hf s a` runs a fixed code for the partial computable `f` on `a` for `s` steps
(`Nat.Partrec.Code.evaln`). It is sound, complete and monotone in `s`, and primitive recursive
in `(s, a)`, so it enumerates the graph of `f`. For a c.e. predicate `p`, `enumAt hp s a` says
that this enumeration lists `a` within `s` steps.

`rfindB b a` is the first `n` with `b a n = true`, partial computable when `b` is computable
(`rfindB_partrec`), so `∃ x, b a x = true` is c.e. (`REPred.of_exists_computable`).
-/

@[expose] public section

namespace Chaitin

open Encodable (encode decode)

section Bounded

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

@[fun_prop]
theorem boundedEval_primrec' {γ : Type*} [Primcodable γ] {s : γ → ℕ} {a : γ → α} (hs : Primrec s)
    (ha : Primrec a) : Primrec fun c => boundedEval hf (s c) (a c) :=
  (boundedEval_primrec hf).comp hs ha

theorem dom_iff_boundedEval {a : α} : (f a).Dom ↔ ∃ s, (boundedEval hf s a).isSome := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := boundedEval_complete hf (Part.get_mem h)
    exact ⟨s, by simp [hs]⟩
  · rintro ⟨s, hs⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
    exact Part.dom_iff_mem.2 ⟨y, boundedEval_sound hf hy⟩

end Bounded

/-! ## Enumerating a c.e. predicate -/

section Enum

variable {α : Type*} [Primcodable α] {p : α → Prop} (hp : REPred p)

/-- The enumeration of `p` lists `a` within `s` steps. -/
noncomputable def enumAt (s : ℕ) (a : α) : Bool := (boundedEval hp s a).isSome

theorem enumAt_sound {s : ℕ} {a : α} (h : enumAt hp s a = true) : p a := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
  exact (Part.mem_assert_iff.1 (boundedEval_sound hp hu)).1

theorem enumAt_complete {a : α} (h : p a) : ∃ s, enumAt hp s a = true := by
  obtain ⟨s, hs⟩ := boundedEval_complete hp (a := a) (Part.mem_assert_iff.2 ⟨h, Part.mem_some ()⟩)
  exact ⟨s, Option.isSome_iff_exists.2 ⟨_, hs⟩⟩

theorem enumAt_mono {s s' : ℕ} {a : α} (hs : s ≤ s') (h : enumAt hp s a = true) :
    enumAt hp s' a = true := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
  exact Option.isSome_iff_exists.2 ⟨u, boundedEval_mono hp hs hu⟩

theorem enumAt_primrec : Primrec₂ (enumAt hp) := by
  unfold enumAt; primrec

@[fun_prop]
theorem enumAt_primrec' {γ : Type*} [Primcodable γ] {s : γ → ℕ} {a : γ → α} (hs : Primrec s)
    (ha : Primrec a) : Primrec fun c => enumAt hp (s c) (a c) :=
  (enumAt_primrec hp).comp hs ha

end Enum

/-! ## Unbounded search for a total test -/

section Search

/-- The first `n` with `b a n = true`. -/
def rfindB {β : Type*} (b : β → ℕ → Bool) (a : β) : Part ℕ :=
  Nat.rfind fun n => Part.some (b a n)

variable {β : Type*} {b : β → ℕ → Bool} {a : β}

theorem mem_rfindB {k : ℕ} : k ∈ rfindB b a ↔ b a k = true ∧ ∀ m < k, b a m = false := by
  refine (Nat.mem_rfind (p := fun n => Part.some (b a n))).trans ?_
  simp only [Part.mem_some_iff]
  exact ⟨fun h => ⟨h.1.symm, fun _ hm => (h.2 hm).symm⟩,
    fun h => ⟨h.1.symm, fun hm => (h.2 _ hm).symm⟩⟩

theorem rfindB_spec {k : ℕ} (h : k ∈ rfindB b a) : b a k = true := (mem_rfindB.1 h).1

theorem exists_mem_rfindB {i : ℕ} (h : b a i = true) : ∃ k ∈ rfindB b a, b a k = true := by
  obtain ⟨k, hk⟩ := Part.dom_iff_mem.1
    ((Nat.rfind_dom (p := fun n => Part.some (b a n))).2 ⟨i, by simpa using h, fun _ => trivial⟩)
  exact ⟨k, hk, rfindB_spec hk⟩

theorem rfindB_partrec [Primcodable β] (hb : Computable₂ b) : Partrec (rfindB b) :=
  Partrec.rfind hb.partrec₂

/-- A predicate `∃ x, b a x = true` with `b` computable is c.e. -/
theorem _root_.REPred.of_exists_computable {α β : Type*} [Primcodable α] [Primcodable β]
    {b : α → β → Bool} (hb : Computable₂ b) : REPred fun a => ∃ x, b a x = true := by
  let b' : α → ℕ → Bool := fun a n => ((decode (α := β) n).map (b a)).getD false
  have hb' : Computable₂ b' :=
    (Computable.option_getD (Computable.option_map (Computable.decode.comp Computable.snd)
      (hb.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂)
      (Computable.const false)).to₂
  refine (rfindB_partrec hb').dom_re.of_eq fun a => ⟨fun h => ?_, fun ⟨x, hx⟩ => ?_⟩
  · obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 h
    have := rfindB_spec hk
    rcases hd : decode (α := β) k with _ | x
    · simp [b', hd] at this
    · exact ⟨x, by simpa [b', hd] using this⟩
  · obtain ⟨k, hk, -⟩ := exists_mem_rfindB (b := b') (a := a) (i := encode x)
      (by simp [b', Encodable.encodek, hx])
    exact Part.dom_iff_mem.2 ⟨k, hk⟩

end Search

end Chaitin
