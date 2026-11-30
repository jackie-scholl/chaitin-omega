module

public import Mathlib.Computability.StateTransition

/-!
# Simulations

A machine with step function `f : α → Option α` is simulated by a system with "reaches" and
"reaches in at least one step" relations when each step of `f` from a related pair gives at
least one step of the system to a related pair. Then runs that stop are simulated
(`reaches_sim`, `eval_sim`), and a run that never stops gives an infinite chain of steps
(`diverges_sim`).
-/

@[expose] public section

namespace Chaitin.Compile

open StateTransition

variable {α β : Type*} {f : α → Option α} {Rel : α → β → Prop} {Reach Reach1 : β → β → Prop}

theorem reaches_sim (hrefl : ∀ c, Reach c c)
    (htrans : ∀ {c c' c''}, Reach c c' → Reach1 c' c'' → Reach c c'')
    (hstep : ∀ {a b c}, Rel a c → f a = some b → ∃ c', Reach1 c c' ∧ Rel b c')
    {a b : α} (hab : Reaches f a b) {c : β} (hr : Rel a c) : ∃ c', Reach c c' ∧ Rel b c' := by
  induction hab with
  | refl => exact ⟨c, hrefl c, hr⟩
  | tail _ hbc ih =>
    obtain ⟨c1, h1, r1⟩ := ih
    obtain ⟨c2, h2, r2⟩ := hstep r1 hbc
    exact ⟨c2, htrans h1 h2, r2⟩

/-- When `f` stops at `b`, the system reaches a configuration related to `b`. -/
theorem eval_sim (hrefl : ∀ c, Reach c c)
    (htrans : ∀ {c c' c''}, Reach c c' → Reach1 c' c'' → Reach c c'')
    (hstep : ∀ {a b c}, Rel a c → f a = some b → ∃ c', Reach1 c c' ∧ Rel b c')
    {a b : α} (hab : b ∈ eval f a) {c : β} (hr : Rel a c) : ∃ c', Reach c c' ∧ Rel b c' :=
  reaches_sim hrefl htrans hstep (mem_eval.1 hab).1 hr

/-- When `f` never stops from `a`, the system makes infinitely many steps from `c`. -/
theorem diverges_sim (hstep : ∀ {a b c}, Rel a c → f a = some b → ∃ c', Reach1 c c' ∧ Rel b c')
    {a : α} (ha : ¬ (eval f a).Dom) {c : β} (hr : Rel a c) :
    ∃ g : ℕ → β, g 0 = c ∧ ∀ n, Reach1 (g n) (g (n + 1)) := by
  have key : ∀ x : {p : α × β // Reaches f a p.1 ∧ Rel p.1 p.2},
      ∃ y : {p : α × β // Reaches f a p.1 ∧ Rel p.1 p.2}, Reach1 x.1.2 y.1.2 := by
    rintro ⟨⟨b, c1⟩, hb, r1⟩
    cases hs : f b with
    | none => exact absurd (Part.dom_iff_mem.2 ⟨b, mem_eval.2 ⟨hb, hs⟩⟩) ha
    | some b' =>
      obtain ⟨c2, h2, r2⟩ := hstep r1 hs
      exact ⟨⟨(b', c2), hb.tail hs, r2⟩, h2⟩
  choose next hnext using key
  exact ⟨fun n => (next^[n] ⟨(a, c), Relation.ReflTransGen.refl, hr⟩).1.2, rfl,
    fun n => by simp only [Function.iterate_succ_apply']; exact hnext _⟩

end Chaitin.Compile
