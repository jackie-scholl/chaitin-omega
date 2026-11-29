import Chaitin.U2.RunFacts
import Chaitin.U2.Render

/-!
# Code at a label

`CodeAt P p is`: the instructions `is` sit at label `p` of `P`, and a step at one of them runs
it (`step_at`, `Reach.at`). The macros and the TM2 compiler are proved correct with these and
the run facts of `Chaitin.U2.RunFacts`.
-/

namespace Chaitin.U2.Universal

open Chaitin.U2

/-! ## Code at a label -/

/-- The instructions `is` sit at labels `p, p + 1, …` of `P`. -/
def CodeAt (P : Program) (p : Nat) (is : List Instr) : Prop :=
  ∀ j (h : j < is.length), P.body[p + j]? = some is[j]

theorem CodeAt.left {P : Program} {p : Nat} {is js : List Instr} (h : CodeAt P p (is ++ js)) :
    CodeAt P p is := by
  intro j hj
  have := h j (by simp; omega)
  rwa [List.getElem_append_left hj] at this

theorem CodeAt.right {P : Program} {p : Nat} {is js : List Instr} (h : CodeAt P p (is ++ js)) :
    CodeAt P (p + is.length) js := by
  intro j hj
  have := h (is.length + j) (by simp; omega)
  rw [← Nat.add_assoc] at this
  simpa [List.getElem_append_right] using this

/-- `CodeAt.right`, at a label given by an equation. -/
theorem codeAt_right {P : Program} {p q : Nat} {is js : List Instr} (h : CodeAt P p (is ++ js))
    (hq : q = p + is.length) : CodeAt P q js := hq ▸ h.right

theorem CodeAt.lt_size {P : Program} {p : Nat} {is : List Instr} (h : CodeAt P p is) {j : Nat}
    (hj : j < is.length) : p + j < P.body.size := by
  have := h j hj
  rcases Nat.lt_or_ge (p + j) P.body.size with h' | h'
  · exact h'
  · rw [Array.getElem?_eq_none h'] at this
    cases this

theorem step_at {P : Program} {p : Nat} {is : List Instr} (h : CodeAt P p is) {j : Nat}
    {i : Instr} (hj : is[j]? = some i) {c : Config} (hc : c.pc = p + j) :
    U2.step P c = exec P i c := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  simp [U2.step, hc, h j hlt]

/-- One step at instruction `j` of `is`, then a run. -/
theorem Reach.at {P : Program} {p : Nat} {is : List Instr} (h : CodeAt P p is) {j : Nat}
    {i : Instr} (hj : is[j]? = some i) {c c' d : Config} (hc : c.pc = p + j)
    (he : exec P i c = .next c') (hd : Reach P c' d) : Reach P c d :=
  Reach.step (by rw [step_at h hj hc]; exact he) hd

theorem Reach1.at {P : Program} {p : Nat} {is : List Instr} (h : CodeAt P p is) {j : Nat}
    {i : Instr} (hj : is[j]? = some i) {c c' d : Config} (hc : c.pc = p + j)
    (he : exec P i c = .next c') (hd : Reach P c' d) : Reach1 P c d :=
  Reach1.step (by rw [step_at h hj hc]; exact he) hd


/-! ## Straight-line code -/

section Straight

variable {c : Config} {i : Instr} {is : List Instr}

theorem exec_straight (P : Program) (hi : i.straight = true) (c : Config) :
    exec P i c = .next (stepStraight c i) := by
  cases i <;> simp_all [Instr.straight, exec]

/-- Straight-line code runs to `execStraight`. -/
theorem straight_run {P : Program} {p : Nat} (h : CodeAt P p is)
    (hs : is.all Instr.straight = true) (hc : c.pc = p) : Reach P c (execStraight is c) := by
  induction is generalizing p c with
  | nil => exact Reach.refl _ _
  | cons i is ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hs
    exact Reach.at h (j := 0) rfl (by simp [hc]) (exec_straight P hs.1 c)
      (ih (codeAt_right (is := [i]) h rfl) hs.2 (by simp [hc]))

end Straight

end Chaitin.U2.Universal
