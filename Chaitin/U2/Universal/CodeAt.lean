module

public import Chaitin.U2.RunFacts
public import Chaitin.U2.Render

/-!
# Code at a label

`CodeAt P p is`: the instructions `is` sit at label `p` of `P`, and a step at one of them runs
it (`step_at`, `Reach.at`), and straight-line code runs to `execStraight` (`straight_run`).
`Agree c c' W` says that `c'` keeps the input and the registers of `c` outside `W`. The macros
and the TM2 compiler are proved correct with these and the run facts of `Chaitin.U2.RunFacts`.
-/

@[expose] public section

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

/-- The instructions `js`, found at position `j` of `is`. -/
theorem CodeAt.slice {P : Program} {p : Nat} {is : List Instr} (h : CodeAt P p is) (j : Nat)
    {js : List Instr} (hj : (is.drop j).take js.length = js) : CodeAt P (p + j) js := by
  intro i hi
  have hlt : i < ((is.drop j).take js.length).length := by rw [hj]; exact hi
  have hji : j + i < is.length := by simp at hlt; omega
  have e : js[i]? = is[j + i]? :=
    calc js[i]? = ((is.drop j).take js.length)[i]? := by rw [hj]
      _ = is[j + i]? := by simp [hi]
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hji, Option.some.injEq] at e
  rw [e, Nat.add_assoc]
  exact h (j + i) hji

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
  Relation.ReflTransGen.head (by rw [Next, step_at h hj hc]; exact he) hd

theorem Reach1.at {P : Program} {p : Nat} {is : List Instr} (h : CodeAt P p is) {j : Nat}
    {i : Instr} (hj : is[j]? = some i) {c c' d : Config} (hc : c.pc = p + j)
    (he : exec P i c = .next c') (hd : Reach P c' d) : Reach1 P c d :=
  Relation.TransGen.head' (by rw [Next, step_at h hj hc]; exact he) hd


/-! ## Agreement -/

/-- `c'` has the input and the registers of `c`, except perhaps the registers `r` with `W r`. -/
structure Agree (c c' : Config) (W : Nat → Prop) : Prop where
  input : c'.input = c.input
  size : c'.regs.size = c.regs.size
  get : ∀ r, ¬ W r → c'.get r = c.get r

theorem Agree.refl (c : Config) (W : Nat → Prop) : Agree c c W := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem Agree.trans {a b c : Config} {W : Nat → Prop} (h1 : Agree a b W) (h2 : Agree b c W) :
    Agree a c W :=
  ⟨h2.input.trans h1.input, h2.size.trans h1.size, fun r hr => (h2.get r hr).trans (h1.get r hr)⟩

/-- Writing a register in `W` and moving to any label. -/
theorem agree_put {W : Nat → Prop} (c : Config) {r : Nat} (v : Nat) (hr : W r) (p : Nat) :
    Agree c { c.put r v with pc := p } W :=
  ⟨rfl, by simp, fun r' hr' => by
    simp only [Config.get_mk]; exact Config.get_put_ne fun e => hr' (e ▸ hr)⟩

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
  | nil => exact .refl
  | cons i is ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hs
    exact Reach.at h (j := 0) rfl (by simp [hc]) (exec_straight P hs.1 c)
      (ih (codeAt_right (is := [i]) h rfl) hs.2 (by simp [hc]))

end Straight

end Chaitin.U2.Universal
