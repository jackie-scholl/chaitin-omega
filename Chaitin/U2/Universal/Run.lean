import Chaitin.U2.Universal.Render

/-!
# Runs of U2 programs

Register lemmas, `Reach` (some number of steps) and `Reach1` (at least one), runs that never
halt, and `CodeAt P p is`: the instructions `is` sit at label `p` of `P`. The macros and the
TM2 compiler are proved correct with these.
-/

namespace Chaitin.U2.Universal

open Chaitin.U2

/-! ## Registers -/

theorem get_put_self {c : Config} {r v : Nat} (h : r < c.regs.size) : (c.put r v).get r = v := by
  simp [Config.get, Config.put, Array.getElem?_setIfInBounds_self_of_lt h]

theorem get_put_ne {c : Config} {r r' v : Nat} (h : r ≠ r') : (c.put r v).get r' = c.get r' := by
  simp [Config.get, Config.put, Array.getElem?_setIfInBounds_ne h]

@[simp] theorem size_put (c : Config) (r v : Nat) : (c.put r v).regs.size = c.regs.size := by
  simp [Config.put]

@[simp] theorem input_put (c : Config) (r v : Nat) : (c.put r v).input = c.input := rfl
@[simp] theorem pc_put (c : Config) (r v : Nat) : (c.put r v).pc = c.pc := rfl
@[simp] theorem get_adv (c : Config) (r : Nat) : c.adv.get r = c.get r := rfl
@[simp] theorem regs_adv (c : Config) : c.adv.regs = c.regs := rfl
@[simp] theorem input_adv (c : Config) : c.adv.input = c.input := rfl
@[simp] theorem pc_adv (c : Config) : c.adv.pc = c.pc + 1 := rfl
@[simp] theorem get_mk (c : Config) (q : Nat) (i : List Bool) (r : Nat) :
    (⟨q, c.regs, i⟩ : Config).get r = c.get r := rfl
@[simp] theorem val_reg (c : Config) (r : Nat) : c.val (.reg r) = c.get r := rfl
@[simp] theorem val_const (c : Config) (k : Nat) : c.val (.const k) = k := rfl

/-! ## Runs -/

theorem run_stopped {P : Program} {c : Config} {n m : Nat} {r : Result}
    (hr : ∀ c', r ≠ .next c') (h : run P n c = r) (hnm : n ≤ m) : run P m c = r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [run_add, h]
  cases r <;> simp_all

/-- `c` reaches `c'` in some number of steps. -/
def Reach (P : Program) (c c' : Config) : Prop := ∃ n, run P n c = .next c'

/-- `c` reaches `c'` in at least one step. -/
def Reach1 (P : Program) (c c' : Config) : Prop := ∃ n, run P (n + 1) c = .next c'

theorem Reach.refl (P : Program) (c : Config) : Reach P c c := ⟨0, rfl⟩

theorem Reach.trans {P : Program} {a b c : Config} (h1 : Reach P a b) (h2 : Reach P b c) :
    Reach P a c := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, by rw [run_add, hn]; exact hm⟩

theorem Reach.step {P : Program} {a b c : Config} (h1 : U2.step P a = .next b)
    (h2 : Reach P b c) : Reach P a c := by
  obtain ⟨m, hm⟩ := h2
  exact ⟨m + 1, by simp [run, h1, hm]⟩

theorem Reach1.step {P : Program} {a b c : Config} (h1 : U2.step P a = .next b)
    (h2 : Reach P b c) : Reach1 P a c := by
  obtain ⟨m, hm⟩ := h2
  exact ⟨m, by simp [run, h1, hm]⟩

theorem Reach.of_reach1 {P : Program} {a b : Config} (h : Reach1 P a b) : Reach P a b := by
  obtain ⟨n, hn⟩ := h; exact ⟨n + 1, hn⟩

theorem Reach1.trans {P : Program} {a b c : Config} (h1 : Reach1 P a b) (h2 : Reach P b c) :
    Reach1 P a c := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, by rw [Nat.add_right_comm, run_add, hn]; exact hm⟩

theorem Reach.trans1 {P : Program} {a b c : Config} (h1 : Reach P a b) (h2 : Reach1 P b c) :
    Reach1 P a c := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, by rw [Nat.add_assoc, run_add, hn]; exact hm⟩

/-- If `c` reaches a configuration that never halts, `c` never halts. -/
theorem Reach.not_halts {P : Program} {c d : Config} (h : Reach P c d)
    (hd : ∀ m, run P m d ≠ .halt) : ∀ m, run P m c ≠ .halt := by
  obtain ⟨j, hj⟩ := h
  intro m hm
  by_cases hmj : m ≤ j
  · simpa [hj] using run_stopped (by simp) hm hmj
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hmj)
    rw [run_add, hj] at hm
    exact hd i hm

theorem not_halts_of_step {P : Program} {c : Config} (hr : ∀ c', U2.step P c ≠ .next c')
    (hh : U2.step P c ≠ .halt) : ∀ m, run P m c ≠ .halt := by
  intro m hm
  cases m with
  | zero => simp [run] at hm
  | succ m =>
    simp only [run] at hm
    cases hs : U2.step P c with
    | next c' => exact hr c' hs
    | halt => exact hh hs
    | fatal => rw [hs] at hm; cases hm
    | eof => rw [hs] at hm; cases hm

theorem run_succ_halt {P : Program} {c0 c : Config} {n : Nat} (h : run P n c0 = .next c)
    (hs : U2.step P c = .halt) : run P (n + 1) c0 = .halt := by
  rw [run_add, h]; simp [run, hs]

theorem run_halt_split {P : Program} : ∀ n c, run P n c = .halt →
    ∃ k c', k < n ∧ run P k c = .next c' ∧ U2.step P c' = .halt
  | 0, c, h => by simp [run] at h
  | n + 1, c, h => by
    simp only [run] at h
    cases hs : U2.step P c with
    | next c1 =>
      rw [hs] at h
      obtain ⟨k, c', hk, h1, h2⟩ := run_halt_split n c1 h
      exact ⟨k + 1, c', by omega, by simp [run, hs, h1], h2⟩
    | halt => exact ⟨0, c, by omega, rfl, hs⟩
    | fatal => rw [hs] at h; cases h
    | eof => rw [hs] at h; cases h

/-- A run reaches at most one configuration at which `step` halts. -/
theorem halt_config_unique {P : Program} {c0 c c' : Config} {n n' : Nat}
    (h : run P n c0 = .next c) (hs : U2.step P c = .halt)
    (h' : run P n' c0 = .next c') (hs' : U2.step P c' = .halt) : c = c' := by
  have early : ∀ {a b d e}, run P a c0 = .next d → U2.step P d = .halt →
      run P b c0 = .next e → ¬ a < b := fun ha hd hb hab => by
    simpa [hb] using run_stopped (by simp) (run_succ_halt ha hd) (show _ + 1 ≤ _ from hab)
  rcases Nat.lt_trichotomy n n' with hl | rfl | hl
  · exact absurd hl (early h hs h')
  · rw [h] at h'; cases h'; rfl
  · exact absurd hl (early h' hs' h)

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

end Chaitin.U2.Universal
