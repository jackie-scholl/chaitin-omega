import Mathlib.Algebra.BigOperators.Fin
import Chaitin.Machine

/-!
# Facts about `run`

Appending data to the input (`Config.app`, `step_app`, `run_app_not_halt`), splitting and
stopping runs (`run_add`, `run_stopped`), divergence (`Diverges`, `diverges_of_period`), and
runs that never halt (`never_halts_of_reach`, `never_halts_of_step`, `never_halts_of_inv`), and
simp lemmas for registers (`Config.get_put_self`, `Config.get_put_ne`, …).
-/

namespace Chaitin

/-! ## Appending data to the input -/

def Config.app (c : Config) (v : List Bool) : Config := { c with input := c.input ++ v }

def Result.app (v : List Bool) : Result → Result
  | .next c => .next (c.app v)
  | .halt => if v = [] then .halt else .fatal
  | .fatal => .fatal
  | .eof => .eof

/-- Appending data to the input only changes the result of a step that needed more data. -/
theorem exec_app (P : Program) (i : Instr) (c : Config) (v : List Bool)
    (h : exec P i c ≠ .eof) : exec P i (c.app v) = (exec P i c).app v := by
  cases i with
  | read r =>
    cases hin : c.input with
    | nil => simp [exec, hin] at h
    | cons b bs => simp [exec, hin, Config.app, Result.app, Config.put, Config.adv]
  | halt =>
    by_cases hin : c.input = []
    · simp [exec, hin, Config.app, Result.app]
    · simp [exec, hin, Config.app, Result.app]
  | left r x =>
    cases x <;> simp [exec, Config.app, Result.app, Config.put, Config.adv, Config.get, Config.val]
  | goback r =>
    simp only [exec, Config.app, Config.get]
    by_cases hc : c.regs.getD r 0 < P.body.size <;>
      simp only [hc, ↓reduceIte, Result.app, Config.app]
  | eq r x l =>
    simp only [exec, Config.app, Config.get, Config.val, Config.adv]
    by_cases hc : c.regs.getD r 0 % 128 = Operand.eval c.regs x % 128 <;>
      simp only [hc, ↓reduceIte, Result.app, Config.app]
  | neq r x l =>
    simp only [exec, Config.app, Config.get, Config.val, Config.adv]
    by_cases hc : c.regs.getD r 0 % 128 = Operand.eval c.regs x % 128 <;>
      simp only [hc, ↓reduceIte, Result.app, Config.app]
  | _ => simp [exec, Config.app, Result.app, Config.put, Config.adv, Config.get, Config.val]

theorem step_app (P : Program) (c : Config) (v : List Bool) (h : step P c ≠ .eof) :
    step P (c.app v) = (step P c).app v := by
  unfold step at h ⊢
  rw [show (c.app v).pc = c.pc from rfl]
  cases hi : P.body[c.pc]? with
  | none => simp [Result.app]
  | some i =>
    simp only [hi] at h
    exact exec_app P i c v h

theorem step_app_next {P : Program} {c c' : Config} (v : List Bool)
    (h : step P c = .next c') : step P (c.app v) = .next (c'.app v) := by
  rw [step_app P c v (by simp [h]), h, Result.app]

theorem step_app_fatal {P : Program} {c : Config} (v : List Bool)
    (h : step P c = .fatal) : step P (c.app v) = .fatal := by
  rw [step_app P c v (by simp [h]), h, Result.app]

theorem step_app_halt {P : Program} {c : Config} {v : List Bool} (hv : v ≠ [])
    (h : step P c = .halt) : step P (c.app v) = .fatal := by
  rw [step_app P c v (by simp [h]), h]
  simp [Result.app, hv]

/-- Appending data never turns a halting run into another halting run. -/
theorem run_app_not_halt {P : Program} {v : List Bool} (hv : v ≠ []) :
    ∀ n c, run P n c = .halt → ∀ m, run P m (c.app v) ≠ .halt := by
  intro n
  induction n with
  | zero => intro c h; simp [run] at h
  | succ n ih =>
    intro c h m
    cases m with
    | zero => simp [run]
    | succ m =>
      simp only [run] at h ⊢
      cases hs : step P c with
      | next c' =>
        rw [hs] at h
        rw [step_app_next v hs]
        exact ih c' h m
      | halt => rw [step_app_halt hv hs]; simp
      | fatal => rw [hs] at h; simp at h
      | eof => rw [hs] at h; simp at h

/-! ## Facts about `run` -/

theorem run_add (P : Program) (n m : Nat) (c : Config) :
    run P (n + m) c = match run P n c with
      | .next c' => run P m c'
      | r => r := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.add_right_comm]
    simp only [run]
    cases step P c with
    | next c' => exact ih c'
    | _ => rfl

theorem run_stopped {P : Program} {c : Config} {n m : Nat} {r : Result}
    (hr : ∀ c', r ≠ .next c') (h : run P n c = r) (hnm : n ≤ m) : run P m c = r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [run_add, h]
  cases r <;> simp_all

/-- Two stopped results of the same run agree. -/
theorem run_stop_unique {P : Program} {c : Config} {n m : Nat} {r s : Result}
    (hr : ∀ c', r ≠ .next c') (hs : ∀ c', s ≠ .next c')
    (h1 : run P n c = r) (h2 : run P m c = s) : r = s := by
  rcases Nat.le_total n m with h | h
  · rw [← h2, run_stopped hr h1 h]
  · rw [← h1, run_stopped hs h2 h]

theorem never_halts_of_stop {P : Program} {c : Config} {n : Nat} {r : Result}
    (hr : ∀ c', r ≠ .next c') (hrh : r ≠ .halt) (h : run P n c = r) : ∀ m, run P m c ≠ .halt :=
  fun m hm => hrh (run_stop_unique hr (by simp) h hm)

/-- The run never stops. -/
def Diverges (P : Program) (c : Config) : Prop := ∀ m, ∃ c', run P m c = .next c'

theorem Diverges.not_halt {P : Program} {c : Config} (h : Diverges P c) (m : Nat) :
    run P m c ≠ .halt := by
  obtain ⟨c', hc'⟩ := h m; simp [hc']

theorem diverges_of_period {P : Program} {c : Config} {k : Nat} (hk : 0 < k)
    (h : run P k c = .next c) : Diverges P c := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hmk : m < k
    · cases hm : run P m c with
      | next c' => exact ⟨c', rfl⟩
      | _ => have := run_stopped (by simp) hm hmk.le; simp_all
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hmk)
      rw [run_add, h]
      exact ih j (by omega)

/-- If some input `c` reaches a configuration that diverges, `c` diverges. -/
theorem diverges_of_reach {P : Program} {c d : Config} {j : Nat} (hj : run P j c = .next d)
    (hd : Diverges P d) : Diverges P c := by
  intro m
  by_cases hmj : m ≤ j
  · cases hm : run P m c with
    | next c' => exact ⟨c', rfl⟩
    | _ => have := run_stopped (by simp) hm hmj; simp_all
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hmj)
    rw [run_add, hj]
    exact hd i

/-! ## Halting configurations and runs that never halt -/

theorem run_succ_halt {P : Program} {c0 c : Config} {n : Nat} (h : run P n c0 = .next c)
    (hs : step P c = .halt) : run P (n + 1) c0 = .halt := by
  rw [run_add, h]; simp [run, hs]

theorem run_halt_split {P : Program} : ∀ n c, run P n c = .halt →
    ∃ k c', k < n ∧ run P k c = .next c' ∧ step P c' = .halt
  | 0, c, h => by simp [run] at h
  | n + 1, c, h => by
    simp only [run] at h
    cases hs : step P c with
    | next c1 =>
      rw [hs] at h
      obtain ⟨k, c', hk, h1, h2⟩ := run_halt_split n c1 h
      exact ⟨k + 1, c', by omega, by simp [run, hs, h1], h2⟩
    | halt => exact ⟨0, c, by omega, rfl, hs⟩
    | fatal => rw [hs] at h; cases h
    | eof => rw [hs] at h; cases h

/-- A run reaches at most one configuration at which `step` halts, at one step count. -/
theorem halt_config_unique {P : Program} {c0 c c' : Config} {n n' : Nat}
    (h : run P n c0 = .next c) (hs : step P c = .halt)
    (h' : run P n' c0 = .next c') (hs' : step P c' = .halt) : n = n' ∧ c = c' := by
  have early : ∀ {a b d e}, run P a c0 = .next d → step P d = .halt →
      run P b c0 = .next e → ¬ a < b := fun ha hd hb hab => by
    simpa [hb] using run_stopped (by simp) (run_succ_halt ha hd) (show _ + 1 ≤ _ from hab)
  rcases Nat.lt_trichotomy n n' with hl | rfl | hl
  · exact absurd hl (early h hs h')
  · rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩
  · exact absurd hl (early h' hs' h)

/-- If `c` reaches a configuration that never halts, `c` never halts. -/
theorem never_halts_of_reach {P : Program} {c d : Config} {j : Nat} (hj : run P j c = .next d)
    (hd : ∀ m, run P m d ≠ .halt) : ∀ m, run P m c ≠ .halt := by
  intro m hm
  by_cases hmj : m ≤ j
  · simpa [hj] using run_stopped (by simp) hm hmj
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hmj)
    rw [run_add, hj] at hm
    exact hd i hm

theorem never_halts_of_step {P : Program} {c : Config} (hr : ∀ c', step P c ≠ .next c')
    (hh : step P c ≠ .halt) : ∀ m, run P m c ≠ .halt :=
  never_halts_of_stop hr hh (show run P 1 c = step P c by simp only [run])

/-- A run that is still going at arbitrarily late steps diverges. -/
theorem diverges_of_frequently {P : Program} {c : Config}
    (h : ∀ n, ∃ m c', n ≤ m ∧ run P m c = .next c') : Diverges P c := by
  intro n
  obtain ⟨m, c', hm, hc'⟩ := h n
  cases hn : run P n c with
  | next d => exact ⟨d, rfl⟩
  | _ => simpa [hc'] using run_stopped (by simp) hn hm

theorem run_app_next {P : Program} (v : List Bool) :
    ∀ n c c', run P n c = .next c' → run P n (c.app v) = .next (c'.app v) := by
  intro n
  induction n with
  | zero => intro c c' h; simp [run] at h ⊢; exact congrArg (·.app v) h
  | succ n ih =>
    intro c c' h
    simp only [run] at h ⊢
    cases hs : step P c with
    | next c1 => rw [hs] at h; rw [step_app_next v hs]; exact ih c1 c' h
    | _ => rw [hs] at h; simp at h

theorem run_app_fatal {P : Program} (v : List Bool) :
    ∀ n c, run P n c = .fatal → run P n (c.app v) = .fatal := by
  intro n
  induction n with
  | zero => intro c h; simp [run] at h
  | succ n ih =>
    intro c h
    simp only [run] at h ⊢
    cases hs : step P c with
    | next c1 => rw [hs] at h; rw [step_app_next v hs]; exact ih c1 h
    | fatal => rw [step_app_fatal v hs]
    | _ => rw [hs] at h; simp at h

theorem Diverges.app {P : Program} {c : Config} (h : Diverges P c) (v : List Bool) :
    Diverges P (c.app v) := by
  intro m
  obtain ⟨c', hc'⟩ := h m
  exact ⟨c'.app v, run_app_next v m c c' hc'⟩

/-- A run that stays in a set of configurations where `step` never halts never halts. -/
theorem never_halts_of_inv {P : Program} (I : Config → Prop)
    (hI : ∀ c, I c → step P c ≠ .halt ∧ ∀ c', step P c = .next c' → I c') :
    ∀ m c, I c → run P m c ≠ .halt := by
  intro m
  induction m with
  | zero => intro c _; simp [run]
  | succ m ih =>
    intro c hc
    obtain ⟨hh, hn⟩ := hI c hc
    simp only [run]
    cases hs : step P c with
    | next c' => exact ih c' (hn c' hs)
    | halt => exact absurd hs hh
    | fatal => simp
    | eof => simp

/-! ## Registers -/

namespace Config

@[simp] theorem get_put_self {c : Config} {r v : Nat} (h : r < c.regs.size) :
    (c.put r v).get r = v := by
  simp [Config.get, Config.put, Array.getElem?_setIfInBounds_self_of_lt h]

@[simp] theorem get_put_ne {c : Config} {r r' v : Nat} (h : r ≠ r') :
    (c.put r v).get r' = c.get r' := by
  simp [Config.get, Config.put, Array.getElem?_setIfInBounds_ne h]

@[simp] theorem size_put (c : Config) (r v : Nat) : (c.put r v).regs.size = c.regs.size := by
  simp [Config.put]

@[simp] theorem input_put (c : Config) (r v : Nat) : (c.put r v).input = c.input := rfl
@[simp] theorem pc_put (c : Config) (r v : Nat) : (c.put r v).pc = c.pc := rfl
@[simp] theorem get_adv (c : Config) (r : Nat) : c.adv.get r = c.get r := rfl
@[simp] theorem regs_adv (c : Config) : c.adv.regs = c.regs := rfl
@[simp] theorem input_adv (c : Config) : c.adv.input = c.input := rfl
@[simp] theorem pc_adv (c : Config) : c.adv.pc = c.pc + 1 := rfl
/-- Changing the `pc` or the input keeps the registers. -/
@[simp] theorem get_mk (c : Config) (q : Nat) (i : List Bool) (r : Nat) :
    (⟨q, c.regs, i⟩ : Config).get r = c.get r := rfl

end Config

end Chaitin
