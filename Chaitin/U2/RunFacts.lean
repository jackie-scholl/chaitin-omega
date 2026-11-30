module

public import Mathlib.Logic.Relation
public import Chaitin.U2.Machine

/-!
# Facts about runs of U2 programs

Register lemmas, `Reach` (some number of steps) and `Reach1` (at least one), Mathlib's
`Relation.ReflTransGen` and `Relation.TransGen` of one step, with their step counts
(`reach_iff_run`, `reach1_iff_run`), runs that never halt, and the halting configuration of a
run.
-/

@[expose] public section

namespace Chaitin.U2

/-! ## Registers -/

theorem Config.get_put_self {c : Config} {r v : Nat} (h : r < c.regs.size) :
    (c.put r v).get r = v := by
  simp [Config.get, Config.put, Array.getElem?_setIfInBounds_self_of_lt h]

theorem Config.get_put_ne {c : Config} {r r' v : Nat} (h : r ≠ r') :
    (c.put r v).get r' = c.get r' := by
  simp [Config.get, Config.put, Array.getElem?_setIfInBounds_ne h]

theorem Config.put_get_self (c : Config) (r : Nat) : c.put r (c.get r) = c := by
  obtain ⟨pc, regs, input⟩ := c
  simp only [Config.put, Config.get, Config.mk.injEq, and_true, true_and]
  apply Array.ext_getElem?
  intro j
  rw [Array.getElem?_setIfInBounds]
  split
  · next h =>
    subst h
    by_cases hr : r < regs.size
    · simp [hr, Array.getD_eq_getD_getElem?]
    · simp [hr]
  · rfl

@[simp] theorem Config.size_put (c : Config) (r v : Nat) :
    (c.put r v).regs.size = c.regs.size := by
  simp [Config.put]

@[simp] theorem Config.input_put (c : Config) (r v : Nat) : (c.put r v).input = c.input := rfl
@[simp] theorem Config.pc_put (c : Config) (r v : Nat) : (c.put r v).pc = c.pc := rfl
@[simp] theorem Config.get_adv (c : Config) (r : Nat) : c.adv.get r = c.get r := rfl
@[simp] theorem Config.regs_adv (c : Config) : c.adv.regs = c.regs := rfl
@[simp] theorem Config.input_adv (c : Config) : c.adv.input = c.input := rfl
@[simp] theorem Config.pc_adv (c : Config) : c.adv.pc = c.pc + 1 := rfl
@[simp] theorem Config.get_mk (c : Config) (q : Nat) (i : List Bool) (r : Nat) :
    (⟨q, c.regs, i⟩ : Config).get r = c.get r := rfl
@[simp] theorem Config.val_reg (c : Config) (r : Nat) : c.val (.reg r) = c.get r := rfl
@[simp] theorem Config.val_const (c : Config) (k : Nat) : c.val (.const k) = k := rfl

/-! ## Runs -/

theorem run_stopped {P : Program} {c : Config} {n m : Nat} {r : Result}
    (hr : ∀ c', r ≠ .next c') (h : run P n c = r) (hnm : n ≤ m) : run P m c = r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [run_add, h]
  cases r <;> simp_all

/-- `c` steps to `c'`. -/
def Next (P : Program) (c c' : Config) : Prop := U2.step P c = .next c'

/-- `c` reaches `c'` in some number of steps. -/
abbrev Reach (P : Program) : Config → Config → Prop := Relation.ReflTransGen (Next P)

/-- `c` reaches `c'` in at least one step. -/
abbrev Reach1 (P : Program) : Config → Config → Prop := Relation.TransGen (Next P)

theorem reach_of_run {P : Program} : ∀ {n : Nat} {c c' : Config},
    run P n c = .next c' → Reach P c c'
  | 0, _, _, h => by cases h; exact .refl
  | n + 1, c, _, h => by
    match hs : U2.step P c with
    | .next _ => simp only [run, hs] at h; exact .head hs (reach_of_run h)
    | .halt | .fatal | .eof => simp [run, hs] at h

theorem reach_iff_run {P : Program} {c c' : Config} :
    Reach P c c' ↔ ∃ n, run P n c = .next c' := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => reach_of_run h⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hab _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by simp [run, show U2.step P _ = _ from hab, hn]⟩

theorem reach1_iff_run {P : Program} {c c' : Config} :
    Reach1 P c c' ↔ ∃ n, run P (n + 1) c = .next c' := by
  refine ⟨fun h => ?_, fun ⟨n, h⟩ => ?_⟩
  · obtain ⟨b, hb, h⟩ := Relation.TransGen.head'_iff.1 h
    obtain ⟨n, hn⟩ := reach_iff_run.1 h
    exact ⟨n, by simp [run, show U2.step P c = _ from hb, hn]⟩
  · match hs : U2.step P c with
    | .next _ => simp only [run, hs] at h; exact .head' hs (reach_of_run h)
    | .halt | .fatal | .eof => simp [run, hs] at h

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

/-! ## Straight-line code -/

/-- `&` and `+`: the instructions that write a register and fall through. -/
def Instr.straight : Instr → Bool
  | .set _ _ | .add _ _ => true
  | _ => false

/-- One straight-line instruction. -/
def stepStraight (c : Config) : Instr → Config
  | .set r x => (c.put r (c.val x)).adv
  | .add r x => (c.put r (c.get r + c.val x)).adv
  | _ => c.adv

/-- The configuration after the straight-line code `is`. -/
def execStraight (is : List Instr) (c : Config) : Config := is.foldl stepStraight c

section Straight

variable {c : Config} {i : Instr} {is js : List Instr}

@[simp] theorem stepStraight_set (r : Nat) (x : Arg) :
    stepStraight c (.set r x) = (c.put r (c.val x)).adv := rfl

@[simp] theorem stepStraight_add (r : Nat) (x : Arg) :
    stepStraight c (.add r x) = (c.put r (c.get r + c.val x)).adv := rfl

@[simp] theorem pc_stepStraight : (stepStraight c i).pc = c.pc + 1 := by cases i <;> rfl

@[simp] theorem input_stepStraight : (stepStraight c i).input = c.input := by cases i <;> rfl

@[simp] theorem size_stepStraight : (stepStraight c i).regs.size = c.regs.size := by
  cases i <;> simp [stepStraight, Config.adv]

@[simp] theorem execStraight_nil : execStraight [] c = c := rfl

@[simp] theorem execStraight_cons : execStraight (i :: is) c = execStraight is (stepStraight c i) :=
  rfl

@[simp] theorem execStraight_append :
    execStraight (is ++ js) c = execStraight js (execStraight is c) := List.foldl_append

@[simp] theorem pc_execStraight : (execStraight is c).pc = c.pc + is.length := by
  induction is generalizing c with
  | nil => rfl
  | cons i is ih => simp [ih]; omega

@[simp] theorem input_execStraight : (execStraight is c).input = c.input := by
  induction is generalizing c with
  | nil => rfl
  | cons i is ih => simp [ih]

@[simp] theorem size_execStraight : (execStraight is c).regs.size = c.regs.size := by
  induction is generalizing c with
  | nil => rfl
  | cons i is ih => simp [ih]

end Straight

/-! ## One instruction -/

/-- Finish a register goal: rewrite `get` of `put`, discharging bounds and inequalities with
`omega`. -/
macro (name := regsDisch) "regs_disch" : tactic =>
  `(tactic| first | omega |
    (simp only [Config.size_put, Config.regs_adv, Config.adv, size_stepStraight,
      size_execStraight]; omega))

/-- Simplify register reads and writes (`get` of `put` and `adv`, sizes, `pc` and `input`),
with the side conditions discharged by `regs_disch`. -/
macro "regs" : tactic => `(tactic| simp (disch := regs_disch) only [Config.get_put_self,
  Config.get_put_ne, Config.get_adv, Config.get_mk, Config.size_put, Config.regs_adv,
  Config.input_put, Config.input_adv, Config.pc_put, Config.pc_adv, Config.val_reg,
  Config.val_const, execStraight_nil, execStraight_cons, execStraight_append, stepStraight_set,
  stepStraight_add, size_execStraight, input_execStraight, pc_execStraight])

theorem exec_set (P : Program) (r : Nat) (x : Arg) (c : Config) :
    exec P (.set r x) c = .next (c.put r (c.val x)).adv := rfl

theorem exec_add (P : Program) (r : Nat) (x : Arg) (c : Config) :
    exec P (.add r x) c = .next (c.put r (c.get r + c.val x)).adv := rfl

theorem exec_eq_jump (P : Program) {r t : Nat} {x : Arg} {c : Config} (h : c.get r = c.val x)
    (ht : c.get t < P.body.size) : exec P (.eq r x t) c = .next { c with pc := c.get t } := by
  simp [exec, h, ht]

theorem exec_eq_next (P : Program) {r t : Nat} {x : Arg} {c : Config} (h : c.get r ≠ c.val x) :
    exec P (.eq r x t) c = .next c.adv := by
  simp [exec, h]

theorem step_regs_size {P : Program} {c d : Config} (h : step P c = .next d) :
    d.regs.size = c.regs.size := by
  unfold step at h
  split at h
  · cases h
  · next i _ =>
    cases i with
    | eq r x t =>
      simp only [exec] at h
      split at h
      · split at h
        · cases h; rfl
        · cases h
      · cases h; rfl
    | read r =>
      simp only [exec] at h
      split at h
      · cases h
      · cases h; simp [Config.put, Config.adv]
    | halt => simp only [exec] at h; split at h <;> cases h
    | set r x | add r x => simp only [exec] at h; cases h; simp [Config.put, Config.adv]

end Chaitin.U2
