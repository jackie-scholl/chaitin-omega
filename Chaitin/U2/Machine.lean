module

public import Chaitin.U2.Syntax

/-!
# Semantics of U2

A run halts only by executing `%` with every data bit read. `eof` (reading past the data) is
kept apart from the other failures (`fatal`: unread data at `%`, an illegal branch), because
appending data can rescue an `eof` but never a `fatal`.
-/

@[expose] public section

namespace Chaitin.U2

/-- A configuration of a running program. -/
structure Config where
  /-- The label of the next instruction. -/
  pc : Nat
  /-- The register values; register `r` is `regs[r]`. -/
  regs : Array Nat
  /-- The data bits not yet read. -/
  input : List Bool
  deriving DecidableEq, Repr

/-- The outcome of one step: the next configuration, or one of the final outcomes. -/
inductive Result where
  | next (c : Config)
  | halt
  | fatal
  | eof
  deriving DecidableEq, Repr

/-- The value of register `r` (`0` if out of range). -/
def Config.get (c : Config) (r : Nat) : Nat := c.regs.getD r 0

/-- Set register `r` to `v` (no change if out of range). -/
def Config.put (c : Config) (r v : Nat) : Config := { c with regs := c.regs.setIfInBounds r v }

/-- Move to the next instruction. -/
def Config.adv (c : Config) : Config := { c with pc := c.pc + 1 }

/-- The value of an operand. -/
def Config.val (c : Config) : Arg → Nat
  | .reg r => c.get r
  | .const k => k

/-- Execute instruction `i` of `P`. `=` jumps to the label held in its third register, and a
jump outside the program is `fatal`. -/
def exec (P : Program) (i : Instr) (c : Config) : Result :=
  match i with
  | .eq r x t =>
      if c.get r = c.val x then
        if c.get t < P.body.size then .next { c with pc := c.get t } else .fatal
      else .next c.adv
  | .set r x => .next (c.put r (c.val x)).adv
  | .add r x => .next (c.put r (c.get r + c.val x)).adv
  | .read r =>
      match c.input with
      | [] => .eof
      | b :: bs => .next { (c.put r b.toNat).adv with input := bs }
  | .halt => if c.input = [] then .halt else .fatal

/-- Execute the instruction at `c.pc`; a `pc` outside the program is `fatal`. -/
def step (P : Program) (c : Config) : Result :=
  match P.body[c.pc]? with
  | none => .fatal
  | some i => exec P i c

/-- Run for at most `n` steps. `halt`, `fatal` and `eof` are final. -/
def run (P : Program) : Nat → Config → Result
  | 0, c => .next c
  | n + 1, c =>
    match step P c with
    | .next c' => run P n c'
    | r => r

/-- The initial configuration on data `d`: label 0, every register 0. -/
def Program.start (P : Program) (d : List Bool) : Config :=
  ⟨0, Array.replicate P.nregs 0, d⟩

/-- `w` is a U2 program with its data, and it halts. This is the domain of U2. -/
def Halts (w : Word) : Prop :=
  ∃ P d, decode w = some (P, d) ∧ ∃ n, run P n (P.start d) = .halt

/-- Executable: `w` halts within `n` steps. -/
def haltsWithin (n : Nat) (w : Word) : Bool :=
  match decode w with
  | some (P, d) => run P n (P.start d) == .halt
  | none => false

theorem halts_of_haltsWithin {n : Nat} {w : Word} (h : haltsWithin n w = true) : Halts w := by
  unfold haltsWithin at h
  split at h
  · next P d hd => exact ⟨P, d, hd, n, by simpa using h⟩
  · simp at h

theorem run_add (P : Program) (n m : Nat) (c : Config) :
    run P (n + m) c = match run P n c with
      | .next c' => run P m c'
      | r => r := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [run]
    cases step P c with
    | next c' => exact ih c'
    | halt => rfl
    | fatal => rfl
    | eof => rfl

/-- A run that ends in `fatal` or `eof` never halts. -/
theorem run_ne_halt_of_final {P : Program} {n : Nat} {c : Config} {r : Result}
    (h : run P n c = r) (hr : r = .fatal ∨ r = .eof) (m : Nat) : run P m c ≠ .halt := by
  intro hm
  rcases Nat.le_total m n with hle | hle
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [run_add, hm] at h
    rcases hr with rfl | rfl <;> simp at h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [run_add, h] at hm
    rcases hr with rfl | rfl <;> simp at hm

/-- A run at `c'` after `n` steps that halts after `m` steps halts from `c'` after the other
`m - n`. -/
theorem run_halt_after {P : Program} {n m : Nat} {c c' : Config} (h : run P n c = .next c')
    (hm : run P m c = .halt) : n < m ∧ run P (m - n) c' = .halt := by
  rcases Nat.lt_or_ge n m with hlt | hle
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
    rw [run_add, h] at hm
    exact ⟨hlt, by rwa [Nat.add_sub_cancel_left]⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [run_add, hm] at h
    cases h

/-- A run that gets to `c'` and never halts from there never halts. -/
theorem run_ne_halt_of_next {P : Program} {n : Nat} {c c' : Config} (h : run P n c = .next c')
    (h' : ∀ m, run P m c' ≠ .halt) (m : Nat) : run P m c ≠ .halt :=
  fun hm => h' _ (run_halt_after h hm).2

/-- A run that comes back to its start never halts. -/
theorem run_ne_halt_of_cycle {P : Program} {k : Nat} {c : Config} (hk : 0 < k)
    (h : run P k c = .next c) (m : Nat) : run P m c ≠ .halt := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro hm
    obtain ⟨hkm, h2⟩ := run_halt_after h hm
    exact ih (m - k) (by omega) h2

/-- A run from a configuration in a set closed under `step`, none of whose configurations
halts, never halts. -/
theorem run_ne_halt_of_inv {P : Program} (S : Config → Prop)
    (hS : ∀ c, S c → step P c ≠ .halt ∧ ∀ c', step P c = .next c' → S c')
    {c : Config} (hc : S c) (m : Nat) : run P m c ≠ .halt := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := hS c hc
    simp only [run]
    cases hs : step P c with
    | next c' => exact ih (h2 c' hs)
    | halt => exact absurd hs h1
    | fatal => simp
    | eof => simp

theorem not_halts_of_decode {w : Word} {P : Program} {d : List Bool}
    (hd : decode w = some (P, d)) (h : ∀ m, run P m (P.start d) ≠ .halt) : ¬ Halts w := by
  rintro ⟨P', d', hd', m, hm⟩
  rw [hd] at hd'
  cases hd'
  exact h m hm

theorem not_halts_of_decode_none {w : Word} (hd : decode w = none) : ¬ Halts w := by
  rintro ⟨P, d, h, -⟩
  rw [hd] at h
  cases h

/-- Executable: `w` is not a program, or its run ends in `fatal` or `eof` within `n` steps. -/
def failsWithin (n : Nat) (w : Word) : Bool :=
  match decode w with
  | none => true
  | some (P, d) =>
    match run P n (P.start d) with
    | .fatal | .eof => true
    | _ => false

theorem not_halts_of_failsWithin {n : Nat} {w : Word} (h : failsWithin n w = true) :
    ¬ Halts w := by
  unfold failsWithin at h
  split at h
  · next hd => exact not_halts_of_decode_none hd
  · next P d hd =>
    refine not_halts_of_decode hd (run_ne_halt_of_final (n := n) rfl ?_)
    split at h <;> simp_all

/-- Executable: the run of `w` is back at its start after `k > 0` steps. -/
def cyclesWithin (k : Nat) (w : Word) : Bool :=
  match decode w with
  | none => false
  | some (P, d) => 0 < k && run P k (P.start d) == .next (P.start d)

theorem not_halts_of_cyclesWithin {k : Nat} {w : Word} (h : cyclesWithin k w = true) :
    ¬ Halts w := by
  unfold cyclesWithin at h
  split at h
  · simp at h
  · next P d hd =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact not_halts_of_decode hd (run_ne_halt_of_cycle h.1 h.2)

end Chaitin.U2
