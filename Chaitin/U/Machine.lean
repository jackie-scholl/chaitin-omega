import Chaitin.U.Syntax

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# Semantics

A run halts only by executing `%` with every data bit read. Reading past the end of the data
(`eof`) and every other failure (`fatal`: halting with unread data, `@R` to a non-label) are
distinguished, because appending data to the word can rescue an `eof` but never a `fatal`.
-/

namespace Chaitin.U

structure Config where
  pc : Nat
  regs : Array Nat
  input : List Bool
  deriving DecidableEq, Repr

inductive Result where
  | next (c : Config)
  | halt
  | fatal
  | eof
  deriving DecidableEq, Repr

def Config.get (c : Config) (r : Nat) : Nat := c.regs.getD r 0

def Config.put (c : Config) (r v : Nat) : Config := { c with regs := c.regs.setIfInBounds r v }

def Config.adv (c : Config) : Config := { c with pc := c.pc + 1 }

def Config.val (c : Config) (x : Operand) : Nat := x.eval c.regs

def exec (P : Program) (i : Instr) (c : Config) : Result :=
    match i with
    | .goto l => .next { c with pc := l }
    | .jump r l => .next { c.put r (c.pc + 1) with pc := l }
    | .goback r =>
        if c.get r < P.body.size then .next { c with pc := c.get r } else .fatal
    | .eq r x l => if c.get r % 128 = c.val x % 128 then .next { c with pc := l } else .next c.adv
    | .neq r x l => if c.get r % 128 = c.val x % 128 then .next c.adv else .next { c with pc := l }
    | .right r => .next (c.put r (c.get r / 128)).adv
    | .left r x =>
        let c1 := c.put r (c.get r * 128 + c.val x % 128)
        match x with
        | .reg r2 => .next (c1.put r2 (c1.get r2 / 128)).adv
        | .const _ => .next c1.adv
    | .set r x => .next (c.put r (c.val x)).adv
    | .read r =>
        match c.input with
        | [] => .eof
        | b :: bs => .next { (c.put r (if b then 1 else 0)).adv with input := bs }
    | .dump => .next c.adv
    | .halt => if c.input = [] then .halt else .fatal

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

def Program.start (P : Program) (d : List Bool) : Config := ⟨0, P.init, d⟩

/-- `w` is a program (with its data) and it halts. This is the domain of `U`. -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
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

end Chaitin.U
