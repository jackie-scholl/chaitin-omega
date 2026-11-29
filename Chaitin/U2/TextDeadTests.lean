import Chaitin.U2.TextDeadSound

/-!
# Tests of the dead check on unfinished text, derived by hand

Labels count finished instructions from 0; registers are `a = 0`, `b = 1`, all starting at 0.
A symbol after a finished operand list that starts a new instruction (`&` below) finishes the
instruction before it, so `=a,a,a&` has the finished code `=a,a,a` and `=a,a,a` alone has none.

* `=a,a,a&`: `a = a`, so it jumps to label `a = 0`, itself, forever: dead. Every completion
  (with more registers too, as in `=a,a,a&b,1%`) runs only label 0.
* `=a,a,a`: nothing is finished, so label 0 is code not yet written: not dead.
* `=a,1,a&`: `a = 0 ≠ 1`, so it falls through to label 1, not yet written: not dead.
* `+a,11=a,a,a&`: `a = 3`, and label 1 jumps to label 3, past the finished code (2 labels): not
  dead. Indeed `+a,11=a,a,a&a,0%` halts at label 3.
* `!a=a,a,b&`: whatever bit it reads, `a = a` jumps to label `b = 0`, which reads again: dead.
* `!a=a,0,b&`: on the bit 1, `a ≠ 0` falls through to label 2, not yet written: not dead; and
  `!a=a,0,b%` halts on the data `1`.
* `&a,1=a,1,b+`: `a = 1`, so it jumps to label `b = 0`, forever: dead.
* `=a,a,a%`, a complete program that loops: dead.
-/

open scoped ENNReal

namespace Chaitin.U2.TextDeadTests

open Chaitin.U2

def stateOf (s : String) : PState :=
  ((parse (Text.ofString s).toBits).map (·.ps)).getD PState.init

#guard (stateOf "=a,a,a&").done == [.eq 0 (.reg 0) 0]
#guard (stateOf "=a,a,a").done == []

#guard textCheck (stateOf "=a,a,a&")
#guard !textDead textCap textBudget (stateOf "=a,a,a")
#guard !textCheck (stateOf "=a,1,a&")
#guard !textCheck (stateOf "+a,11=a,a,a&")
#guard haltsWithin 10 u2!"+a,11=a,a,a&a,0%"
#guard textCheck (stateOf "!a=a,a,b&")
#guard !textCheck (stateOf "!a=a,0,b&")
#guard haltsWithin 10 (u2!"!a=a,0,b%" ++ [true])
#guard textCheck (stateOf "&a,1=a,1,b+")
#guard textDead textCap textBudget (stateOf "=a,a,a%")

/-- `=a,a,a&` is dead whatever follows. -/
example (u : Word) : ¬ Halts (u2!"=a,a,a&" ++ u) :=
  textDead_sound (T := textCap) (budget := textBudget) (s := stateOf "=a,a,a&")
    (by decide +kernel) (x := ⟨stateOf "=a,a,a&", 0, 0⟩) (by decide +kernel) rfl u

/-! ## The explorer

After `=a,a,a` (3 finished operands) no letter, digit or `,` is accepted, so the 5 accepted
symbols are `+ = & !`, which finish `=a,a,a` and leave dead text, and `%`, which gives the
complete program `=a,a,a%`, which loops. With 4 text bits left and the potential `1`, each of
the 4 open children counts `1` without the check and nothing with it, and their subtrees are not
walked: 5 text states (the root and the 4 children) become 1. -/

def noDead : DeadCheck := fun _ _ _ => false

#guard exploreTPX noDead (fun _ => false) 100 (fun _ => 1) 0 4 (stateOf "=a,a,a") == ⟨0, 4, 0, 0⟩
#guard exploreTPX noDead textCheck 100 (fun _ => 1) 0 4 (stateOf "=a,a,a") == ⟨0, 0, 0, 0⟩
#guard textNodesX (fun _ => false) 4 (stateOf "=a,a,a") == (5, 1)
#guard textNodesX textCheck 4 (stateOf "=a,a,a") == (1, 1)

/-! Without a text check `exploreTPX` is `exploreTP`; checking at every state finds nothing
more than checking at boundaries. -/

#guard exploreTPX noDead (fun _ => false) 100 (fun _ => 1) 2 20 PState.init ==
  exploreTP noDead 100 (fun _ => 1) 2 20 PState.init
#guard u2TallyPotXWith (fun _ => false) deadCap deadBudget 1000 36 0 == u2TallyPotK 1000 36 0
#guard u2TallyPotXWith textCheckAll deadCap deadBudget 1000 36 0 == u2TallyPotX 1000 36 0

/-! ## A certificate -/

/-- Every word of at most 36 bits, with the check for unreachable `%`, the potential and the dead
check on unfinished text: one unit better than `omega2_bounds_potK 1000 36 0`. -/
theorem omega2_bounds_36_x :
    (4312430100 : ℝ≥0∞) / 2 ^ (36 + 0) ≤ Ω_U2 ∧ Ω_U2 ≤ 4312430354 / 2 ^ (36 + 0) :=
  omega2_bounds_potX 1000 36 0 4312430100 4312430354 (by native_decide)

#guard u2BoundsPotK 1000 36 0 == (4312430100, 4312430355)

end Chaitin.U2.TextDeadTests
