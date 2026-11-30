import Chaitin.U2.DeadFast

/-!
# Tests of `closedFromFast`

Compiled code runs `closedFromFast` for `closedFrom` (`closedFrom_eq_fast`). The kernel evaluates
`deadFrom` through `closedFrom` itself, and `#guard` through `closedFromFast`: both must give the
same answers, dead and not dead, on the programs of the dead checks in `ChaitinTest.U2.Basic`.
-/

namespace Chaitin.U2.DeadFastTests

open Chaitin.U2

/-- A program with the configuration to check from: `(text, pc, regs)`. -/
def deadCases : List (Word × Nat × Array Nat) :=
  [(u2!"+a,1=a,b,c=c,c,c%", 0, #[0, 0, 0]),
   (u2!"+a,1=b,b,b%", 0, #[0, 0]),
   (u2!"!a=b,b,b%", 0, #[0, 0]),
   (u2!"!a+b,a=b,11,c=c,c,c%", 0, #[0, 0, 0]),
   (u2!"!a=a,a,b%", 1, #[1, 0]),
   (u2!"!a=a,1,b%", 1, #[1, 0]),
   (u2!"!a=a,1,b%", 0, #[0, 0]),
   (u2!"!a=a,0,a%", 0, #[0])]

/-- `deadFrom` on a case, through `closedFrom`, or through `closedFromFast` when `fast`. -/
def deadOn (fast : Bool) : Word × Nat × Array Nat → Bool
  | (w, pc, regs) =>
    match decode w with
    | some (P, _) =>
      if fast then closedFromFast (dsucc P deadCap) deadBudget (DConf.ofConcrete deadCap pc regs)
      else deadFrom P deadCap deadBudget pc regs
    | none => false

example : deadCases.map (deadOn false) = [true, true, true, true, true, false, false, false] := by
  decide +kernel

#guard deadCases.map (deadOn true) == [true, true, true, true, true, false, false, false]

/- Compiled code runs `deadFrom` through `closedFromFast` too. -/
#guard deadCases.map (deadOn false) == deadCases.map (deadOn true)

end Chaitin.U2.DeadFastTests
