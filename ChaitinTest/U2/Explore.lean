import Chaitin.U2.Explore

/-!
# Tests of `brentS`

Registers are `a = 0`, `b = 1`, all starting at 0; labels count instructions from 0, and
`=x,y,z` jumps to the label held in `z` when `x = y`.
-/

namespace Chaitin.U2.ExploreTests

open Chaitin.U2

/-- `brentS` on the text `w` with data `d`, from the start, for at most `n` steps. -/
def brentOn (w : Word) (d : List Bool) (n : Nat) : Option Outcome :=
  (decode w).map fun (P, _) => (brentS P n (P.start d) (P.start d) 1 0).toOutcome

/- `!a=a,1,b%` on `10`: reads `a = 1`, jumps to label `b = 0`, reads `a = 0`, falls through to
`%` with every bit read. -/
#guard brentOn u2!"!a=a,1,b%" [true, false] 100 == some .halt
/- The same with a bit left over: `%` with data left. -/
#guard brentOn u2!"!a=a,1,b%" [true, false, false] 100 == some .fatal
/- `=a,a,a%` jumps to label 0 forever: a cycle of length 1. -/
#guard brentOn u2!"=a,a,a%" [] 100 == some .loops
/- `&a,1=a,1,b%` sets `a = 1` and jumps back to label 0: a cycle of length 2, entered after one
step. -/
#guard brentOn u2!"&a,1=a,1,b%" [] 100 == some .loops
/- `+a,1=b,b,b%` jumps back to label 0 with `a` one larger each time: no configuration repeats. -/
#guard (brentOn u2!"+a,1=b,b,b%" [] 100).map (· matches .undecided _) == some true
/- `!a=a,1,b%` on `1` reads past the data at the second read. -/
#guard (brentOn u2!"!a=a,1,b%" [true] 100).map (· matches .eof ⟨0, _, _⟩) == some true

end Chaitin.U2.ExploreTests
