import Chaitin.U2.SureHaltSound
import Chaitin.U2.Best
import ChaitinTest.Helpers

/-!
# Tests of `sureCheck` and `chargerSure`, derived by hand

Registers are `a = 0`, `b = 1`, `c = 2`, all starting at 0; labels count instructions from 0.

* `!a%` reads one bit and halts on either: probability 1, the graph a read and `%`.
* `!a=a,0,b%` reads until it gets a `1` (`=a,0,b` jumps back to label `b = 0` on a `0`):
  probability 1, but `dataBound`'s lower end stops at `potD − 1`, so `chargerSure` lifts it to
  `potD`. The same for `!a=a,b,a%`, which jumps back to label `a = 0` while `a = b = 0`.
* `&a,10!b=b,1,a%` loops at label 2 on a `1`: probability `1/2`, and the loop is not in the
  attractor of `%`.
* `!a+b,1+c,a=c,b,a%`: on `a = 1`, `b` and `c` rise together and `=c,b,a` jumps back to label
  1 forever: probability `1/2`. The cycle through labels 1 to 3 never joins the attractor.
* `=a,a,a%` jumps to itself: probability 0.
-/

namespace Chaitin.U2.SureHaltTests

open Chaitin.U2

def progOf (w : Word) : Program :=
  match decode w with
  | some (P, _) => P
  | none => ⟨#[], 0⟩

#guard sureCheck (progOf u2!"!a%") dbDefault 0 #[0]
#guard sureCheck (progOf u2!"!a=a,0,b%") dbDefault 0 #[0, 0]
#guard sureCheck (progOf u2!"!a=a,b,a%") dbDefault 0 #[0, 0]
#guard !sureCheck (progOf u2!"&a,10!b=b,1,a%") dbDefault 0 #[0, 0]
#guard !sureCheck (progOf u2!"!a+b,1+c,a=c,b,a%") dbDefault 0 #[0, 0, 0]
#guard !sureCheck (progOf u2!"=a,a,a%") dbDefault 0 #[0]

/-- The charge of `chargerSure` with the gate `gate` and slack 1 at the start of `P` with `n`
registers. -/
def sureAt (gate : Bool) (P : Program) (n : Nat) : Option (Nat × Nat) :=
  let c : Config := ⟨0, Array.replicate n 0, []⟩
  let ch := chargerSure dbDefault (fun _ => gate) 1
  (ch.charge P (ch.build P c) c).2

#guard sureAt true (progOf u2!"!a=a,0,b%") 2 == some (potD, potD)
#guard sureAt true (progOf u2!"!a=a,b,a%") 2 == some (potD, potD)
#guard sureAt true (progOf u2!"&a,10!b=b,1,a%") 2 == some (potD / 2, potD / 2)

/- With a gate that refuses, the charge is `dataBound`'s. -/
#guard sureAt false (progOf u2!"!a=a,0,b%") 2 == some (potD - 1, potD)

/- The text of `!a=a,0,b%` has 9 symbols. -/
#guard (progOf u2!"!a=a,0,b%").textBits == 36

/- The default charger at depth `R` tries `sureCheck` where the text leaves 32 of the `R` bits:
for `!a=a,0,b%` from depth 68 on. -/
#guard sureGate 68 (progOf u2!"!a=a,0,b%") && !sureGate 67 (progOf u2!"!a=a,0,b%")

/-- The charge of `u2ChargerAt R` at the start of `P` with `n` registers. -/
def chargeAt (R : Nat) (P : Program) (n : Nat) : Option (Nat × Nat) :=
  let c : Config := ⟨0, Array.replicate n 0, []⟩
  ((u2ChargerAt R).charge P ((u2ChargerAt R).build P c) c).2

#guard chargeAt 68 (progOf u2!"!a=a,0,b%") 2 == some (potD, potD)
#guard chargeAt 67 (progOf u2!"!a=a,0,b%") 2 == some (potD - 1, potD)

end Chaitin.U2.SureHaltTests
