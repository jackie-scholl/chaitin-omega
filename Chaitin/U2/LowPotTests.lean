import Chaitin.U2.LowPotSound
import Chaitin.U2.TextDeadTests

/-!
# Tests of the lower bound on unfinished text, derived by hand

Registers are `a = 0`, `b = 1`, all starting at 0; labels count instructions from 0. `qOf B` is
in units of `1 / potD`, `potD = 2^32`.

* `B` empty: `Q = %` halts on the empty data, `q = potD`.
* `!a`: `Q = !a%` reads one bit and halts, on either bit: mass 1, `q = potD` (no `=` after the
  read).
* `=a,a,a`: `Q = =a,a,a%` jumps to label `a = 0` forever: `q = 0`.
* `!a&b,1=a,1,b`: `Q` reads `a`, sets `b = 1`; on `a = 0` it falls through to `%` and halts;
  on `a = 1` it jumps to label 1 and loops between labels 1 and 2 without reading. Mass `1/2`,
  and the lower iteration gets it exactly: the `%` node is `potD`, the loop stays `0`, and the
  read averages them, `q = potD / 2`.
* `!a=a,1,b`: on `a = 1` it jumps back to label 0 and reads again, on `a = 0` it halts: mass
  `∑ 2^{-(k+1)} = 1`. The iteration from 0 approaches it from below, losing at most one unit per
  sweep to rounding.
* The straight-line mass at the empty text: `%` alone weighs `1/16`, and `!a%` `2^{-12}` more,
  so `F ≥ potD · (2^{-4} + 2^{-12})`; it is below the potential `T`, which counts every
  completion.
* At the text `!a!` (finished `!a`, then `!` in progress) `q = potD`, so `potLo` is `F` itself;
  at `=a,a,a!`, `q = 0` and `potLo = 0`.
-/

open scoped ENNReal

namespace Chaitin.U2.LowPotTests

open Chaitin.U2 Chaitin.U2.TextDeadTests

def doneOf (s : String) : List Instr := (stateOf s).done

#guard doneOf "!a!" == [.read 0]
#guard doneOf "!a&b,1=a,1,b!" == [.eq 0 (.const 1) 1, .set 1 (.const 1), .read 0]

#guard qOf dbDefault [] == potD
#guard qOf dbDefault (doneOf "!a!") == potD
#guard qOf dbDefault (doneOf "=a,a,a!") == 0
#guard qOf dbDefault (doneOf "!a&b,1=a,1,b!") == potD / 2
#guard potD - 400 ≤ qOf dbDefault (doneOf "!a=a,1,b!") && qOf dbDefault (doneOf "!a=a,1,b!") ≤ potD

#guard slAt slTable PState.init ≥ potD / 16 + potD / 2 ^ 12
#guard slAt slTable PState.init ≤ (mkPotTable potRounds).potT PState.init
#guard slAt slTable (stateOf "=a,") == 0
#guard slAt slTable (stateOf "%") == potD

#guard potLo (stateOf "!a!") == slAt slTable (stateOf "!a!")
#guard potLo (stateOf "!a!") > 0
#guard potLo (stateOf "=a,a,a!") == 0

/-- A small certificate with the lower bound on open text: 37 bits at text depth 44, against
35 for `u2BoundsPotB 1000 44 0`. -/
theorem omega2_bounds_44_l :
    (1103982169995 : ℝ≥0∞) / 2 ^ 44 ≤ Ω_U2 ∧ Ω_U2 ≤ (1103982170051 : ℝ≥0∞) / 2 ^ 44 :=
  omega2_bounds_potL 1000 44 0 _ _ (by native_decide)

end Chaitin.U2.LowPotTests
