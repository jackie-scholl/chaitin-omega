import Chaitin.U2.EqCloseSound
import ChaitinTest.Helpers

/-!
# Tests of the look-ahead potential, derived by hand

Registers are `a = 0`, `b = 1`, …; `potD = 2^32`.

* With the constant potential `160` and no dead check, one symbol ahead of `!a!` (a register
  name expected) the children are the names `a` and `b` (the next new register), every other
  symbol is rejected: `⌈2 · 160 / 16⌉ = 20`.
* One symbol ahead of `!a!b`: the children are the 4 opcodes (`160` each) and `%`, which
  finishes the program (`potD`), so the sum is above `16 · 160` and the charge stays `160`. With
  a check that holds everywhere, the children that close `!b` add nothing, and no longer name is
  allowed (`ba` is not the next register), so the charge is `0`.
* `&a,b&b,c!c!d=e,f`: `e` and `f` are never written, so the `=` always jumps, to the value of
  `R3`. Every register holds 0 or 1 (data bits and copies of them), so the jump lands at label 0
  or 1, inside the finished code, and the run reads forever: for each of the 7 registers `R3`
  can name, the closed text is dead, and no name of two letters is allowed yet. `u2EqPot` is 0,
  where `u2Pot` is not.
* Outside `=R1,X`, `u2EqPot` is `u2Pot`.
-/

namespace Chaitin.U2.EqCloseTests

open scoped ENNReal
open Chaitin.U2 Chaitin.U2.Tests

#guard lookPot (fun _ => false) (fun _ => 160) 1 (stateOf "!a!") == 20
#guard lookPot (fun _ => false) (fun _ => 160) 1 (stateOf "!a!b") == 160
#guard lookPot (fun _ => true) (fun _ => 160) 1 (stateOf "!a!b") == 0
#guard (stateOf "&a,b&b,c!c!d=e,f").inEqX
#guard !(stateOf "&a,b&b,c!c!d=e,").inEqX

example : u2EqPot (stateOf "&a,b&b,c!c!d=e,f") = 0 ∧ u2Pot (stateOf "&a,b&b,c!c!d=e,f") ≠ 0 := by
  native_decide

example : u2EqPot (stateOf "!a&b,1") = u2Pot (stateOf "!a&b,1") := rfl

/-- The explorer of `u2Tally` with `u2EqPot` at depth 40; `u2Bounds` gives `68998885642` above. -/
theorem Ω_U2_bounds_eqPot_40 :
    (68998885622 : ℝ≥0∞) / 2 ^ 40 ≤ Ω_U2 ∧ Ω_U2 ≤ 68998885630 / 2 ^ 40 :=
  Ω_U2_bounds_eqPot 1000 40 (u2Thresh 40 40) (u2Thresh 40 0) _ _ (by native_decide)

example : u2Bounds 1000 40 (u2Thresh 40 40) (u2Thresh 40 0) = (68998885622, 68998885642) := by
  native_decide

/--
info: 'Chaitin.U2.EqCloseTests.Ω_U2_bounds_eqPot_40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Ω_U2_bounds_eqPot_40._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_eqPot_40

end Chaitin.U2.EqCloseTests
