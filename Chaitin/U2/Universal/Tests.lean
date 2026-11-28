import Chaitin.U2.Universal.Turing
import Chaitin.Universal.Tests

/-!
# Tests for the universality of U2

* the printer: rendered texts against hand-written strings, which `decode` must read back;
* the simulation of `U`: small `U` programs and their U2 simulations, run side by side;
* the axioms of the headline theorems.
-/

namespace Chaitin.U2.Universal.Tests

open Chaitin.U2 Chaitin.U2.Universal

/-! ## The printer -/

/-- Two registers; every instruction and both kinds of operand. -/
def q1 : Program :=
  ⟨#[.set 0 (.const 0), .set 1 (.const 0), .read 0, .add 1 (.reg 0), .eq 0 (.const 6) 1,
    .set 1 (.const 5), .halt], 2⟩

example : q1.WF = true := by decide

#guard q1.render.toString = "&a,0&b,0!a+b,a=a,110,b&b,101%"

example : decode (q1.render.toBits ++ [true, false]) = some (q1, [true, false]) := by decide

example : decode (q1.render.toBits ++ [true, false]) = some (q1, [true, false]) :=
  decode_render q1 (by decide) _

/- Names in shortlex order: `h` is the 8th register, `aa` the 9th, `hh` the 72nd and `aaa`
the 73rd. -/
#guard (regText 7).toString == "h" && (regText 8).toString == "aa" &&
  (regText 9).toString == "ab" && (regText 71).toString == "hh" && (regText 72).toString == "aaa"

/-- Ten registers: the prologue names `aa` and `ab` after `h`. -/
def q2 : Program :=
  ⟨((U2.prologue 10).toArray.push (.add 9 (.reg 8))).push .halt, 10⟩

#guard q2.render.toString = "&a,0&b,0&c,0&d,0&e,0&f,0&g,0&h,0&aa,0&ab,0+ab,aa%"

#guard decode q2.render.toBits = some (q2, [])

/-- Not well formed: a register that the prologue doesn't name. -/
example : (⟨#[.set 0 (.const 0), .read 1, .halt], 1⟩ : Program).WF = false := by decide

/-- Not well formed: a `%` before the end. -/
example : (⟨#[.halt, .halt], 0⟩ : Program).WF = false := by decide

/-- info: 'Chaitin.U2.decode_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decode_render

/-! ## The simulation of `U` -/

/-- Register `a` when the run halts within `n` steps. -/
def haltA (P : Chaitin.Program) : Nat → Chaitin.Config → Option Nat
  | 0, _ => none
  | n + 1, c =>
    match Chaitin.step P c with
    | .halt => some (c.get 0)
    | .next c' => haltA P n c'
    | _ => none

/-- Register `a` when the run halts within `n` steps. -/
def haltA2 (P : Program) : Nat → Config → Option Nat
  | 0, _ => none
  | n + 1, c =>
    match U2.step P c with
    | .halt => some (c.get 0)
    | .next c' => haltA2 P n c'
    | _ => none

/-- Read a bit into `a`. If it is `1`, call label 6 with the return label in `b`: `@b` returns
to label 3, where `=b,b,7` goes to the `%`. If it is `0`, set `a := 9`. -/
def u1 : Chaitin.Program :=
  ⟨#[0, 0], #[.read 0, .neq 0 (.const 1) 4, .jump 1 6, .eq 1 (.reg 1) 7, .set 0 (.const 9),
    .goto 7, .goback 1, .halt]⟩

example : u1.WF = true := by decide

#guard haltA u1 100 (u1.start [true]) == some 1
#guard haltA u1 100 (u1.start [false]) == some 9

#guard (sim u1).WF
#guard haltA2 (sim u1) 10000 ((sim u1).start [true]) == some 1
#guard haltA2 (sim u1) 10000 ((sim u1).start [false]) == some 9

/- Reading past the data, and data left at the `%`, both stop the run without a halt. -/
#guard haltsWithin 10000 ((sim u1).render.toBits ++ [true])
#guard !haltsWithin 10000 (sim u1).render.toBits
#guard !haltsWithin 10000 ((sim u1).render.toBits ++ [true, true])

/-- Digits: `(a,1` makes `a = 1`; `(b,a` moves the lowest digit of `a` to `b`, so `a = 0` and
`b = 1`; `(b,5` makes `b = 133` and `)b` makes it `1` again. Then `=a,0,7` and `#b,a,9` jump
over the loops at labels 6 and 8, and `&a,b` leaves `a = 1`. -/
def u2 : Chaitin.Program :=
  ⟨#[0, 0], #[.dump, .left 0 (.const 1), .left 1 (.reg 0), .left 1 (.const 5), .right 1,
    .eq 0 (.const 0) 7, .goto 6, .neq 1 (.reg 0) 9, .goto 8, .set 0 (.reg 1), .halt]⟩

example : u2.WF = true := by decide

#guard haltA u2 100 (u2.start []) == some 1
#guard (sim u2).WF
#guard haltA2 (sim u2) 100000 ((sim u2).start []) == some 1

/- The outer loop of `U_ait_universal` with stub machines (`Chaitin.Universal.Tests`): it halts
on empty data, and not with data left. -/
#guard haltsWithin 1000000 (sim (Chaitin.Universal.Asm.program 6 Chaitin.Universal.Tests.aitStub)).render.toBits
#guard !haltsWithin 1000000
  ((sim (Chaitin.Universal.Asm.program 6 Chaitin.Universal.Tests.aitStub)).render.toBits ++ [true])

/-! ## Axioms -/

/-- info: 'Chaitin.U2.Universal.sim_halts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sim_halts_iff

/-- info: 'Chaitin.U2.Universal.U2_turing_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms U2_turing_universal

/-- info: 'Chaitin.U2.Universal.U2_computes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms U2_computes

/-- info: 'Chaitin.U2.Universal.U2_ait_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms U2_ait_universal

/-- info: 'Chaitin.U2.Universal.U2_ait_computes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms U2_ait_computes

/-- info: 'Chaitin.U2.Universal.K_invariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K_invariance

end Chaitin.U2.Universal.Tests
