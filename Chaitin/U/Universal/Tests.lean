import Chaitin.U.Universal.Turing

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# Tests for the universality construction

* the printer: rendered texts against hand-written strings, which `decode` must read back;
* the assembler: label resolution in assembled fragments, and runs of the result;
* the TM2 compiler: a small hand-written TM2 machine, compiled and run;
* input and output: `encIn`, `pre`, `outVal` and `outDec`;
* the read-on-demand loop of `U_ait_universal`, with stub machines for the search and the
  output;
* the axioms of the headline theorems.
-/

namespace Chaitin.U.Universal.Tests

open Chaitin Chaitin.Universal Asm

/-- Two registers; the body uses every operand kind and a multi-digit label. -/
def p1 : Program :=
  ⟨#[0, 0], #[.dump, .left 0 (.const 1), .left 1 (.reg 0), .right 1, .eq 0 (.const 0) 12,
    .neq 1 (.reg 0) 12, .jump 1 9, .read 0, .goto 12, .goback 1, .set 0 (.const 127),
    .set 1 (.reg 0), .halt]⟩

example : p1.WF = true := by decide

#guard p1.render.toString = "&a,0&b,0/(a,1(b,a)b=a,0,12#b,a,12^b,9!a?12@b&a,127&b,a%"

example : decode (p1.render.toBits ++ [true, false]) = some (p1, [true, false]) := by
  decide +kernel

example : decode (p1.render.toBits ++ [true, false]) = some (p1, [true, false]) :=
  decode_render p1 (by decide) _

/-- No registers at all. -/
def p2 : Program := ⟨#[], #[.goto 1, .halt]⟩

#guard p2.render.toString = "?1%"

example : decode p2.render.toBits = some (p2, []) := by decide

/-- Not well formed: the body starts with `&`, which the parser would take as static. -/
example : (⟨#[0], #[.set 0 (.const 1), .halt]⟩ : Program).WF = false := by decide

/-- Not well formed: a label past the end. -/
example : (⟨#[], #[.goto 2, .halt]⟩ : Program).WF = false := by decide

/-- Not well formed: a register that the prologue doesn't declare. -/
example : (⟨#[0], #[.right 1, .halt]⟩ : Program).WF = false := by decide

/-- info: 'Chaitin.U.decode_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decode_render

/-! ## The assembler -/

/-- Read one bit into `a`; halt if it is `1`, else loop at `loc 2`. The final `halt` is
fragment 1. -/
def a1 : List Frag := [[.read 0, .eq 0 (.const 1) (.ext 1), .goto (.loc 2)]]

#guard (Asm.program 1 a1).render.toString = "&a,0!a=a,1,3?2%"

example : (Asm.program 1 a1).WF = true :=
  Asm.program_WF (by decide) a1 (by decide) (by decide)

example : Halts ((Asm.program 1 a1).render.toBits ++ [true]) :=
  halts_of_haltsWithin (n := 3) (by decide +kernel)

example : haltsWithin 50 ((Asm.program 1 a1).render.toBits ++ [false]) = false := by
  decide +kernel

/-- Three fragments: push 5 and 6 onto `b`, jump to fragment 1; fragment 1 checks the top is 6,
pops, checks 5 and jumps to the final `halt` (fragment 2). Local labels in fragment 1 are
offsets from its own start. -/
def a2 : List Frag :=
  [[.dump, .left 1 (.const 5), .left 1 (.const 6), .goto (.ext 1)],
   [.neq 1 (.const 6) (.loc 4), .right 1, .eq 1 (.const 5) (.ext 2), .goto (.loc 4),
    .goto (.loc 4)]]

#guard (Asm.program 2 a2).render.toString = "&a,0&b,0/(b,5(b,6?4#b,6,8)b=b,5,9?8?8%"

example : (Asm.program 2 a2).WF = true :=
  Asm.program_WF (by decide) a2 (by decide) (by decide)

example : Halts (Asm.program 2 a2).render.toBits :=
  halts_of_haltsWithin (n := 8) (by decide +kernel)

/-! ## The TM2 compiler -/

open Turing in
/-- One stack of booleans. Label 0 pushes `true` then `false` and goes to label 1, which pops
until the stack is empty and then halts. The local state remembers the last pop. -/
def tm1 : Nat → TM2.Stmt (fun _ : Unit => Bool) Nat (Option Bool)
  | 0 => .push () (fun _ => true) (.push () (fun _ => false) (.goto fun _ => 1))
  | _ => .pop () (fun _ o => o) (.branch (fun v => v.isSome) (.goto fun _ => 1) .halt)

/-- The stack is register `a`; `false` and `true` are the digits 1 and 2. Six blocks (two
labels, three states) at fragments 0–5, so the final `halt` is fragment 6. -/
def spec1 : TM2C.Spec Unit Bool Nat (Option Bool) :=
  { reg := fun _ => 0, syms := [false, true], sym := fun b => if b then 2 else 1,
    labels := [0, 1], states := [none, some false, some true], base := 0, onHalt := 6 }

/- Block `(0, none)` pushes and jumps to block `(1, none)` at address 9. That block's dispatch
`=a,1,15=a,2,13)a?33` pops and halts (address 33) when the stack is empty; the other blocks
for label 1 are the same code. -/
#guard (Asm.program 1 (spec1.blocks tm1)).render.toString =
  "&a,0(a,2(a,1?9(a,2(a,1?17(a,2(a,1?25=a,1,15=a,2,13)a?33)a?25)a?17=a,1,23=a,2,21)a?33)a?25)a?17=a,1,31=a,2,29)a?33)a?25)a?17%"

example : (Asm.program 1 (spec1.blocks tm1)).WF = true :=
  Asm.program_WF (by decide) _
    (spec1.blocks_ok tm1 (fun _ => by simp [spec1]) (fun b => by cases b <;> decide) (by decide)
      (by decide))
    (by decide)

/-- Fifteen steps: two pushes and a jump (3); for each of the two symbols, the dispatch tests,
the pop and the jump (3 and 4); for the empty stack, two failed tests, the pop and the jump to
`%` (4); and the `%`. -/
example : Halts (Asm.program 1 (spec1.blocks tm1)).render.toBits :=
  halts_of_haltsWithin (n := 15) (by decide +kernel)

example : haltsWithin 14 (Asm.program 1 (spec1.blocks tm1)).render.toBits = false := by
  decide +kernel

/-! ## Input and output -/

/-- `5 = 101₂`: the digits `1, 0, 1`, each after a `1` flag, then the `0` flag. -/
example : encIn 5 = [true, true, true, false, true, true, false] := by decide

example : encIn 5 = pairs [true, false, true] := by decide

#guard (List.range 64).all fun n => (Nat.bits n).reverse = if n = 0 then [] else true :: pre n

/-- `outVal 5` has digits (lowest first) `4 3 4` for `101₂` read from the lowest digit, then
`2`: `4 + 3·128 + 4·128² + 2·128³`. -/
example : outVal 5 = 4 + 3 * 128 + 4 * 128 ^ 2 + 2 * 128 ^ 3 := by decide

example : outVal 0 = 2 := by decide

#guard (List.range 64).all fun m => outDec (outVal m) == m

/- `outDec` reads digits `4 3 4` as `101₂` and stops at the first digit that is not `3` or
`4`, so a number that is not an `outVal` still decodes. -/
#guard outDec (4 + 3 * 128 + 4 * 128 ^ 2 + 2 * 128 ^ 3) == 5 && outDec 0 == 0 &&
  outDec (4 + 7 * 128 + 4 * 128 ^ 2) == 1

/-- `%` halts with `a = 0`, which is not an `outVal`: `U` is still defined there, with value
`outDec 0 = 0`. -/
example : 0 ∈ Uf prog!"%" :=
  mem_Uf.2 ⟨0, ⟨⟨#[], #[.halt]⟩, [], by decide, 0, _, rfl, by decide, by decide⟩, by
    rw [outDec_eq]; simp⟩

example : (Uf prog!"%").Dom := Uf_dom.2 (halts_of_haltsWithin (n := 1) (by decide))

/-- info: 'Chaitin.U.Universal.U_turing_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Universal.U_turing_universal

/-- info: 'Chaitin.U.Universal.U_computes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Universal.U_computes

/-! ## Prefix-free machines -/

/-- The prefix `[true, false]` is `110₂`, and `pre` reads it back. -/
example : num [true, false] = 6 := by decide

#guard pre 6 == [true, false]

#guard pre (num [false, false, true, false]) == [false, false, true, false]

#guard pre 0 == [] && pre 1 == []

/-- The loop starts with `e = trList [num []] = [bit1, cons]`, the number `4 + 2·128`, which
`aitStart` builds with `(e,2(e,4`. -/
example : TM2C.enc symΓ (Turing.PartrecToTM2.trList [num []]) = 260 := by decide

/-- Pushing a bit on `e` is appending it to the prefix. -/
example : TM2C.enc symΓ (Turing.PartrecToTM2.trList [num [true, false]]) =
    TM2C.enc symΓ (Turing.PartrecToTM2.trList [num [true]]) * 128 + symΓ (bitΓ false) := by decide

/-- The test fragment: `outVal m` ends in the digit `2` exactly when `m = 0`. -/
example : (List.range 20).all (fun m => (outVal m % 128 == 2) == (m == 0)) = true := by decide

/-- The loop's layout with one-block stubs for the two machines: the "search" (fragment 4) sets
`a := 2` (the answer `0`) and goes to the test, and the "output machine" (fragment 5) goes
straight to the final `%` (fragment 6). -/
def aitStub : List Frag :=
  aitLayout 4 5 [[.set 0 (.const 2), .goto (.ext 2)]] [[.goto (.ext 6)]]

/- Fragments at 0 (start), 3 (call the search at 14), 5 (test), 12 (call the output machine at
16), 14 (search), 16 (output machine) and 17 (`%`). -/
#guard (Asm.program 6 aitStub).render.toString =
  "&a,0&b,0&c,0&d,0&e,0&f,0(e,2(e,4?3&a,e?14=a,2,12!f=f,1,10(e,3?3(e,4?3&a,e?16&a,2?5?17%"

example : (Asm.program 6 aitStub).WF = true := Asm.program_WF (by decide) _ (by decide) (by decide)

/-- On empty data the stub halts in twelve steps: two pushes and a jump (3), the call (2), the
stub search (2), the test, the call (2), the stub output machine, and the `%`. With data left it
fails at the `%`. -/
example : Halts (Asm.program 6 aitStub).render.toBits :=
  halts_of_haltsWithin (n := 12) (by decide +kernel)

example : haltsWithin 11 (Asm.program 6 aitStub).render.toBits = false := by decide +kernel

example : haltsWithin 100 ((Asm.program 6 aitStub).render.toBits ++ [true]) = false := by
  decide +kernel

/-- A stub search that answers "read more" while the last bit read is `1` (the top of `e` is
the digit `4`, as it is for the empty prefix): the domain is the words `1ᵏ0`. -/
def aitStub2 : List Frag :=
  aitLayout 4 5 [[.eq 4 (.const 4) (.loc 3), .set 0 (.const 2), .goto (.ext 2), .set 0 (.const 3),
    .goto (.ext 2)]] [[.goto (.ext 6)]]

example : (Asm.program 6 aitStub2).WF = true :=
  Asm.program_WF (by decide) _ (by decide) (by decide)

example : haltsWithin 200 ((Asm.program 6 aitStub2).render.toBits ++ [true, true, false]) = true := by
  decide +kernel

example : haltsWithin 200 ((Asm.program 6 aitStub2).render.toBits ++ [false]) = true := by
  decide +kernel

/-- Reading past the data (`eof`) and stopping before its end (`fatal`) both stop the run. -/
example : haltsWithin 200 ((Asm.program 6 aitStub2).render.toBits ++ [true, true]) = false ∧
    haltsWithin 200 ((Asm.program 6 aitStub2).render.toBits ++ [true, false, true]) = false := by
  decide +kernel

/-- info: 'Chaitin.U.Universal.U_ait_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Universal.U_ait_universal

/-- info: 'Chaitin.U.Universal.U_ait_computes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Universal.U_ait_computes

/-- info: 'Chaitin.U.Universal.K_invariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Universal.K_invariance

end Chaitin.U.Universal.Tests
