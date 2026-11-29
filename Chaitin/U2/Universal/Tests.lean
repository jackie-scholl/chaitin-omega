import Chaitin.U2.Universal.Acceptable

/-!
# Tests for the universality of U2

* the printer: rendered texts against hand-written strings, which `decode` must read back;
* the TM2 compiler: small hand-written TM2 machines, compiled, laid out and run;
* the loop of `aitProg_spec` with stub machines;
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

/-! ## The TM2 compiler -/

/-- Register `a` when `w` halts within `n` steps. -/
def haltWithin (n : Nat) (w : Word) : Option Nat := (List.range n).findSome? (haltReg · w)

open Turing Chaitin.Compile.TM2C

/-- One label, which pushes `true` and halts. -/
def tm0 : Nat → TM2.Stmt (fun _ : Unit => Bool) Nat Unit := fun _ =>
  .push () (fun _ => true) .halt

/-- The stack is register `a`, with `false` and `true` the digits 1 and 2. One block (piece 0),
so the final `%` is piece 1. -/
def spec0 : Spec Unit Bool Nat Unit :=
  { reg := fun _ => 0, syms := [false, true], sym := fun b => if b then 2 else 1,
    labels := [0], states := [()], base := 0, onHalt := 1 }

/-- With scratch registers from `M = b`, six registers `a`–`f`, so the block starts at label 6:
seven doublings of `a` and `+a,10` push the digit 2, and `&b,10000 =b,b,b` jumps to label
`6 + 10 = 16`, the `%`. -/
def p0 : Program := layout 6 (TM2ToU2.blocks spec0 1 tm0)

#guard p0.render.toString = "&a,0&b,0&c,0&d,0&e,0&f,0" ++ String.join (List.replicate 7 "+a,a") ++
  "+a,10&b,10000=b,b,b%"

example : p0.WF = true := by decide

/- Seventeen steps: the prologue (6), the doublings and the push (8), the jump (2) and the `%`;
`a` is then `0 · 128 + 2`. -/
#guard haltWithin 17 p0.render.toBits == some 2 && haltWithin 16 p0.render.toBits == none

/-- One stack of booleans. Label 0 pushes `true` then `false` and goes to label 1, which pops
until the stack is empty and then halts. The local state remembers the last pop. -/
def tm1 : Nat → TM2.Stmt (fun _ : Unit => Bool) Nat (Option Bool)
  | 0 => .push () (fun _ => true) (.push () (fun _ => false) (.goto fun _ => 1))
  | _ => .pop () (fun _ o => o) (.branch (fun v => v.isSome) (.goto fun _ => 1) .halt)

/-- Label 1 pops once and halts. -/
def tm2 : Nat → TM2.Stmt (fun _ : Unit => Bool) Nat (Option Bool)
  | 0 => .push () (fun _ => true) (.push () (fun _ => false) (.goto fun _ => 1))
  | _ => .pop () (fun _ o => o) .halt

/-- Six blocks (two labels, three states), so the final `%` is piece 6. -/
def spec1 : Spec Unit Bool Nat (Option Bool) :=
  { reg := fun _ => 0, syms := [false, true], sym := fun b => if b then 2 else 1,
    labels := [0, 1], states := [none, some false, some true], base := 0, onHalt := 6 }

def p1 : Program := layout 6 (TM2ToU2.blocks spec1 1 tm1)

def p2 : Program := layout 6 (TM2ToU2.blocks spec1 1 tm2)

/- A label-0 block is two pushes of 8 instructions and a jump of 2; a label-1 block is `divmod`
(15), `&a,d` and a dispatch of 10 (two tests of 2, and three jumps of 2). With the prologue,
the blocks start at labels 6, 24, 42, 60, 86 and 112, and the `%` is at 138. -/
#guard (List.range 7).map (addrs 6 (TM2ToU2.blocks spec1 1 tm1)) == [6, 24, 42, 60, 86, 112, 138]

#guard p1.body.size == 139 && p1.body[138]? == some .halt

example : p1.WF = true := by decide

/- The stack `[false, true]` is `1 + 2 · 128`. Block `(0, none)` builds it and jumps to block
`(1, none)` at label 60. -/
#guard (p1.body.toList.drop 6).take 18 ==
  List.replicate 7 (.add 0 (.reg 0)) ++ [.add 0 (.const 2)] ++
    List.replicate 7 (.add 0 (.reg 0)) ++ [.add 0 (.const 1), .set 1 (.const 60), .eq 1 (.reg 1) 1]

/- The dispatch of block `(1, none)`, at label `60 + 16`: digit `1` (`false`) goes to label
`76 + 8`, digit `2` (`true`) to `78 + 4`, and digit `0` (empty) falls through to the jump to
the `%`. Then the jumps for `true` (to block `(1, some true)` at 112) and `false` (to block
`(1, some false)` at 86). -/
#guard (p1.body.toList.drop 76).take 10 ==
  [.set 1 (.const 84), .eq 4 (.const 1) 1, .set 1 (.const 82), .eq 4 (.const 2) 1,
   .set 1 (.const 138), .eq 1 (.reg 1) 1, .set 1 (.const 112), .eq 1 (.reg 1) 1,
   .set 1 (.const 86), .eq 1 (.reg 1) 1]

/- `tm1` pops both symbols and halts with the stack empty; `tm2` pops `false` and halts with
the stack `[true]`, the number `2`. -/
#guard haltWithin 100000 p1.render.toBits == some 0 && haltWithin 100000 p2.render.toBits == some 2

/-! ## The loop with stub machines -/

/-- The loop's pieces with one-piece stubs for the two machines: the "search" (piece 6) sets
`a := 2` (the answer `0`) and goes to the test, and the "output machine" (piece 7) goes
straight to the final `%` (piece 8). -/
def aitStub : List Piece :=
  [aitStart, aitCall 6, aitTest, pushBit 3, pushBit 4, aitCall 7,
    fun A _ => [.set 0 (.const 2)] ++ jmpTo 6 (A 2), fun A _ => jmpTo 6 (A 8)]

/- Eleven registers `a`–`h`, `aa`, `ab`, `ac`, with `M = g`. The pieces have lengths 3, 3, 5,
10, 10, 3, 3 and 2, so they start at labels 11, 14, 17, 22, 32, 42, 45 and 48, and the `%` is
at 50: `260 = 100000100₂`, `14 = 1110₂`, `45 = 101101₂`, `42 = 101010₂`, `32 = 100000₂`,
`48 = 110000₂`, `17 = 10001₂` and `50 = 110010₂`. -/
#guard (layout 11 aitStub).render.toString =
  "&a,0&b,0&c,0&d,0&e,0&f,0&g,0&h,0&aa,0&ab,0&ac,0" ++
  "&e,100000100&g,1110=g,g,g" ++
  "&a,e&g,101101=g,g,g" ++
  "&g,101010=a,10,g!f&g,100000=f,1,g" ++ String.join (List.replicate 7 "+e,e") ++
    "+e,11&g,1110=g,g,g" ++ String.join (List.replicate 7 "+e,e") ++ "+e,100&g,1110=g,g,g" ++
  "&a,e&g,110000=g,g,g" ++
  "&a,10&g,10001=g,g,g" ++
  "&g,110010=g,g,g%"

#guard (layout 11 aitStub).WF

/- On empty data the stub halts in 28 steps: the prologue (11), the start (3), the call (3),
the stub search (3), the test (2), the call (3), the stub output machine (2) and the `%`. With
data left it fails at the `%`. -/
#guard haltsWithin 28 (layout 11 aitStub).render.toBits &&
  !haltsWithin 27 (layout 11 aitStub).render.toBits

#guard !haltsWithin 1000 ((layout 11 aitStub).render.toBits ++ [true]) &&
  failsWithin 28 ((layout 11 aitStub).render.toBits ++ [true])

/-- A stub search that always answers "read more" (`a := 3`): the run reads all the data, one
bit per round, and then fails reading past it. -/
def aitMore : List Piece :=
  [aitStart, aitCall 6, aitTest, pushBit 3, pushBit 4, aitCall 7,
    fun A _ => [.set 0 (.const 3)] ++ jmpTo 6 (A 2), fun A _ => jmpTo 6 (A 8)]

#guard (layout 11 aitMore).WF

#guard failsWithin 1000 ((layout 11 aitMore).render.toBits ++ [true, false]) &&
  !haltsWithin 1000 ((layout 11 aitMore).render.toBits ++ [true, false])

/-- The prefix `e` after reading `1` then `0`: the stack `trList [prefixNum [true, false]]`.
Each round pushes the bit on `e` with seven doublings and `+e,4` or `+e,3`. -/
example : 260 * 128 * 128 + 4 * 128 + 3 =
    enc Chaitin.Compile.symΓ (PartrecToTM2.trList [Chaitin.prefixNum [true, false]]) := by
  decide

/-! ## Reading the output -/

/-- `a := v`, then `aitOut` and the final `%`. -/
def outProg (v : ℕ) : Program := layout 11 [fun _ _ => [.set 0 (.const v)], aitOut]

#guard (outProg 0).WF

/- `aitOut` turns `outVal m` into `m`: `outVal 0 = 2`, `outVal 1 = 4 + 2 · 128`,
`outVal 6 = 3 + 4 · 128 + 4 · 128² + 2 · 128³`. `divmod` counts up to its argument, so only
small values run here. -/
#guard [0, 1].all fun m =>
  haltWithin 5000 (outProg (Chaitin.Compile.outVal m)).render.toBits == some m

#guard Chaitin.Compile.outVal 1 == 4 + 2 * 128 &&
  Chaitin.Compile.outVal 6 == 3 + 4 * 128 + 4 * 128 ^ 2 + 2 * 128 ^ 3

/-! ## Compiled `ToPartrec.Code` machines -/

section Codes

open Chaitin.Compile PartrecToTM2

/-- Register `a` at the halt, with the steps left, within `n` steps from `c`. -/
def outRun (P : Program) : Nat → Config → Option (Nat × Nat)
  | 0, _ => none
  | n + 1, c => match Chaitin.U2.step P c with
    | Result.next c' => outRun P n c'
    | Result.halt => some (c.get 0, n)
    | _ => none

/-- Register `a` at the halt of `P` on empty data, within `n` steps. -/
def outOf (P : Program) (n : Nat) : Option Nat := (outRun P n (P.start [])).map Prod.fst

/-- The machine for `c` on input `n`: `a := trList [n]`, a jump to its first block, its blocks
(with scratch registers from `M = g`), then `aitOut` and the final `%`. -/
def machProg (c : ToPartrec.Code) (n : ℕ) : Program :=
  layout 11 ([fun A _ => [.set 0 (.const (enc symΓ (trList [n])))] ++
      jmpTo 6 (A ((specAt c 1 (1 + nblk c)).blk (trNormal c Cont'.halt) none))] ++
    TM2ToU2.blocks (specAt c 1 (1 + nblk c)) 6 tr ++ [aitOut])

/- The compiler is computable: `zero'` has 2 labels and `succ` 8, five blocks each. -/
#guard nblk .zero' == 10 && nblk .succ == 40

#guard (aitProg .zero' .zero').body.size == 193 && (aitProg .succ .zero').body.size == 1693

#guard (machProg .succ 0).WF

/- `zero'` conses `0` onto its input and `succ` adds one, run on `0` (about 2,000 steps) and
`1` (about 270,000: a pop costs about `128 ^ |stack|` steps). -/
#guard outOf (machProg .zero' 0) 10000 == some 0 && outOf (machProg .zero' 1) 400000 == some 0

#guard outOf (machProg .succ 0) 10000 == some 1 && outOf (machProg .succ 1) 400000 == some 2

end Codes

/-! ## Axioms -/

/-- info: 'Chaitin.U2.Universal.U2_turing_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms U2_turing_universal

/-- info: 'Chaitin.U2.Universal.U2_ait_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms U2_ait_universal

/-- info: 'Chaitin.U2.Universal.U2_turing_universal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms U2_turing_universal_iff

/-- info: 'Chaitin.U2.Universal.U2_ait_universal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms U2_ait_universal_iff

/-- info: 'Chaitin.U2.Universal.U2_K_invariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms U2_K_invariance

/-- info: 'Chaitin.U2.Universal.U2_acceptable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms U2_acceptable

end Chaitin.U2.Universal.Tests
