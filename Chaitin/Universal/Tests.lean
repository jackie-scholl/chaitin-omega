import Chaitin.Universal.Asm

/-!
# Tests for the universality construction

Rendered texts are checked against hand-written strings, and `decode` must read each one back.
-/

namespace Chaitin.Universal.Tests

open Chaitin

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

/-- info: 'Chaitin.decode_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decode_render

/-! ## The assembler -/

open Asm in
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

open Asm in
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

end Chaitin.Universal.Tests
