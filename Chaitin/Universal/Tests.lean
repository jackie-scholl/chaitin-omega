import Chaitin.Universal.Render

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

end Chaitin.Universal.Tests
