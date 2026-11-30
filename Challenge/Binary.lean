module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Basic.ENNReal.Real
public import Challenge.Theory

/-!
# Binary digits, for the challenge

A module of its own, as in the project (`Chaitin/Computability/Binary.lean`): the proof that
`2 : ℝ` is a numeral inside `binFloor` becomes an auxiliary theorem named after the first
definition of its module that needs it, so `binFloor` and `weight` cannot share a module. See
`Challenge.lean`.
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin

section

variable (x : ℝ≥0∞)

/-- `⌊2ⁿ x⌋` (`0` at `x = ⊤`). -/
noncomputable def binFloor (n : ℕ) : ℕ := ⌊x.toReal * 2 ^ n⌋₊

/-- Bit `n` of `x` (bit `0` is the coefficient of `1/2`). This is the binary expansion of `x`
only when `x < 1`. -/
noncomputable def binBit (n : ℕ) : Bool := decide (binFloor x (n + 1) % 2 = 1)

/-- The first `n` bits of `x`. -/
noncomputable def binPrefix (n : ℕ) : List Bool := prefixOf (binBit x) n

end

end Chaitin
