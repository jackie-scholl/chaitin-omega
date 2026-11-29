import Chaitin.U.CharStep

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# The 52-bit certificate

In the non-default target `ChaitinUDeep`. Like 51 bits, it gains nothing over 49 bits and costs
more than 56 bits does.
-/

open scoped ENNReal

namespace Chaitin.U

/-- Every word of at most 52 bits. Still 32 bits. -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
theorem omega_bounds_52 :
    (35467981959704 : ℝ≥0∞) / 2 ^ 52 ≤ Ω ∧ Ω ≤ 4760431971736740915400 / (tailE * 2 ^ 52) :=
  omega_bounds_base 100 52 35467981959704 4760431971736740915400 (by native_decide)

end Chaitin.U
