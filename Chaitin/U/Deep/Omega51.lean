import Chaitin.U.CharStep

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# The 51-bit certificate

In the non-default target `ChaitinUDeep`. It gains nothing over 49 bits: inside a character the
potential already sums over the characters it can become. Below the last character boundary the
explorer reads bit by bit, through the partial characters, so this costs more than 56 bits does.
-/

open scoped ENNReal

namespace Chaitin.U

/-- Every word of at most 51 bits. Still the 32 bits of depth 49. -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
theorem omega_bounds_51 :
    (17733990979832 : ℝ≥0∞) / 2 ^ 51 ≤ Ω ∧ Ω ≤ 2380215985868370457700 / (tailE * 2 ^ 51) :=
  omega_bounds_base 100 51 17733990979832 2380215985868370457700 (by native_decide)

end Chaitin.U
