import Chaitin.U.CharStep

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# The 63-bit certificate

In the non-default target `ChaitinUDeep` (`lake build ChaitinUDeep`), one module per certificate
so that Lake checks them in parallel.
-/

open scoped ENNReal

namespace Chaitin.U

/-- Every word of at most 63 bits (9 characters). The interval fixes the first 41 bits of `Ω`:
`0.00000010000001000010000010000111011100110`. -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
theorem omega_bounds_63 :
    (72638427054198582 : ℝ≥0∞) / 2 ^ 63 ≤ Ω ∧
      Ω ≤ 9749364644954594548334720 / (tailE * 2 ^ 63) :=
  omega_bounds_base 100 63 72638427054198582 9749364644954594548334720 (by native_decide)

end Chaitin.U
