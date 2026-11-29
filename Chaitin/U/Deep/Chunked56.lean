import Chaitin.U.Chunks.D56

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# The chunked 56-bit certificate

In the non-default target `ChaitinUDeep`, so that it checks the generated demo
`Chaitin.U.Chunks.D56` (8 slices, written by `omega u chunks 56 2 . 8`). It gives the interval of
`omega_bounds_56` in `Chaitin.U.Examples`.
-/

open scoped ENNReal

namespace Chaitin.U

example :
    (567487711359294 : ℝ≥0∞) / 2 ^ 56 ≤ Ω ∧
      Ω ≤ 76166911309161889361792 / (tailE * 2 ^ 56) :=
  Chunks.omega_bounds_56

end Chaitin.U
