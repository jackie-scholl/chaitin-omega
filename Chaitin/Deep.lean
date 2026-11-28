import Chaitin.Deciders
import Chaitin.Tail

/-!
# Deeper certificates

Not part of the default build: `lake build ChaitinDeep`. At 56 bits the explorer takes about 26 s
natively and the certificate about 47 s, over the budget of the default build.
-/

open scoped ENNReal

namespace Chaitin

/-- Every word of at most 56 bits (8 characters). The interval fixes the first 37 bits of `Ω`:
`0.0000001000000100001000001000011101110`. -/
theorem omega_bounds_56 :
    (567487711359294 : ℝ≥0∞) / 2 ^ 56 ≤ Ω ∧
      Ω ≤ 76166911309161889361792 / (tailE * 2 ^ 56) :=
  omega_bounds (.base 100) 56 567487711359294 76166911309161889361792 (by native_decide)

end Chaitin
