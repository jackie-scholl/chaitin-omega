import Chaitin.U2.PotentialSound

/-!
# The 76-bit certificate for Ω_U2

In the non-default target `ChaitinDeep`, with the check for unreachable `%` and the potential
bound on open text.
-/

open scoped ENNReal

namespace Chaitin.U2

/-- Every word of at most 76 bits, with the check for unreachable `%` and the potential. Fixes 48
bits (45 significant): `0.000100000001000010100111011100001111101001011011`. -/
theorem omega2_bounds_76 :
    (4741567315610381705472 : ℝ≥0∞) / 2 ^ 76 ≤ Ω_U2 ∧ Ω_U2 ≤ 4741567315610473490621 / 2 ^ 76 :=
  omega2_bounds_pot 1000 76 4741567315610381705472 4741567315610473490621 (by native_decide)

/--
info: 'Chaitin.U2.omega2_bounds_76' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_76._native.native_decide.ax_1_1]
-/
#guard_msgs in #print axioms omega2_bounds_76

end Chaitin.U2
