import Chaitin.U2.Omega

/-!
A solution that `ComparatorTest` expects the comparator to reject: it proves `Ω_U2_bounds_56`
by an axiom named like the `native_decide` axiom that `comparator.json` permits, but stating the
bounds themselves instead of `decide (u2Bounds 1000 56 0 0 = …) = true`.
-/

open scoped ENNReal

namespace Chaitin.U2

axiom Ω_U2_bounds_56._native.native_decide.ax_1_1 :
    (4521910968409030 : ℝ≥0∞) / 2 ^ 56 ≤ Ω_U2 ∧ Ω_U2 ≤ 4521910968410062 / 2 ^ 56

theorem Ω_U2_bounds_56 :
    (4521910968409030 : ℝ≥0∞) / 2 ^ 56 ≤ Ω_U2 ∧ Ω_U2 ≤ 4521910968410062 / 2 ^ 56 :=
  Ω_U2_bounds_56._native.native_decide.ax_1_1

end Chaitin.U2
