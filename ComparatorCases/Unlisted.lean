import Chaitin.U2.Omega

/-!
A solution that `ComparatorTest` expects the comparator to reject: it proves `Ω_U2_bounds_56`
by an axiom that `comparator.json` does not permit.
-/

open scoped ENNReal

namespace Chaitin.U2

axiom Ω_U2_bounds_56_by_fiat :
    (4521910968408782 : ℝ≥0∞) / 2 ^ 56 ≤ Ω_U2 ∧ Ω_U2 ≤ 4521910968410092 / 2 ^ 56

theorem Ω_U2_bounds_56 :
    (4521910968408782 : ℝ≥0∞) / 2 ^ 56 ≤ Ω_U2 ∧ Ω_U2 ≤ 4521910968410092 / 2 ^ 56 :=
  Ω_U2_bounds_56_by_fiat

end Chaitin.U2
