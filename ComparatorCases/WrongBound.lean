module

public import Challenge.Core
public import Challenge.Theory

/-!
A challenge that `ComparatorTest` expects the comparator to reject: `Ω_U2_bounds_56` with a lower
bound one unit above the one the project proves.
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

/-- As in `Challenge.lean`. -/
noncomputable def Ω_U2 : ℝ≥0∞ := tailOf Halts []

theorem Ω_U2_bounds_56 :
    (4521910968407823 : ℝ≥0∞) / 2 ^ 56 ≤ Ω_U2 ∧ Ω_U2 ≤ 4521910968410092 / 2 ^ 56 := sorry

end Chaitin.U2
