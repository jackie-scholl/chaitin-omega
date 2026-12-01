module

public import Challenge.Core
public import Challenge.Theory

/-!
A challenge that `ComparatorTest` expects the comparator to reject: the statement of
`Ω_U2_bounds_56` is the project's, but `Ω_U2` sums over the halting words that start with `1`.
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

/-- Not the project's `Ω_U2`. -/
noncomputable def Ω_U2 : ℝ≥0∞ := tailOf Halts [true]

theorem Ω_U2_bounds_56 :
    (4521910968408782 : ℝ≥0∞) / 2 ^ 56 ≤ Ω_U2 ∧ Ω_U2 ≤ 4521910968410092 / 2 ^ 56 := sorry

end Chaitin.U2
