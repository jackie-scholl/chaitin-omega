import Chaitin.U2.Study

/-!
# Tests of `omega u2-study`

`u2-study` values the jobs with `sJob`, which counts the events of the walk of `u2JobVal`. Its
weights `Stats.w` must be each job's weights under `u2JobVal`, on the jobs of
`refineUniform 36 4096 []`.
-/

namespace Chaitin.U2.StudyTests

open Chaitin.U2 Chaitin.U2.Study

/-- The weights that `sJob` counts for the job `j`, as `u2-study R` runs it. -/
def studyWeights (R : Nat) (j : Job) : Weights :=
  let env : Env := { R, fuel := 1000, E := u2Thresh R R, Ed := u2Thresh R 0, extra := 0, msample := 1 }
  (sJob env (freshJob j) {}).w

#guard (u2Jobs (refineUniform 36 4096 []) 36).all fun j =>
  studyWeights 36 j == (u2JobVal 1000 (u2Thresh 36 36) (u2Thresh 36 0) j).weights

/- Summed, they give the bounds of `u2JobsFrom` on these jobs, each one below those of
`Ω_U2_bounds_36`, `4312430351` and `4312430353`, which walks every word: `lo` since the bound
inside `=` at a split leaf is not the sum of the bounds at its children. -/
#guard
  let w := ((u2Jobs (refineUniform 36 4096 []) 36).map (studyWeights 36)).sum
  (w.lo potD, w.hi potD) == (4312430350, 4312430352)

-- The leaves inside `=` with a lower charge of 0 are in entry 1 of `Stats.why`, the others in
-- entry 6.
#guard (u2Jobs (refineUniform 36 4096 []) 36).all fun j =>
  let env : Env := { R := 36, fuel := 1000, E := u2Thresh 36 36, Ed := u2Thresh 36 0, extra := 0, msample := 1 }
  let st := sJob env (freshJob j) {}
  st.why[1]!.lo == 0 && (st.why[6]!.leaves == 0 || st.why[6]!.lo > 0)

-- `units` is exact past `2^64`, where a `Float` saturates.
#guard units 3 (2 ^ 70 * potD) == toString (3 * 2 ^ 70)
#guard units 1 (2 ^ 80 * potD) == "1208925819614629174706176"

end Chaitin.U2.StudyTests
