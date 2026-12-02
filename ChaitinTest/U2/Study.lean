import Chaitin.U2.Study

/-!
# Tests of `omega u2-study`

`u2-study` values the jobs with `sJob`, which counts the events of the walk of `u2JobVal`. Its
weight slots (halt 2, undec 3, text upper 4 and lower 5, data lower 6 and upper 7) must give each
job's weights under `u2JobVal`, on the jobs of `refineUniform 36 4096 []`.
-/

namespace Chaitin.U2.StudyTests

open Chaitin.U2 Chaitin.U2.Study

/-- The weights that `sJob` counts for the job `j`, as `u2-study R` runs it. -/
def studyWeights (R : Nat) (j : Job) : Weights :=
  let env : Env := { fuel := 1000, E := u2Thresh R R, Ed := u2Thresh R 0, extra := 0, msample := 1 }
  let st := sJob env (freshJob j) (Array.replicate nStats 0)
  ⟨st[2]!, st[3]!, st[4]!, st[5]! + st[6]!, st[7]!⟩

#guard (u2Jobs (refineUniform 36 4096 []) 36).all fun j =>
  studyWeights 36 j == (u2JobVal 1000 (u2Thresh 36 36) (u2Thresh 36 0) j).weights

/- Summed, they give the bounds of `u2JobsFrom` on these jobs: the `hi` of `Ω_U2_bounds_36`, and a
`lo` one below its `4312430351`, since the bound inside `=` at a split leaf is not the sum of the
bounds at its children. -/
#guard
  let w := ((u2Jobs (refineUniform 36 4096 []) 36).map (studyWeights 36)).sum
  (w.lo potD, w.hi potD) == (4312430350, 4312430353)

-- The leaves inside `=` with a lower charge of 0 are in entry 1 of `dWhy`, the others in entry 6.
#guard (u2Jobs (refineUniform 36 4096 []) 36).all fun j =>
  let env : Env := { fuel := 1000, E := u2Thresh 36 36, Ed := u2Thresh 36 0, extra := 0, msample := 1 }
  let st := sJob env (freshJob j) (Array.replicate nStats 0)
  st[dWhy.base + 4 * 1 + 2]! == 0 && (st[dWhy.base + 4 * 6]! == 0 || st[dWhy.base + 4 * 6 + 2]! > 0)

-- `units` is exact past `2^64`, where a `Float` saturates.
#guard units 3 (2 ^ 70 * potD) == toString (3 * 2 ^ 70)
#guard units 1 (2 ^ 80 * potD) == "1208925819614629174706176"

end Chaitin.U2.StudyTests
