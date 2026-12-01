import Chaitin.U2.Gap

/-!
# Tests of `omega u2-gap`

On the jobs of the uniform frontier `refineUniform 36 4096 []`, the observer walk of `u2-gap`
gives each job's tally under `u2JobVal`, the widths of its leaves sum to `hiS − loS` of that
tally (none has `hi < lo`), and summed they give the bounds of `Ω_U2_bounds_36`.
-/

namespace Chaitin.U2.GapTests

open Chaitin.U2 Chaitin.U2.Gap

/-- The walks of the jobs of `refineUniform 36 4096 []`. -/
def gaps : List (Job × JobGap) :=
  (u2Jobs (refineUniform 36 4096 []) 36).map fun j => (j, gapJob 36 36 0 1000 30 false j)

#guard gaps.all fun (j, g) => g.tally == u2JobVal 1000 (u2Thresh 36 36) (u2Thresh 36 0) j

#guard gaps.all fun (_, g) =>
  g.neg == 0 && g.byKind.foldl (· + ·.2) 0 == g.tally.hiS potD - g.tally.loS potD

/- Every leaf but open text lies below a complete program, so the programs' widths by text length
add up to the widths of those kinds. -/
#guard gaps.all fun (_, g) =>
  g.progsByLen.foldl (· + ·.2) 0 == (g.byKind.extract 1).foldl (· + ·.2) 0

#guard
  let t := (gaps.map (·.2.tally)).sum
  (t.lo potD, t.hi potD) == (4312430349, 4312430353)

end Chaitin.U2.GapTests
