import Chaitin.U2.Gap

/-!
# Tests of `omega u2-gap`

On the jobs of the uniform frontier `refineUniform 36 4096 []`, the observer walk of `u2-gap`
gives each job's tally under `u2JobVal`, the widths of its leaves sum to `hiS − loS` of that
tally (none has `hi < lo`), and summed they give the bounds of `u2JobsFrom` on these jobs (as
`ChaitinTest/U2/Study.lean`). The columns of
its TSV and the view of the data leaves by width per weight are checked on the same jobs.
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
  (t.lo potD, t.hi potD) == (4312430350, 4312430352)

/- The TSV keeps its first 7 columns, so that old scripts still parse it, and every line has a
field per column. -/
#guard (tsvHeader.splitOn "\t").take 7 == ["kind", "width", "lo", "hi", "bits_left", "data", "text"]

/-- The leaves of the jobs of `refineUniform 36 4096 []`. -/
def recs : Array Rec :=
  ((u2Jobs (refineUniform 36 4096 []) 36).toArray.flatMap fun j =>
    (jobAcc 36 36 0 1000 (freshJob j)).recs)

#guard !recs.isEmpty && recs.all fun r =>
  (r.tsv.splitOn "\t").length == (tsvHeader.splitOn "\t").length

-- Every charge is its weight `2^bits` times its charge per unit, which lies in `[0, potD]`.
#guard recs.all fun r =>
  let (l, h) := r.perUnit
  r.lo == 2 ^ r.bits * l && r.hi == 2 ^ r.bits * h && l ≤ h && h ≤ potD

-- Open text stops at the threshold with 4 bits left or more, else at the depth.
#guard recs.all fun r => r.kind != .text || r.stop == if r.bits ≥ 4 then "threshold" else "depth"

-- The data leaves widest for their weight come first.
#guard gaps.all fun (_, g) =>
  g.topRel.all (·.isData) && (List.range (g.topRel.size - 1)).all fun i =>
    !g.topRel[i + 1]!.relGt g.topRel[i]!

end Chaitin.U2.GapTests
