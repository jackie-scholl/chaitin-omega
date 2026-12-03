import Chaitin.U2.Gap

/-!
# Tests of `omega u2-gap`

On the jobs of the uniform frontier `refineUniform 36 4096 []`, the observer walk of `u2-gap`
gives each job's tally under `u2JobVal`, the widths of its leaves sum to `hiS − loS` of that
tally (none has `hi < lo`), and summed they give the bounds of `u2JobsFrom` on these jobs (as
`ChaitinTest/U2/Study.lean`). The columns of
its TSV, the view of the data leaves by width per weight and their diagnosis are checked on the
same jobs, and the causes of the diagnosis on small programs.
-/

namespace Chaitin.U2.GapTests

open Chaitin.U2 Chaitin.U2.Gap

/-- The walks of the jobs of `refineUniform 36 4096 []`. -/
def gaps : List (Job × JobGap) :=
  (u2Jobs (refineUniform 36 4096 []) 36).map fun j => (j, gapJob 36 36 0 1000 30 false false 0 j)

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
    (diagRecs j.depth false 0 (jobAcc 36 36 0 1000 (freshJob j)).recs).1)

/- Every data leaf, and only a data leaf, has a diagnosis: its charge is the leaf's charge per
unit, its bound is `dataBound`. The data leaves here are readers such as `!a=a,b,a%`, charged
`[potD − 1, potD]` with `sureGate 36` false; at a depth where the gate holds, `sureCheck` holds. -/
#guard (recs.filter (·.isData)).size == 9 && recs.all fun r =>
  match r.site, r.diag with
  | some (P, c), some d =>
    r.isData && d.charge == r.perUnit && d.bound == dataBound P dbDefault c.pc c.regs &&
      d.cause == .sureGated && (u2Diagnose 200 false 0 P c).sure == .held
  | none, none => !r.isData
  | _, _ => false

-- The groups of each job hold the width of its data leaves.
#guard gaps.all fun (_, g) =>
  g.groups.foldl (· + ·.2.width) 0 ==
    g.byKind[Kind.zero.idx]!.2 + g.byKind[Kind.cut.idx]!.2 + g.byKind[Kind.run.idx]!.2

/-- The diagnosis at label 0 with registers `regs` of the program `body`, at depth 36, probed
and sampled 200 times. -/
def diag (body : Array Instr) (regs : Array Nat) : Diag :=
  u2Diagnose 36 true 200 ⟨body, regs.size⟩ ⟨0, regs, []⟩

/- The sampled readers of the depth-36 run: every run halts, while the charge stops one unit
short of `potD`, so the verdict is `sure`; with every column, the TSV line still has a field per
column. -/
#guard recs.all fun r =>
  match r.site with
  | some (P, c) =>
    let d := u2Diagnose 36 false 200 P c
    d.verdict == .sure && d.sample.map (·.halts) == some 200 &&
      ((({ r with diag := some d } : Rec).tsv).splitOn "\t").length == (tsvHeader.splitOn "\t").length
  | none => true

-- Not sampled: no verdict.
#guard (u2Diagnose 36 false 0 ⟨#[.halt], 0⟩ ⟨0, #[], []⟩).verdict == .none

-- `&b,5 =a,a,b %`: the jump goes to the label 5, past the program.
#guard
  let d := diag #[.set 1 (.const 5), .eq 0 (.reg 0) 1, .halt] #[0, 0]
  d.cause == .failLabel && d.failLabel == 1 && d.charge == (0, 0) && d.verdict == .inside &&
    d.sample.map (·.fatal) == some 200

-- `&b,100 =a,a,b %`: the label is known only as `≥ 64`, the cap; at the probes' caps it is exact.
#guard
  let d := diag #[.set 1 (.const 100), .eq 0 (.reg 0) 1, .halt] #[0, 0]
  d.cause == .failGe && d.failGe == 1 && d.probes.length == 2

/- `!c +a,c +b,a =c,c,d %` with `d = 0`: the two counters make more configurations than the budget,
and no `%` is reachable, so only the unknown nodes keep the upper bound up. -/
#guard
  let d := diag #[.read 2, .add 0 (.reg 2), .add 1 (.reg 0), .eq 2 (.reg 2) 3, .halt] #[0, 0, 0, 0]
  d.cause == .budget && d.unknown > 0 && d.nodes == deadBudget && d.charge == (0, potD) &&
    d.verdict == .dead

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
