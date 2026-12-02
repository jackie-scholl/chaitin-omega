import Chaitin.U2.Estimate

/-!
# Tests of `omega u2-estimate-best`

The estimators of `Chaitin.U2.Estimate` are exact on a full sample: a stratum sampled whole has
its total and no variance. At depth 32, where every job runs quickly, the estimate of
`u2-estimate-best 32` with a sample larger than its frontier samples every job, and then its `lo`
is that of `omega u2-run 32`, `269526896 / 2^32` (the bounds of
`ChaitinTest.Chunks.Ω_U2_bounds_B32T32D0` are `269526896 / 2^32` and `269526898 / 2^32`), with no
spread. Its gap, `(hiS - loS) / potD` before the endpoints are rounded outward, is the `1` below
the `2` of the bounds. This runs the phases of `u2EstimateBest` one by one, without its exits,
and with a deterministic proxy: `estimateFrontier` costs a job by its time, so its frontier, the
strata and the float sums over them depend on the machine's load, while this one costs a job by
the nodes it visits and runs its 8 rounds without a deadline.
-/

namespace Chaitin.U2.EstimateTests

open Chaitin.Cli Chaitin.U2.Estimate Chaitin.U2.Run

/-! ### The estimators -/

-- A stratum sampled whole: the total, with no variance, with or without the ratio.
#guard
  let e := stratumEst 3 6 #[2, 4, 6] #[1, 2, 3] true 0
  (e.val, e.var) == (12, 0)
#guard
  let e := stratumEst 3 0 #[2, 4, 6] #[0, 0, 0] false 0
  (e.val, e.var) == (12, 0)
-- Half of a stratum with `y = 2x`: the ratio estimate is exact, with no spread.
#guard
  let e := stratumEst 4 10 #[2, 4] #[1, 2] true 0
  (e.val, e.var) == (20, 0)
-- An empty or single sample counts as 100% uncertain.
#guard
  let e := stratumEst 4 10 #[] #[] true 3
  (e.val, e.var) == (30, 900)
#guard
  let e := stratumEst 4 0 #[5] #[0] false 0
  (e.val, e.var) == (20, 400)

-- `shuffle` permutes, and is seeded.
#guard
  let (a, _) := shuffle (Array.range 50) (mkStdGen 2026)
  a.qsort (· < ·) == Array.range 50 && a != Array.range 50 &&
    a == (shuffle (Array.range 50) (mkStdGen 2026)).1

/-! ### `u2-estimate-best 32` with every job sampled -/

/-- The output of the phases of `u2EstimateBest 32 32 0 1000 samples` on 4 threads on the frontier of the
node-count proxy, or an error when a phase was cut short. -/
def estimate32 (samples : Nat) : IO String := do
  let jv := u2JobVal 1000 (u2Thresh 32 32) (u2Thresh 32 0)
  let tStart ← IO.monoMsNow
  let stragglers ← IO.mkRef false
  let nodes (xs : Array (Nat × Tally)) : Nat × Tally :=
    let x := xs[0]!.2
    (x.tnodes + x.dnodes, x)
  let some (_, jobs, px) ← proxyFrontier 32 8 4 #[jv] nodes tStart 1000000000 1000000000 stragglers
    | throw (IO.userError "the proxy round did not finish")
  if ← stragglers.get then throw (IO.userError "a refinement round was cut short")
  let tProxy ← IO.monoMsNow
  let (out, smp) ← IO.FS.withIsolatedStreams do
    let smp ← estimateSample jv jobs px samples 4 tStart tProxy
    estimateReport 32 8 1000 4 jobs px smp
    return smp
  unless smp.going.isEmpty && smp.done.size == jobs.size do
    throw (IO.userError s!"sampled {smp.done.size} of {jobs.size} jobs, {smp.going.size} going")
  let total := smp.done.foldl (fun (s : Tally) (_, _, _, t) => s + t) 0
  unless (total.lo potD, total.hi potD) == (269526896, 269526898) do
    throw (IO.userError s!"the sampled jobs give {total.lo potD} and {total.hi potD}")
  return out

/-- The lines of the estimate of `lo` and of the gap. -/
def estimateLines (out : String) : List String :=
  (out.splitOn "\n").filter fun l => l.startsWith "lo: " || l.startsWith "estimated gap: "

/--
info: ["estimated gap: 1 (95%: 1 to 1) / 2^32",
  "lo: at least 269526891 / 2^32 (exact: the lower bound at 24 text bits, scaled), estimated 269526896 ± 0 (95%)"]
-/
#guard_msgs in
#eval return estimateLines (← estimate32 1000000)

end Chaitin.U2.EstimateTests
