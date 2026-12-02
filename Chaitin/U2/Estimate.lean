module

public import Chaitin.U2.Run

/-!
# `omega u2-estimate-best` and the sampler it shares with `u2-compare`

`u2-estimate-best R [t] [td] [samples] [threads] [fuel]` estimates the cost and the result of the
chunked certificate of `u2-chunks-best R t td` from sampled runs. It and `u2-compare`
(`Chaitin.U2.Compare`) sample alike: they build a frontier as `u2-chunks-best` builds its own,
from a proxy that values every job a few text bits short (`proxyFrontier`), sort the jobs into up
to 8 strata of similar total weight (`Strata.of`), queue a seeded random sample of every stratum
(`Strata.queue`) and run it within a time budget (`runSample`). The estimators are stratified
totals with their variances (`stratumEst`). Untrusted: nothing here is a proof.
-/

@[expose] public section

namespace Chaitin.U2.Estimate

open Chaitin.Cli Chaitin.U2.Run

/-! ### The estimators -/

/-- An estimated total and its variance. -/
structure Est where
  /-- The estimated total. -/
  val : Float
  /-- Its variance. -/
  var : Float
  deriving Inhabited

instance : Add Est := ⟨fun a b => ⟨a.val + b.val, a.var + b.var⟩⟩

instance : Zero Est := ⟨⟨0, 0⟩⟩

/-- The sum of the floats. -/
def sumF (a : Array Float) : Float := a.foldl (· + ·) 0

/-- A stratum's total of `y` from a sample of `n` of its `N` jobs: `R·X + N·mean(y − R·x)` with
`R = Σy/Σx` when `ratio` (else 0) and `X` the stratum's total of `x`, and variance
`N²(1 − n/N)/n · s²(y − R·x)`. An empty sample uses `fallback` as `R` (or as the mean of `y`);
an empty or single sample counts as 100% uncertain. -/
def stratumEst (N : Nat) (X : Float) (ys xs : Array Float) (ratio : Bool) (fallback : Float) :
    Est :=
  let n := ys.size
  if n == 0 then
    let v := if ratio then fallback * X else fallback * N.toFloat
    ⟨v, v * v⟩
  else
    let sx := sumF xs
    let R := if ratio && sx > 0 then sumF ys / sx else 0
    let ds := (ys.zip xs).map fun (y, x) => y - R * x
    let md := sumF ds / n.toFloat
    let v := R * X + N.toFloat * md
    if n ≥ N then ⟨v, 0⟩
    else if n < 2 then ⟨v, v * v⟩
    else
      let s2 := ds.foldl (fun a d => a + (d - md) * (d - md)) 0 / (n - 1).toFloat
      ⟨v, N.toFloat * N.toFloat * (1 - n.toFloat / N.toFloat) * s2 / n.toFloat⟩

/-- A uniformly random permutation of `a` (Fisher–Yates), and the generator after it. -/
def shuffle (a : Array Nat) (g : StdGen) : Array Nat × StdGen := Id.run do
  let mut a := a
  let mut g := g
  for t in [0:a.size] do
    let i := a.size - 1 - t
    if i == 0 then break
    let (j, g') := randNat g 0 i
    a := a.swapIfInBounds i j
    g := g'
  return (a, g)

/-- `x` with `d` decimals and its sign. -/
def fmtS (x : Float) (d : Nat) : String := if x < 0 then "-" ++ fmtF (-x) d else fmtF x d

/-- `v / unit` with `d` decimals and its 95% interval, for the standard error `s`, each written by
`fmt` (`fmtF` writes the negative numbers as 0). -/
def fmtCI (v s : Float) (d : Nat) (unit : Float := 1) (fmt : Float → Nat → String := fmtS) :
    String :=
  s!"{fmt (v / unit) d} (95%: {fmt ((v - 1.96 * s) / unit) d} to {fmt ((v + 1.96 * s) / unit) d})"

/-! ### The sampler -/

/-- What `pool` evaluates to force a run's tally. -/
def forceRun (x : Tally) : Bool := x.halt + x.text == 0

/-- The frontier of a sampled estimate at depth `R`, built as `u2-chunks-best` builds its own
(`refineFrontier`, for the share 64 and without `refineUniform`): every new job is valued `shift`
text bits short, on its copy `freshJob`, under each of `vals` in turn, on `workers` threads
(`pool`), and `cost` gives its cost and payload from these runs (time in nanoseconds and tally).
Rounds start while fewer than 8 have run and at most `refine` ms have passed since `tStart`; a
round still going `drop` ms after `tStart` is dropped and sets `stragglers`, and the result is
`none` when that is the first round. -/
def proxyFrontier {α : Type} [Inhabited α] (R shift workers : Nat) (vals : Array (Job → Tally))
    (cost : Array (Nat × Tally) → Nat × α) (tStart refine drop : Nat)
    (stragglers : IO.Ref Bool) : IO (Option (List (List Nat) × Array Job × Array (Nat × α))) :=
  let k := vals.size
  let measure (todo : Array Job) : IO (Option (Array (Nat × α))) := do
    let items := todo.flatMap fun j => (Array.range k).map fun v => (j.dropBits shift, v)
    let (out, going) ← pool workers items (fun (j, v) => vals[v]! (freshJob j)) forceRun
      (tStart + refine) (tStart + drop)
    unless going.isEmpty do stragglers.set true
    let some xs := out.mapM id | return none
    return some ((Array.range todo.size).map fun i => cost (xs.extract (k * i) (k * i + k)))
  let more (round : Nat) : IO Bool := do return round < 8 && (← IO.monoMsNow) - tStart ≤ refine
  refineFrontier R 64 measure more fun _ _ _ => pure ()

/-- The jobs sorted by weight and cut into strata. -/
structure Strata where
  /-- The jobs, sorted by weight. -/
  order : Array Nat
  /-- The strata: ranges `(start, count)` of `order` of similar total weight. -/
  strata : Array (Nat × Nat)

/-- The jobs of the weights `w`, sorted by weight and cut into up to 8 strata of similar total
weight (`cutSlices`). -/
def Strata.of (w : Array Nat) : Strata :=
  let order := (Array.range w.size).qsort fun a b => w[a]! < w[b]!
  { order, strata := (cutSlices (order.map (w[·]!)) 8).filter (·.2 > 0) }

/-- A random sample of `alloc[h]` jobs of each stratum `h`, as `(stratum, job)`: each stratum
shuffled in turn (`shuffle`, from the generator `mkStdGen seed`), the first jobs taken, and queued
one per stratum in turn, the last stratum first. -/
def Strata.queue (s : Strata) (alloc : Array Nat) (seed : Nat) : Array (Nat × Nat) := Id.run do
  let mut g := mkStdGen seed
  let mut picks : Array (Array Nat) := #[]
  for (a, m) in s.strata do
    let (p, g') := shuffle (s.order.extract a (a + m)) g
    g := g'
    picks := picks.push (p.extract 0 alloc[picks.size]!)
  let mut queue : Array (Nat × Nat) := #[]
  for i in [0:alloc.foldl max 0] do
    for h in (List.range picks.size).reverse do
      if let some j := (picks[h]!)[i]? then queue := queue.push (h, j)
  return queue

/-- Run every job of `queue` under each of `vals` in turn, on its copy `freshJob`, on `workers`
threads (`pool`), starting none after `deadline` (ms) and waiting until `hard`: the run of the
entry `i` under `vals[v]` is the run `vals.size · i + v`. For each run its time in nanoseconds and
its tally, or `none`, and the runs still going at the end, with the nanoseconds they ran. -/
def runSample (workers : Nat) (jobs : Array Job) (vals : Array (Job → Tally))
    (queue : Array (Nat × Nat)) (deadline hard : Nat) :
    IO (Array (Option (Nat × Tally)) × Array (Nat × Nat)) := do
  let items := queue.flatMap fun (_, j) => (Array.range vals.size).map fun v => (j, v)
  let (out, going) ← pool workers items (fun (j, v) => vals[v]! (freshJob jobs[j]!)) forceRun
    deadline hard
  let now ← IO.monoNanosNow
  return (out, going.map fun (i, t0) => (i, now - t0))

/-! ### `u2-estimate-best` -/

/-- The proxy of `u2-estimate-best`: the frontier of `proxyFrontier` with every job's time and
tally under `jv` with `shift` fewer text bits, refined for at most 40 s from `tStart`; `none` when
the first round did not finish within 60 s. -/
def estimateFrontier (jv : Job → Tally) (R shift workers tStart : Nat)
    (stragglers : IO.Ref Bool) : IO (Option (List (List Nat) × Array Job × Array (Nat × Tally))) :=
  proxyFrontier R shift workers #[jv] (·[0]!) tStart 40000 60000 stragglers

/-- A sampled run of `u2-estimate-best`: its stratum, its job, its time in nanoseconds and its
tally (`0` for a run still going). -/
abbrev SampleRun := Nat × Nat × Nat × Tally

/-- The sample of `u2-estimate-best`. -/
structure Sample extends Strata where
  /-- The runs that finished. -/
  done : Array SampleRun
  /-- The runs still going at the end, at their elapsed time: a lower bound on their time. -/
  going : Array SampleRun

/-- Sort the jobs into strata by their proxy cost `px`, run a random sample (seeded) of about
`samples` jobs, equally many from every stratum, at the full depth within a time budget, and print
what was sampled. -/
def estimateSample (jv : Job → Tally) (jobs : Array Job) (px : Array (Nat × Tally))
    (samples workers tStart tProxy : Nat) : IO Sample := do
  let st := Strata.of (px.map (·.1))
  let quota := (samples + st.strata.size - 1) / max st.strata.size 1
  let queue := st.queue (st.strata.map fun _ => quota) 2026
  let elapsed := tProxy - tStart
  let budget := min 60000 (max 10000 (110000 - elapsed))
  let deadline := min (tProxy + budget) (tStart + 140000)
  let hard := min (deadline + 25000) (tStart + 165000)
  let (out, going) ← runSample workers jobs #[jv] queue deadline hard
  let tSample ← IO.monoMsNow
  let mut res : Array SampleRun := #[]
  for (h, j) in queue, o in out do
    if let some (ns, x) := o then res := res.push (h, j, ns, x)
  -- Runs still going: their elapsed time is a lower bound on their time; their tally is unknown.
  let censored : Array SampleRun := going.map fun (i, ns) =>
    let (h, j) := queue[i]!
    (h, j, ns, 0)
  let unfinished := censored.size
  let cut := res.size + censored.size < queue.size
  IO.println s!"sampled {res.size} of {queue.size} queued jobs (up to {quota} per stratum) on {workers} threads in {tSample - tProxy} ms; sampling budget {budget / 1000} s{if cut then ", which cut the sample short" else ""}"
  if unfinished > 0 then
    IO.println s!"  {unfinished} runs were still going at {(hard - tProxy) / 1000} s: they count at their elapsed time in the CPU time, which is then a lower bound, and not in the gap (biased low where they are)"
  return { st with done := res, going := censored }

/-- Print the estimates of `u2-estimate-best R` from the sample `smp`: the CPU and wall time, the
gap, `lo` and the bits fixed, scaled up from the sample to all jobs, and the times by stratum. -/
def estimateReport (R shift fuel threads workers : Nat) (jobs : Array Job)
    (px : Array (Nat × Tally)) (smp : Sample) : IO Unit := do
  let order := smp.order
  let strata := smp.strata
  let res := smp.done
  let censored := smp.going
  let unfinished := censored.size
  let scale := jobs.map fun j => 2 ^ (min j.bits shift)
  -- `lo` in units of `1 / potD`, rounded down once at the end, not once per job.
  let lo0S := (Array.range jobs.size).foldl (fun a i => a + scale[i]! * px[i]!.2.loS potD) 0
  let lo0 := lo0S / potD
  -- The quantities: full-depth `y` against the proxy `x`, per job.
  -- The width of the charges of the open text and the data leaves, in units of `1 / potD`.
  let wid (t : Tally) : Nat := t.text + t.dhi - t.dlo
  let potF := potD.toFloat
  let gapOf (t : Tally) : Float := t.undec.toFloat + (wid t).toFloat / potF
  let qs : Array (String × Bool × (Nat → Nat → Tally → Float) × (Nat → Float)) := #[
    ("time", true, fun _ ns _ => ns.toFloat, fun j => px[j]!.1.toFloat),
    ("lo", false, fun j _ t =>
      Float.ofInt ((t.loS potD : Int) - (scale[j]! * px[j]!.2.loS potD : Nat)) / potF, fun _ => 0),
    ("charges", true, fun _ _ t => (wid t).toFloat / potF,
      fun j => (scale[j]! * wid px[j]!.2).toFloat / potF),
    ("undec", true, fun _ _ t => t.undec.toFloat, fun j => (scale[j]! * px[j]!.2.undec).toFloat),
    ("gap", true, fun _ _ t => gapOf t, fun j => scale[j]!.toFloat * gapOf px[j]!.2)]
  let est (rs : Array SampleRun)
      (q : String × Bool × (Nat → Nat → Tally → Float) × (Nat → Float)) : Est := Id.run do
    let (_, ratio, fy, fx) := q
    let ys := rs.map fun (_, j, ns, t) => fy j ns t
    let xs := rs.map fun (_, j, _, _) => fx j
    let fb := if ratio then (if sumF xs > 0 then sumF ys / sumF xs else 0)
      else if rs.isEmpty then 0 else sumF ys / rs.size.toFloat
    let mut e : Est := 0
    for h in [0:strata.size] do
      let (a, m) := strata[h]!
      let X := sumF ((order.extract a (a + m)).map fx)
      let sel := (Array.range rs.size).filter fun i => rs[i]!.1 == h
      e := e + stratumEst m X (sel.map (ys[·]!)) (sel.map (xs[·]!)) ratio fb
    return e
  let es := #[est (res ++ censored) qs[0]!] ++ (qs.extract 1 qs.size).map (est res)
  let ci (e : Est) (unit : Float) (d : Nat) : String := fmtCI e.val e.var.sqrt d unit (fmtF · ·)
  let cpu := es[0]!
  let cpuS := cpu.val / 1e9
  let maxJob := (res ++ censored).foldl (fun m (_, _, ns, _) => max m ns) 0
  let wall := max (cpuS / threads.toFloat) (maxJob.toFloat / 1e9)
  IO.println s!"estimated CPU time: {if unfinished > 0 then "at least " else ""}{ci cpu 1e9 1} s, summed over the jobs as timed on {workers} threads"
  IO.println s!"estimated wall time on {threads} threads: {if unfinished > 0 then "at least " else ""}{fmtF wall 2} s (CPU / threads with perfect balance, or the largest sampled job, {fmtF (maxJob.toFloat / 1e9) 2} s, if longer)"
  let gap := es[4]!
  IO.println s!"estimated gap: {ci gap 1 0} / 2^{R}"
  IO.println s!"  open text and data leaves {fmtF es[2]!.val 0}, undecided after {fuel} steps {fmtF es[3]!.val 0}"
  let loEst := (lo0S + (max (0 : Float) (es[1]!.val * potF)).round.toUInt64.toNat) / potD
  IO.println s!"lo: at least {lo0} / 2^{R} (exact: the lower bound at {R - shift} text bits, scaled), estimated {loEst} ± {fmtF (1.96 * es[1]!.var.sqrt) 0} (95%)"
  let bitsAt (gp : Float) : Nat := R - (if gp ≤ 1 then 0 else gp.log2.ceil.toUInt64.toNat)
  let sg := 1.96 * gap.var.sqrt
  let b := bitsAt gap.val
  IO.println s!"estimated bits fixed: about {b} ({b - 3} significant), from n − ⌈log2 gap⌉ (one fewer when a carry crosses the interval); {bitsAt (gap.val + sg)} to {bitsAt (max 1 (gap.val - sg))} over the gap's interval"
  let hiEst := loEst + gap.val.round.toUInt64.toNat
  let sb := sharedBits R loEst hiEst
  IO.println s!"  the estimated interval [lo, lo + gap] shares {sb} leading bits (indicative, since lo is sampled too): 0.{binString loEst (2 ^ R) sb}"
  IO.println "sampled time per job at full depth, by stratum (jobs sorted by proxy cost):"
  for h in [0:strata.size] do
    let (a, m) := strata[h]!
    let pxs := (order.extract a (a + m)).map (px[·]!.1)
    let ts := (res.filter (·.1 == h)).map (·.2.2.1)
    let mean := if ts.isEmpty then 0 else ts.foldl (· + ·) 0 / ts.size
    let ms (x : Nat) := fmtF (x.toFloat / 1e6) 3
    let cs := (censored.filter (·.1 == h)).map (·.2.2.1)
    let still := if cs.isEmpty then "" else s!"; {cs.size} still going after {ms (cs.foldl min cs[0]!)} ms or more"
    IO.println s!"  {h}: {m} jobs, proxy {ms (pxs.foldl min pxs[0]!)}–{ms (pxs.foldl max 0)} ms; sampled {ts.size}, mean {ms mean} ms, max {ms (ts.foldl max 0)} ms{still}"
  IO.println s!"a full certificate (lake build of its slices, each computed once): about {fmtF wall 0} s on {threads} threads, which {if wall < 180 then "looks like it fits" else "does not fit"} in 3 minutes; one thread at most about {fmtF cpuS 0} s (a thread running alone is faster than one of {workers}); slices of about a minute: {max 1 (cpuS / sliceSecs).ceil.toUInt64.toNat}"

/-- `u2-estimate-best`: estimate the cost and the result of the chunked certificate of
`u2-chunks-best R t td` (the job value `u2JobVal`, a `Tally` in units of `2^{-R}` and
`2^{-R} / potD`) without running it: build a frontier and time and tally every job with `shift`
fewer text bits (`estimateFrontier`), stratify the jobs by that time and run a random sample from
every stratum at the full depth (`estimateSample`), and scale the sampled times and tallies up to
all jobs (`estimateReport`). Every phase stops starting runs at its deadline, and the command stops
waiting for runs within 3 minutes: it exits with 1 when a run was still going at the end.
Untrusted: nothing here is a proof. -/
def u2EstimateBest (R t td samples threads fuel : Nat) : IO UInt32 := do
  let jv := u2JobVal fuel (u2Thresh R t) (u2Thresh R td)
  let hw ← hwThreads
  let threads := if threads == 0 then hw else threads
  let shift := max (min 8 R) (R - 68)
  let tStart ← IO.monoMsNow
  let workers := hw
  IO.println s!"u2-estimate-best R {R} t {t} td {td} fuel {fuel}: an untrusted estimate from sampled runs, not a proof"
  let stragglers ← IO.mkRef false
  let some (splits, jobs, px) ← estimateFrontier jv R shift workers tStart stragglers
    | IO.eprintln s!"the first {shift}-bit proxy round did not finish within 60 s: depth {R} is too deep to estimate"
      IO.Process.exit 1
  let tProxy ← IO.monoMsNow
  let pxTotal := px.foldl (· + ·.1) 0
  IO.println s!"frontier: {jobs.size} jobs ({splits.length} split prefixes); every job run with {shift} fewer text bits: {pxTotal / 1000000} ms CPU, {tProxy - tStart} ms wall with the refinement"
  if ← stragglers.get then
    IO.println "  the last refinement round did not finish in time and was dropped"
  (← IO.getStdout).flush
  let smp ← estimateSample jv jobs px samples workers tStart tProxy
  estimateReport R shift fuel threads workers jobs px smp
  IO.println s!"done in {(← IO.monoMsNow) - tStart} ms"
  (← IO.getStdout).flush
  if smp.going.size > 0 then
    IO.eprintln s!"cut short: {smp.going.size} sampled runs did not finish"
    IO.Process.exit 1
  -- Proxy runs of a dropped round may still be going; exiting stops them.
  if ← stragglers.get then IO.Process.exit 0
  return 0

/-- The command of this module. -/
def commands : List Command := [
  { names := ["u2-estimate-best"]
    params := [req "R", opt "t" "R", opt "td" "0", opt "samples" "256", opt "threads" "0",
      opt "fuel" "1000"]
    help := "estimate the cost and gap of u2-chunks-best R t td (untrusted, within 3 minutes)"
    run := fun a => u2EstimateBest (a.nat 0) (a.nat 1) (a.nat 2) (a.nat 3) (a.nat 4) (a.nat 5) }]

end Chaitin.U2.Estimate
