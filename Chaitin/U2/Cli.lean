module

public import Chaitin.U2.Count
public import Chaitin.U2.Paper
public import Chaitin.U2.Run
public import Chaitin.U2.HaltFrac
public import Chaitin.U2.ChunkGen
public import Chaitin.U2.Estimate
public import Chaitin.U2.Gap

/-!
The commands of `omega` (`Main.lean`), on the machine U2: the table `commands`, to which
`Main.lean` adds those of `Chaitin.U2.Compare` and `Chaitin.U2.Study`. `omega help` lists them all
with their arguments.

* `u2-table [maxBits] [fuel]` prints the exact halting counts of U2
  (`Chaitin.U2.countU2`, proved by `countU2_halts` and `countU2_exactBelow`) next to Table 2 of
  Calude & Dinneen (2007) (`Chaitin.U2.u2Paper`), and the binary digits of the partial sums `Ω^k_{U2}`.
* `u2-best R [t] [td] [fuel]` prints the bounds of the combined
  explorer (`Chaitin.U2.u2Tally`, `Ω_U2_bounds`) with depth at most `R`: a text prefix
  stops when its open mass is below `2^{-t}`, a data prefix when it is below `2^{-td}`.
* `u2-run R [t] [td] [fuel] [slices] [--cache DIR] [--seconds S]` runs the proved bounds function
  `u2RunSliced` on the frontier and slices of `u2-chunks-best`, with its jobs evaluated in parallel
  (`Ω_U2_bounds_jobs` and `u2RunSliced_eq` in `Chaitin.U2.ParRun`), keeping the plan and each
  finished slice in a cache (`Chaitin.U2.Run`), and with a budget stops early to resume later.
* `u2-chunks-best R t td root [slices] [fuel] [module]` writes a chunked certificate for the job
  value `u2JobVal` (`Chaitin.U2.ChunkGen`) without computing it, for `lake build` to compute
  once (`Chaitin.U2.SliceCmd`), and `u2-estimate-best R [t] [td] [samples]
  [threads] [fuel]` estimates its cost and result from sampled runs (untrusted).
* `u2-hfrac L extra` (`Chaitin.U2.HaltFrac`, untrusted) measures the halting mass below the
  complete texts of each length.
* `u2-gap R [t] [td] [top] [file] [--slices k] [--cache DIR]` (`Chaitin.U2.Gap`, untrusted)
  lists the leaves of the jobs of `u2-run R t td` that make up its gap.
* `u2-compare R A B …` (`Chaitin.U2.Compare`, untrusted) compares two configurations of the job
  value on a random sample of the jobs at depth `R`.
* `u2-study R …` and `u2-study-time R …` (`Chaitin.U2.Study`, untrusted) split the gap, the checks
  and the times of the jobs of `u2-run R` by kind.
-/

@[expose] public section

namespace Chaitin.U2.Cli

open Chaitin.Cli Chaitin.U2.ChunkGen Chaitin.U2.Estimate Chaitin.U2.Run

/-! ### `u2-table` -/

/-- Prints the halting counts of U2 per length up to `maxLen` bits next to Table 2, and the
partial sums `Ω^k_U2` in binary. -/
def u2Table (maxLen fuel : Nat) : IO Unit := do
  let r := countU2 maxLen fuel
  IO.println s!"bits  halting  Table2  unknown(fuel {fuel})  Ω^k_U2"
  let mut total := 1
  for k in [1:maxLen + 1] do
    total := 2 * total + r.halts[k]!
    let p := u2Paper.getD k 0
    let mark := if k ≤ 61 && p != r.halts[k]! then "  MISMATCH" else ""
    IO.println s!"{k}  {r.halts[k]!}  {p}  {r.unknown[k]!}  0.{(Nat.toDigits 2 total).drop 1 |> String.ofList}{mark}"
  IO.println s!"every count below {r.exactBelow} bits is exact"
  IO.println s!"most `=` executions in a halting run: {r.maxEqs} ({r.maxEqsWord})"
  unless r.long.isEmpty do
    IO.println s!"halting words with more than {longEqs} `=` executions: {r.long}"
  unless r.samples.isEmpty do
    IO.println s!"undecided samples: {r.samples}"

/-! ### `u2-best` and `u2-run` -/

/-- The bounds of a combined tally in units of `2^{-R}`, its gap, nodes and precision. -/
def printTally (R fuel : Nat) (x : Tally) (ms : Nat) : IO Unit := do
  let lo := x.lo potD
  let hi := x.hi potD
  IO.println s!"{lo} / 2^{R} ≤ Ω_U2 ≤ {hi} / 2^{R}   ({ms} ms)"
  let up (n : Nat) := (n + potD - 1) / potD
  IO.println s!"  gap {hi - lo} / 2^{R}: open text and data leaves {up (x.text + x.dhi - x.dlo)} (open text above {up x.text}), undecided after {fuel} steps {x.undec}"
  IO.println s!"  nodes: text {x.tnodes}, data {x.dnodes}"
  IO.println (sharedLine R lo hi)

/-- Prints the bounds of the combined explorer `u2Tally` at depth `R`. -/
def u2BestCmd (R t td fuel : Nat) : IO Unit := do
  let (x, ms) ← timed (·.halt == 0) fun _ => u2Tally fuel R (u2Thresh R t) (u2Thresh R td)
  printTally R fuel x ms

/-- The proved program, run: `u2RunSliced` on the frontier `u2ChunkSplits fuel R t td share` and
the cut into slices of `u2-chunks-best R t td` with `slices` (`obtainPlan`), each slice valued by
`u2SliceValue` with its jobs in parallel (`runSlices`). `u2RunSliced_eq` proves its weights those of
`u2JobsFrom … 0`, so that `Ω_U2_bounds_jobs` (or `Ω_U2_bounds_sliced`) proves that its `lo` and
`hi` bound `Ω_U2` when the plan and every slice are computed here. With the cache `cache` (a
directory, or `none`) it keeps the plan and each finished slice and reads the ones kept before, so
that an interrupted run resumes; what it reads is untrusted, and the output says so. With a budget
`seconds` (or `none`), it starts no slice after that many seconds, except one, and then exits with
2: a rerun resumes. -/
def u2RunCmd (R t td fuel slices : Nat) (cache seconds : String) : IO UInt32 := do
  let m : ChunkCert := ⟨"", fuel, R, t, td, slices⟩
  let t0 ← IO.monoMsNow
  let budget ← if seconds == "none" then pure none else
    match seconds.toNat? with
    | some s => pure (some (t0 + 1000 * s))
    | none => throw (IO.userError s!"--seconds takes a number of seconds or `none`, not {seconds}")
  let c ← openCache cache
  if budget.isSome && c.isNone then throw (IO.userError "--seconds needs a cache to resume from")
  let (some p, planCached) ← obtainPlan m c false | throw (IO.userError "no frontier")
  let dir := (c.map (·.dir.toString)).getD ""
  IO.println s!"{p.costs.size} jobs in {p.cuts.size} slices{if planCached then s!" (the plan from the cache {dir})" else ""}"
  (← IO.getStdout).flush
  let (e, cached, _) ← runSlices m c p true budget
  let x ← match e with
    | .done x => pure x
    | .stopped done total =>
      IO.println s!"stopped after the budget of {seconds} s: {done} of {total} slices done and in the cache {dir}; rerun to resume"
      return 2
  printTally R fuel x ((← IO.monoMsNow) - t0)
  let call := s!"u2JobsFrom {fuel} (u2Thresh {R} {t}) (u2Thresh {R} {td}) {R} (u2ChunkSplits {fuel} {R} {t} {td} {p.share}) 0"
  if cached == 0 && !planCached then
    IO.println s!"  by Ω_U2_bounds_jobs (in Chaitin.U2) on {call}, with Lean {Lean.versionString}"
  else
    let what := if planCached then s!"the plan (frontier and cut) and {cached} of {p.cuts.size} slices" else s!"{cached} of {p.cuts.size} slices"
    IO.println s!"  {what} from the cache {dir} (untrusted: values read from disk){if cached < p.cuts.size then ", the rest computed here" else ""}"
    IO.println s!"  these are the bounds of Ω_U2_bounds_jobs (in Chaitin.U2) on {call}, with Lean {Lean.versionString}, if the cached values are right"
  return 0

/-! ### `u2-chunks-best` -/

/-- Write the chunked certificate `m.full` (root module `m.rootModule`) under `root`: the frontier
and its cut into slices of similar cost of `obtainPlan` (`planSlices`, or the plan kept in the
cache `cache`, a directory or `none`). It computes no slice value: building the certificate
computes each slice once (`u2_slice%`), Lake builds the slices in parallel and keeps the finished
ones in their `.olean`s. Running it again with the same arguments keeps the frontier and the cuts
and rewrites no unchanged file, so the next build computes only the slices that are missing. When
the cache holds every slice (from `u2-run` with the same settings), it prints the bounds that the
build will give (untrusted). -/
def chunksWith (m : ChunkCert) (root : System.FilePath) (cache : String) : IO UInt32 := do
  let dir := root / m.dir
  let jobsPath := dir / "Jobs.lean"
  IO.FS.createDirAll dir
  let c ← openCache cache
  let plan ← if ← jobsPath.pathExists then pure (parseJobs m (← IO.FS.readFile jobsPath))
    else pure none
  let (splits, cuts) ← match plan with
    | some p =>
      IO.println s!"keeping the frontier of {m.full}: {p.1.length} split prefixes, {p.2.size} slices"
      pure p
    | none => do
      let (some p, _) ← obtainPlan m c | throw (IO.userError "no frontier")
      let total := p.costs.foldl (· + ·) 0
      let sliceCost (s : Nat × Nat) := (p.costs.extract s.1 (s.1 + s.2)).foldl (· + ·) 0
      let mx := p.cuts.foldl (fun m s => max m (sliceCost s)) 0
      IO.println s!"{p.cuts.size} slices; the largest has {mx * 1000 / max total 1 / 10}% of the cost"
      for e in ← dir.readDir do
        if e.fileName.startsWith "C" && e.fileName.endsWith ".lean" then IO.FS.removeFile e.path
      pure (p.splits, p.cuts)
  for (p, s) in certFiles m splits cuts do
    writeIfChanged (root / p) s
  IO.println s!"wrote {dir}/: {cuts.size} slices of {(u2Jobs splits m.R).length} jobs and the root {m.topPath.fileName.getD ""}"
  IO.println s!"build with `lake build {m.rootModule}`: it computes each slice once, keeps the finished ones, and prints the bounds"
  if let some c := c then
    let vals ← cachedSlices m c splits (u2Jobs splits m.R).length cuts
    if vals.all (·.isSome) then
      let x := vals.foldl (fun s v => s + v.getD 0) 0
      IO.println s!"the cache {c.dir} holds every slice (from `u2-run`; untrusted), so the build will give"
      IO.println s!"  {x.lo potD} / 2^{m.R} ≤ Ω_U2 ≤ {x.hi potD} / 2^{m.R}"
  return 0

/-! ### `u2-estimate-best` -/

/-- Whether a proxy or sampled run of `u2-estimate-best` may be stopped: it found nothing yet. -/
def estimateForce (x : Tally) : Bool := x.halt + x.text == 0

/-- The proxy of `u2-estimate-best`: a frontier at depth `r` built as `u2-chunks-best` builds its
own (`refineFrontier`, for the share 64 and without `refineUniform`), with every job's time and
tally with `shift` fewer text bits, refined for at most 40 s from `tStart`. `none` when the first
round did not finish within 60 s; a round cut short sets `stragglers`. -/
def estimateFrontier (jv : Job → Tally) (r shift workers tStart : Nat)
    (stragglers : IO.Ref Bool) : IO (Option (List (List Nat) × Array Job × Array (Nat × Tally))) :=
  let measure (todo : Array Job) : IO (Option (Array (Nat × Tally))) := do
    let (out, going) ← pool workers (todo.map (·.dropBits shift))
      (fun j => jv (freshJob j)) estimateForce
      (tStart + 40000) (tStart + 60000)
    unless going.isEmpty do stragglers.set true
    return out.mapM id
  let more (round : Nat) : IO Bool := do return round < 8 && (← IO.monoMsNow) - tStart ≤ 40000
  refineFrontier r 64 measure more fun _ _ _ => pure ()

/-- A sampled run of `u2-estimate-best`: its stratum, its job, its time in nanoseconds and its
tally (`0` for a run still going). -/
abbrev SampleRun := Nat × Nat × Nat × Tally

/-- The sample of `u2-estimate-best`. -/
structure Sample where
  /-- The jobs sorted by proxy cost. -/
  order : Array Nat
  /-- The strata: ranges of `order` of similar total proxy cost. -/
  strata : Array (Nat × Nat)
  /-- The runs that finished. -/
  done : Array SampleRun
  /-- The runs still going at the end, at their elapsed time: a lower bound on their time. -/
  going : Array SampleRun

/-- Sort the jobs into 8 strata by their proxy cost `px`, run a random sample (seeded) of about
`samples` jobs, equally many from every stratum, at the full depth within a time budget, and print
what was sampled. -/
def estimateSample (jv : Job → Tally) (jobs : Array Job) (px : Array (Nat × Tally))
    (samples workers tStart tProxy : Nat) : IO Sample := do
  let strataWanted := 8
  -- Strata: the jobs sorted by proxy cost, cut into ranges of similar total proxy cost.
  let order := (Array.range jobs.size).qsort fun a b => px[a]!.1 < px[b]!.1
  let strata := (cutSlices (order.map (px[·]!.1)) strataWanted).filter (·.2 > 0)
  let quota := (samples + strata.size - 1) / max strata.size 1
  let mut g := mkStdGen 2026
  let mut picks : Array (Array Nat) := #[]
  for (a, m) in strata do
    let (p, g') := shuffle (order.extract a (a + m)) g
    g := g'
    picks := picks.push (p.extract 0 quota)
  let mut queue : Array (Nat × Nat) := #[]
  for j in [0:quota] do
    for h in (List.range picks.size).reverse do
      if let some x := (picks[h]!)[j]? then queue := queue.push (h, x)
  let elapsed := tProxy - tStart
  let budget := min 60000 (max 10000 (110000 - elapsed))
  let deadline := min (tProxy + budget) (tStart + 140000)
  let hard := min (deadline + 25000) (tStart + 165000)
  let (out, going) ← pool workers queue (fun (_, j) => jv (freshJob jobs[j]!)) estimateForce deadline
    hard
  let tSample ← IO.monoMsNow
  let now ← IO.monoNanosNow
  let mut res : Array SampleRun := #[]
  for (h, j) in queue, o in out do
    if let some (ns, x) := o then res := res.push (h, j, ns, x)
  -- Runs still going: their elapsed time is a lower bound on their time; their tally is unknown.
  let censored : Array SampleRun := going.map fun (i, t0) =>
    let (h, j) := queue[i]!
    (h, j, now - t0, 0)
  let unfinished := censored.size
  let cut := res.size + censored.size < queue.size
  IO.println s!"sampled {res.size} of {queue.size} queued jobs (up to {quota} per stratum) on {workers} threads in {tSample - tProxy} ms; sampling budget {budget / 1000} s{if cut then ", which cut the sample short" else ""}"
  if unfinished > 0 then
    IO.println s!"  {unfinished} runs were still going at {(hard - tProxy) / 1000} s: they count at their elapsed time in the CPU time, which is then a lower bound, and not in the gap (biased low where they are)"
  return { order, strata, done := res, going := censored }

/-- Print the estimates of `u2-estimate-best` from the sample `smp`: the CPU and wall time, the
gap, `lo` and the bits fixed, scaled up from the sample to all jobs, and the times by stratum. -/
def estimateReport (r n shift fuel threads workers : Nat) (jobs : Array Job)
    (px : Array (Nat × Tally)) (smp : Sample) : IO Unit := do
  let { order, strata, done := res, going := censored } := smp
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
  let ci (e : Est) (unit : Float) (d : Nat) : String :=
    let s := 1.96 * e.var.sqrt
    s!"{fmtF (e.val / unit) d} (95%: {fmtF ((e.val - s) / unit) d} to {fmtF ((e.val + s) / unit) d})"
  let cpu := es[0]!
  let cpuS := cpu.val / 1e9
  let maxJob := (res ++ censored).foldl (fun m (_, _, ns, _) => max m ns) 0
  let wall := max (cpuS / threads.toFloat) (maxJob.toFloat / 1e9)
  IO.println s!"estimated CPU time: {if unfinished > 0 then "at least " else ""}{ci cpu 1e9 1} s, summed over the jobs as timed on {workers} threads"
  IO.println s!"estimated wall time on {threads} threads: {if unfinished > 0 then "at least " else ""}{fmtF wall 2} s (CPU / threads with perfect balance, or the largest sampled job, {fmtF (maxJob.toFloat / 1e9) 2} s, if longer)"
  let gap := es[4]!
  IO.println s!"estimated gap: {ci gap 1 0} / 2^{n}"
  IO.println s!"  open text and data leaves {fmtF es[2]!.val 0}, undecided after {fuel} steps {fmtF es[3]!.val 0}"
  let loEst := (lo0S + (max (0 : Float) (es[1]!.val * potF)).round.toUInt64.toNat) / potD
  IO.println s!"lo: at least {lo0} / 2^{n} (exact: the lower bound at {r - shift} text bits, scaled), estimated {loEst} ± {fmtF (1.96 * es[1]!.var.sqrt) 0} (95%)"
  let bitsAt (gp : Float) : Nat := n - (if gp ≤ 1 then 0 else gp.log2.ceil.toUInt64.toNat)
  let sg := 1.96 * gap.var.sqrt
  let b := bitsAt gap.val
  IO.println s!"estimated bits fixed: about {b} ({b - 3} significant), from n − ⌈log2 gap⌉ (one fewer when a carry crosses the interval); {bitsAt (gap.val + sg)} to {bitsAt (max 1 (gap.val - sg))} over the gap's interval"
  let hiEst := loEst + gap.val.round.toUInt64.toNat
  let sb := sharedBits n loEst hiEst
  IO.println s!"  the estimated interval [lo, lo + gap] shares {sb} leading bits (indicative, since lo is sampled too): 0.{binString loEst (2 ^ n) sb}"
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

/-- Estimate the cost and the result of a chunked certificate (`u2-chunks-best`) with the job
value `jv` (a `Tally` in units of `2^{-n}` and `2^{-n} / potD`), without running it: build a
frontier and time and tally every job with `shift` fewer text bits (`estimateFrontier`), stratify
the jobs by that time and run a random sample from every stratum at the full depth
(`estimateSample`), and scale the sampled times and tallies up to all jobs (`estimateReport`).
Every phase stops starting runs at its deadline, and the command stops waiting for runs within 3
minutes: it exits with 1 when a run was still going at the end. Untrusted: nothing here is a
proof. -/
def u2EstimateWith (label : String) (jv : Job → Tally) (r n samples threads fuel : Nat) :
    IO UInt32 := do
  let hw ← hwThreads
  let threads := if threads == 0 then hw else threads
  let shift := max (min 8 r) (r - 68)
  let tStart ← IO.monoMsNow
  let workers := hw
  IO.println s!"{label}: an untrusted estimate from sampled runs, not a proof"
  let stragglers ← IO.mkRef false
  let some (splits, jobs, px) ← estimateFrontier jv r shift workers tStart stragglers
    | IO.eprintln s!"the first {shift}-bit proxy round did not finish within 60 s: depth {r} is too deep to estimate"
      IO.Process.exit 1
  let tProxy ← IO.monoMsNow
  let pxTotal := px.foldl (· + ·.1) 0
  IO.println s!"frontier: {jobs.size} jobs ({splits.length} split prefixes); every job run with {shift} fewer text bits: {pxTotal / 1000000} ms CPU, {tProxy - tStart} ms wall with the refinement"
  if ← stragglers.get then
    IO.println "  the last refinement round did not finish in time and was dropped"
  (← IO.getStdout).flush
  let smp ← estimateSample jv jobs px samples workers tStart tProxy
  estimateReport r n shift fuel threads workers jobs px smp
  IO.println s!"done in {(← IO.monoMsNow) - tStart} ms"
  (← IO.getStdout).flush
  if smp.going.size > 0 then
    IO.eprintln s!"cut short: {smp.going.size} sampled runs did not finish"
    IO.Process.exit 1
  -- Proxy runs of a dropped round may still be going; exiting stops them.
  if ← stragglers.get then IO.Process.exit 0
  return 0

/-- `u2-estimate-best`: `u2EstimateWith` for the job value of `u2-chunks-best R t td`. -/
def u2EstimateBest (R t td samples threads fuel : Nat) : IO UInt32 :=
  u2EstimateWith s!"u2-estimate-best R {R} t {t} td {td} fuel {fuel}"
    (u2JobVal fuel (u2Thresh R t) (u2Thresh R td)) R R samples
    threads fuel

/-! ### The command table -/

/-- A required argument. -/
def req (name : String) (kind : ParamKind := .nat) : Param := { name, kind }

/-- An optional argument with the default `dflt`. -/
def opt (name dflt : String) (kind : ParamKind := .nat) : Param := { name, kind, dflt }

/-- Runs `act` and exits with 0. -/
def ok (act : IO Unit) : IO UInt32 := do act; return 0

/-- The command table of `omega`, without `u2-compare`. -/
def commands : List Command := [
  { names := ["u2-table"], params := [opt "maxBits" "50", opt "fuel" "10000"]
    help := "halting counts of U2 per length, next to Table 2 of the paper"
    run := fun a => ok (u2Table (a.nat 0) (a.nat 1)) },
  { names := ["u2-best"]
    params := [req "R", opt "t" "R", opt "td" "0", opt "fuel" "1000"]
    help := "bounds of the combined explorer, depth ≤ R, text stopping below 2^-t, data below 2^-td"
    run := fun a => ok (u2BestCmd (a.nat 0) (a.nat 1) (a.nat 2) (a.nat 3)) },
  { names := ["u2-run"]
    params := [req "R", opt "t" "R", opt "td" "0", opt "fuel" "1000", opt "slices" "0"]
    flags := [opt "cache" defaultCache .str, opt "seconds" "none" .str]
    help := "the proved bounds function u2RunSliced on the slices of u2-chunks-best, in parallel; the plan and finished slices go to the cache (`none`: no cache), and a rerun computes only the missing ones; with --seconds S it starts no slice after S seconds but one, and exits with 2"
    run := fun a => u2RunCmd (a.nat 0) (a.nat 1) (a.nat 2) (a.nat 3) (a.nat 4) (a.str 5) (a.str 6) },
  Gap.command,
  { names := ["u2-chunks-best"]
    params := [req "R", req "t", req "td", req "root" .str, opt "slices" "0", opt "fuel" "1000",
      opt "module" "Certificates.Chunks" .str]
    flags := [opt "cache" defaultCache .str]
    help := "write the chunked certificate <module>.B<R>T<t>D<td> under `root`, slices of about a minute when slices = 0; lake build <module>.B<R>T<t>D<td>.Total computes it"
    run := fun a =>
      chunksWith ⟨a.str 6, a.nat 5, a.nat 0, a.nat 1, a.nat 2, a.nat 4⟩ (a.str 3) (a.str 7) },
  { names := ["u2-estimate-best"]
    params := [req "R", opt "t" "R", opt "td" "0", opt "samples" "256", opt "threads" "0",
      opt "fuel" "1000"]
    help := "estimate the cost and gap of u2-chunks-best R t td (untrusted, within 3 minutes)"
    run := fun a => u2EstimateBest (a.nat 0) (a.nat 1) (a.nat 2) (a.nat 3) (a.nat 4) (a.nat 5) },
  { names := ["u2-hfrac"], params := [opt "L" "12", opt "extra" "16"]
    help := "halting mass below the complete texts of each length (untrusted)"
    run := fun a => ok (HaltFrac.u2HaltFrac (a.nat 0) (a.nat 1)) }]

end Chaitin.U2.Cli
