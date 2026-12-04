module

public import Chaitin.U2.Compare
public import Chaitin.U2.Gap

/-!
# `omega u2-study`: where the gap and the time of the job value go

`u2-study R [--slices k] [--cache DIR] [--every n] [--seed s] [--extra b] [--msample m]` values
the jobs of
`u2-run R` (its frontier `u2ChunkSplits`, from the same plan `obtainPlan`, as `u2-gap` walks
them) with the walk of the job value `u2JobVal` itself, counting every event it hands to its
observer (`u2JobO`, equal to `u2JobVal` with the tally observer by
`Chaitin.U2.u2JobO_tally`), and prints:

* the gap split into open text (upper charge `2^b · u2EqPot`, lower charge `2^b · potL`), data
  leaves and undecided runs, which `Tally` cannot do since it merges the lower charges of open text into
  `dlo`;
* the open text by bits left, parser mode, registers, finished instructions and the reason the
  lower charge is `0` (the leaves inside `=` split by whether it is);
* with `--extra b` (`b > 0`), every `--msample`-th open text leaf explored `b` more bits with the combined
  explorer, which brackets the true mass below it: how much of the open text is real mass;
* how often the dead check and the text check fire, and how the data leaves end;
* the time of the jobs and the makespan of their schedules on the hardware threads (for a
  sample, each sampled job standing for `every` jobs).

Only the jobs whose index is `--seed` modulo `--every` run (all with `--every 1`), so that deep
depths can be sampled; the totals are then scaled by `--every`. `u2-study-time R [--cfg C]
[--every n] [--seed s]` times the same jobs under `u2JobVal` itself or a configuration of `u2-compare`. Untrusted: nothing
here is a proof.
-/

@[expose] public section

namespace Chaitin.U2.Study

open Chaitin.Cli Chaitin.U2
open Chaitin.U2.Gap (u pathText)

/-- An entry of a table of the open text: its leaves, their upper and lower charges, and their
`2^n · (q · u2Pot / potD)`, with the potential `u2Pot` without the bound inside `=` of the upper
charge (`u2EqPot`). -/
structure DimEntry where
  /-- The leaves. -/
  leaves : Nat := 0
  /-- Their upper charge. -/
  hi : Nat := 0
  /-- Their lower charge. -/
  lo : Nat := 0
  /-- Their `2^n · (q · u2Pot / potD)`. -/
  qt : Nat := 0
  deriving Inhabited

instance : Add DimEntry := ⟨fun a b => ⟨a.leaves + b.leaves, a.hi + b.hi, a.lo + b.lo, a.qt + b.qt⟩⟩

/-- An entry of a table of the mass samples: the samples, their upper and lower charges times
`2^extra`, and the lower and upper ends of the mass below them. -/
structure MassEntry where
  /-- The samples. -/
  samples : Nat := 0
  /-- Their upper charge times `2^extra`. -/
  hi : Nat := 0
  /-- Their lower charge times `2^extra`. -/
  lo : Nat := 0
  /-- The lower end of the mass below them. -/
  mlo : Nat := 0
  /-- The upper end of the mass below them. -/
  mhi : Nat := 0
  deriving Inhabited

instance : Add MassEntry :=
  ⟨fun a b => ⟨a.samples + b.samples, a.hi + b.hi, a.lo + b.lo, a.mlo + b.mlo, a.mhi + b.mhi⟩⟩

/-- `e` added to entry `i` of `a`, or to its last entry when `i` is past it. -/
def addEntry {α : Type} [Add α] (a : Array α) (i : Nat) (e : α) : Array α :=
  a.modify (min i (a.size - 1)) (· + e)

/-- What `u2-study` counts. The charges are in units of `2^{-R} / potD`, the others in units of
`2^{-R}`. -/
structure Stats where
  /-- The weights, those of `u2JobVal`'s tally: `w.text` is the upper charge of the open text, and
  `w.dlo` the lower charges of the open text and of the data leaves. -/
  w : Weights := 0
  /-- The lower charge of the open text. -/
  textLo : Nat := 0
  /-- Text nodes, open text leaves included. -/
  tnodes : Nat := 0
  /-- Data nodes. -/
  dnodes : Nat := 0
  /-- Text checks that fired. -/
  textDead : Nat := 0
  /-- Complete programs. -/
  progs : Nat := 0
  /-- Runs of `brentS`. -/
  brentS : Nat := 0
  /-- Dead checks that fired. -/
  dead : Nat := 0
  /-- Data leaves with no bits left. -/
  data0 : Nat := 0
  /-- Data leaves not split further. -/
  dataCut : Nat := 0
  /-- Runs still going after the fuel, charged by `dataBound`. -/
  dataRun : Nat := 0
  /-- Open text leaves. -/
  leaves : Nat := 0
  /-- Expanded text nodes. -/
  expanded : Nat := 0
  /-- Mass samples. -/
  massSamples : Nat := 0
  /-- Open text leaves with at least 4 bits left, stopped by the threshold. -/
  stopped : Nat := 0
  /-- The width of the data leaves with no bits left. -/
  width0 : Nat := 0
  /-- The width of the data leaves not split further. -/
  widthCut : Nat := 0
  /-- The width of the runs charged by `dataBound`. -/
  widthRun : Nat := 0
  /-- Data leaves at least `potD / 2` wide for their weight. -/
  wide : Nat := 0
  /-- Their width. -/
  wideWidth : Nat := 0
  /-- Data leaves at most one unit wide for their weight. -/
  narrow : Nat := 0
  /-- The open text leaves so far, which pick the mass samples. -/
  leafSeq : Nat := 0
  /-- The open text by bits left. -/
  bits : Array DimEntry := Array.replicate 128 {}
  /-- The open text by parser mode (`modeIdx`). -/
  mode : Array DimEntry := Array.replicate 38 {}
  /-- The open text by registers. -/
  regs : Array DimEntry := Array.replicate 16 {}
  /-- The open text by why its lower charge is `0` (`whyName`). -/
  why : Array DimEntry := Array.replicate 8 {}
  /-- The open text by finished instructions. -/
  done : Array DimEntry := Array.replicate 40 {}
  /-- The mass samples by parser mode. -/
  massMode : Array MassEntry := Array.replicate 38 {}
  /-- The mass samples by why the lower charge is `0`. -/
  massWhy : Array MassEntry := Array.replicate 8 {}

instance : Add Stats where
  add a b := {
    w := a.w + b.w, textLo := a.textLo + b.textLo, tnodes := a.tnodes + b.tnodes,
    dnodes := a.dnodes + b.dnodes, textDead := a.textDead + b.textDead, progs := a.progs + b.progs,
    brentS := a.brentS + b.brentS, dead := a.dead + b.dead, data0 := a.data0 + b.data0,
    dataCut := a.dataCut + b.dataCut, dataRun := a.dataRun + b.dataRun,
    leaves := a.leaves + b.leaves, expanded := a.expanded + b.expanded,
    massSamples := a.massSamples + b.massSamples, stopped := a.stopped + b.stopped,
    width0 := a.width0 + b.width0, widthCut := a.widthCut + b.widthCut,
    widthRun := a.widthRun + b.widthRun, wide := a.wide + b.wide,
    wideWidth := a.wideWidth + b.wideWidth, narrow := a.narrow + b.narrow,
    leafSeq := a.leafSeq + b.leafSeq,
    bits := a.bits.zipWith (· + ·) b.bits, mode := a.mode.zipWith (· + ·) b.mode,
    regs := a.regs.zipWith (· + ·) b.regs, why := a.why.zipWith (· + ·) b.why,
    done := a.done.zipWith (· + ·) b.done, massMode := a.massMode.zipWith (· + ·) b.massMode,
    massWhy := a.massWhy.zipWith (· + ·) b.massWhy }

/-- The lower charge of the data leaves. -/
def Stats.dataLo (st : Stats) : Nat := st.w.dlo - st.textLo

/-- The counters that `u2-study` prints, with their names. -/
def counters : List (String × (Stats → Nat)) := [
  ("text nodes", (·.tnodes)), ("data nodes", (·.dnodes)),
  ("text checks that fired (subtree dropped)", (·.textDead)),
  ("complete programs", (·.progs)), ("brentS runs", (·.brentS)),
  ("dead checks that fired", (·.dead)), ("data leaves at 0 bits", (·.data0)),
  ("data leaves cut (narrow)", (·.dataCut)), ("undecided, charged", (·.dataRun)),
  ("text leaves", (·.leaves)), ("expanded text nodes", (·.expanded)),
  ("mass samples", (·.massSamples)),
  ("text leaves stopped by the threshold (b ≥ 4)", (·.stopped)),
  ("data width at 0 bits (1/potD)", (·.width0)), ("data width at cut leaves (1/potD)", (·.widthCut)),
  ("data width at undecided (1/potD)", (·.widthRun)),
  ("data leaves at least potD/2 wide", (·.wide)), ("  their width (1/potD)", (·.wideWidth)),
  ("data leaves at most 1 wide", (·.narrow))]

/-- The counts of an event run in this monad. -/
abbrev SM := StateM Stats

/-- The mode's entry in `Stats.mode`. -/
def modeIdx : Mode → Nat
  | .idle => 0
  | .data _ => 37
  | .ops op args tok =>
    1 + (op.idx * 3 + min args.length 2) * 3 +
      match tok with
      | .none => 0
      | .name _ => 1
      | .num _ _ => 2

/-- The name of entry `i` of `Stats.mode`. -/
def modeName (i : Nat) : String :=
  if i == 0 then "idle" else if i == 37 then "data" else
    let j := i - 1
    let op := match j / 9 with | 0 => "=" | 1 => "&" | 2 => "+" | _ => "!"
    let args := String.join (List.replicate (j / 3 % 3) "R,")
    let tok := match j % 3 with | 0 => "·" | 1 => "name" | _ => "const"
    s!"{op}{args}{tok}"

/-- The names of the entries of `Stats.why`. -/
def whyName : Nat → String
  | 0 => "positive"
  | 1 => "0: inside ="
  | 2 => "0: no index"
  | 3 => "0: F = 0"
  | 4 => "0: regs"
  | 5 => "0: q = 0"
  | 6 => "> 0: inside ="
  | _ => "?"

/-! ### The counts of the explorer's events -/

/-- The settings of a study. -/
structure Env where
  /-- The depth of the jobs. -/
  R : Nat
  /-- The steps before a run counts as undecided. -/
  fuel : Nat
  /-- The text threshold. -/
  E : Nat
  /-- The data threshold. -/
  Ed : Nat
  /-- Extra bits explored below the sampled leaves (0: no mass samples). -/
  extra : Nat
  /-- One leaf in `msample` is sampled. -/
  msample : Nat

/-- `st` with a data leaf of weight `w` charged `lo` and `hi` (`w` times its charges), counted as
wide when its interval is at least half of `potD` wide and as narrow when it is at most one unit
wide. -/
def Stats.dataLeaf (st : Stats) (w lo hi : Nat) : Stats :=
  let st := { st with w.dlo := st.w.dlo + lo, w.dhi := st.w.dhi + hi }
  let st := if 2 * (hi - lo) ≥ potD * w then
    { st with wide := st.wide + 1, wideWidth := st.wideWidth + (hi - lo) } else st
  if hi ≤ lo + w then { st with narrow := st.narrow + 1 } else st

/-- An open text leaf with `n` bits left, `qOf` value `q` and the charges `lo` and `hi`. -/
def sLeaf (env : Env) (n q : Nat) (s : PState) (lo hi : Nat) : SM Unit := do
  let pot := u2Pot s
  let qt := 2 ^ n * (q * pot / potD)
  let why : Nat :=
    match s.mode with
    | .ops .eq _ _ => if lo == 0 then 1 else 6
    | _ =>
      if s.kidx.isNone then 2
      else if slAt slTable s == 0 then 3
      else if regsNeeded s.done > s.nregs then 4
      else if q == 0 then 5
      else 0
  let e : DimEntry := ⟨1, hi, lo, qt⟩
  modify fun st => { st with
    tnodes := st.tnodes + 1, leaves := st.leaves + 1,
    stopped := if n ≥ 4 then st.stopped + 1 else st.stopped,
    w.text := st.w.text + hi, w.dlo := st.w.dlo + lo, textLo := st.textLo + lo,
    bits := addEntry st.bits n e, mode := addEntry st.mode (modeIdx s.mode) e,
    regs := addEntry st.regs s.nregs e, why := addEntry st.why why e,
    done := addEntry st.done s.done.length e }
  if env.extra > 0 then
    let seq := (← get).leafSeq
    modify fun st => { st with leafSeq := st.leafSeq + 1 }
    if seq % env.msample == 0 then
      let t := exploreTextQ (u2Parts (env.R + env.extra)) env.fuel slTable (dbAt (env.R + env.extra)) eqDefault 0 0
        (n + env.extra) (s.done, q) s
      let m : MassEntry := ⟨1, 2 ^ env.extra * hi, 2 ^ env.extra * lo, t.loS potD, t.hiS potD⟩
      modify fun st => { st with
        massSamples := st.massSamples + 1, massMode := addEntry st.massMode (modeIdx s.mode) m,
        massWhy := addEntry st.massWhy why m }

/-- Count an event of the explorer. -/
def sEv (env : Env) : Ev → SM Unit
  | .tnode .. => modify fun st => { st with tnodes := st.tnodes + 1, expanded := st.expanded + 1 }
  | .text c s q lo hi => sLeaf env c.bits q s lo hi
  | .textDead .. => modify fun st => { st with textDead := st.textDead + 1 }
  | .prog .. => modify fun st => { st with progs := st.progs + 1 }
  | .dnode .. => modify fun st => { st with dnodes := st.dnodes + 1, brentS := st.brentS + 1 }
  | .halt _ _ w => modify fun st => { st with w.halt := st.w.halt + w }
  | .dead .. => modify fun st => { st with dead := st.dead + 1 }
  | .data c _ _ k lo hi => modify fun st =>
    match k with
    | .zero =>
      { st with data0 := st.data0 + 1, width0 := st.width0 + (hi - lo) }.dataLeaf 1 lo hi
    | .cut =>
      { st with dataCut := st.dataCut + 1, widthCut := st.widthCut + (hi - lo) }.dataLeaf
        (2 ^ c.bits) lo hi
    | .run =>
      { st with dataRun := st.dataRun + 1, widthRun := st.widthRun + (hi - lo) }.dataLeaf
        (2 ^ c.bits) lo hi
  | .undec _ _ w => modify fun st => { st with w.undec := st.w.undec + w }

/-- The counts of the job `j` added to `st`: the walk of `u2JobVal` itself (`u2JobO`,
`Chaitin.U2.u2JobO_tally`) with every event counted by `sEv`. -/
def sJob (env : Env) (j : Job) (st : Stats) : Stats :=
  u2JobO (fun st e => ((sEv env e).run st).2) env.fuel env.E env.Ed j st

/-- The complete programs of the job `j` at depth `R`, by the path of their text, with the width
of their data charges (and `potD` per undecided unit), where it is positive. -/
def progWidths (R : Nat) (j : Job) : Array (Nat × List Nat) :=
  ((Gap.jobAcc R R 0 1000 j).progs.filter (·.2.1 > 0)).map fun (rp, w, _) => (w, rp.reverse)

/-- A parser key: the registers so far, then the mode (`Gap.modeKey`). -/
def showKey (s : PState) : String := s!"{s.nregs} regs, {Gap.modeKey s.mode}"

/-! ### Schedules -/

/-- The makespan of running jobs of the times `ts`, in this order, each on the first thread that
is free, on `k` threads. -/
def makespan (k : Nat) (ts : Array Nat) : Nat := Id.run do
  let mut free := Array.replicate k 0
  for t in ts do
    let mut m := 0
    for i in [1:k] do
      if free[i]! < free[m]! then m := i
    free := free.set! m (free[m]! + t)
  return free.foldl max 0

/-- Print the job times: CPU, the makespans of the list order and of the longest first on `k`
threads, and the largest jobs. -/
def printTimes (k : Nat) (jobs : Array Job) (ts : Array Nat) (every : Nat) : IO Unit := do
  let cpu := ts.foldl (· + ·) 0
  let sorted := ts.qsort (· > ·)
  let byW := (Array.range ts.size).qsort fun a b => jobs[a]!.weight > jobs[b]!.weight
  let s (x : Nat) := fmtF (x.toFloat / 1e9) 2
  -- A sample of every `every`-th job stands for `every` jobs of its time in its place in the list.
  let rep {α : Type} (a : Array α) : Array α := a.flatMap fun x => Array.replicate every x
  let tsF := rep ts
  let byWF := rep byW
  IO.println s!"job times: {ts.size} jobs, CPU {s cpu} s (scaled ×{every}: {s (cpu * every)} s), CPU/{k} {s (cpu * every / k)} s"
  IO.println s!"  makespan on {k} threads (each sampled job standing for {every}): list order {s (makespan k tsF)} s, reversed {s (makespan k tsF.reverse)} s, longest first {s (makespan k (tsF.qsort (· > ·)))} s, heaviest first (runOrder) {s (makespan k (byWF.map (ts[·]!)))} s"
  IO.println s!"  largest jobs: {(sorted.extract 0 10).toList.map s} s; the largest 1% of the jobs take {cpuPct (sorted.extract 0 (max 1 (ts.size / 100))) cpu}% of the CPU, the largest 10% {cpuPct (sorted.extract 0 (max 1 (ts.size / 10))) cpu}%"
  let order := (Array.range ts.size).qsort fun a b => ts[a]! > ts[b]!
  for i in order.extract 0 5 do
    let ⟨p, b, st⟩ := jobs[i]!
    IO.println s!"    job {i} of {ts.size}: {s ts[i]!} s, {b} bits left, path {pathText p}, {showKey st}"
where
  /-- The share of `cpu` that the times `a` take, in percent. -/
  cpuPct (a : Array Nat) (cpu : Nat) : String := fmtF (100 * (a.foldl (· + ·) 0).toFloat / (max 1 cpu).toFloat) 1

/-! ### The commands -/

/-- The jobs of `u2-run R` with `slices` and the cache `cache` (fuel 1000, `t = R`, `td = 0`) at
index `seed` modulo `every`. -/
def pick (R every seed slices : Nat) (cache : String) : IO (Array Job) := do
  let m : ChunkGen.ChunkCert := ⟨"", 1000, R, R, 0, slices⟩
  let (some p, _) ← Run.obtainPlan m (← Run.openCache cache) false
    | throw (IO.userError "no frontier")
  let jobs := (u2Jobs p.splits R).toArray
  return (jobs.zipIdx.filter fun (_, i) => i % every == seed % every).map (·.1)

/-- `every · x` in units of `2^-R`, from `x` in units of `2^-R / potD`, rounded to the nearest:
exact, where a `Float` would round above `2^53` and saturate at `2^64`. -/
def units (every x : Nat) : String := toString ((every * x + potD / 2) / potD)

/-- Print a table `d` of the open text: per entry with leaves, the leaves, the upper and lower
charge, their difference (the gap of this part) and its share of the total open text gap. -/
def printDim (st : Stats) (dname : String) (d : Array DimEntry) (name : Nat → String)
    (every : Nat) : IO Unit := do
  let gapT := u (st.w.text - st.textLo)
  IO.println s!"open text by {dname}: leaves, upper, lower, gap (upper − lower), share of the open text gap, q·u2Pot/potD"
  for i in [0:d.size] do
    let e := d[i]!
    if e.leaves > 0 then
      let g := e.hi - e.lo
      IO.println s!"  {pad 14 (name i)} {pad 10 (toString (e.leaves * every))} {pad 12 (units every e.hi)} {pad 12 (units every e.lo)} {pad 12 (units every g)} {pad 7 (pct (u g) gapT)} {pad 12 (units every e.qt)}"

/-- Print a table of the mass samples: per entry, the samples, the charges and the mass interval
as fractions of the upper charge. -/
def printMass (m : Array MassEntry) (name : Nat → String) : IO Unit := do
  IO.println "  entry: samples, lower/upper, mass lo/upper, mass hi/upper; of the gap upper − lower: above the mass (pot slack) and below it (potL slack)"
  for i in [0:m.size] do
    let e := m[i]!
    if e.samples > 0 then
      let hi := e.hi.toFloat
      let lo := e.lo.toFloat
      let ml := e.mlo.toFloat
      let mh := e.mhi.toFloat
      let gp := hi - lo
      IO.println s!"  {pad 14 (name i)} {pad 8 (toString e.samples)}  {fmtF (lo / hi) 3}  {fmtF (ml / hi) 3}  {fmtF (mh / hi) 3};  pot slack ≥ {pct (hi - mh) gp}, potL slack ≥ {pct (ml - lo) gp}, unresolved {pct (mh - ml) gp}"

/-- `u2-study`: see the module docstring. -/
def study (R every seed extra msample slices : Nat) (cache : String) : IO UInt32 := do
  let every := max 1 every
  let jobs ← pick R every seed slices cache
  let env : Env := { R, fuel := 1000, E := u2Thresh R R, Ed := u2Thresh R 0, extra, msample := max 1 msample }
  let k ← Run.hwThreads
  IO.println s!"u2-study depth {R}: {jobs.size} jobs (index ≡ {seed % every} mod {every}) of u2-run {R}, extra {extra}, one leaf in {msample} sampled (untrusted)"
  (← IO.getStdout).flush
  let t0 ← IO.monoMsNow
  -- Each job starts its leaf count at an offset from its path, so that the first leaf of every
  -- job is not always sampled.
  let start (j : Job) : Stats := { leafSeq := (hash j.path).toNat % env.msample }
  let (out, going) ← pool k jobs (fun j => sJob env (freshJob j) (start j))
    (fun st => st.tnodes == 0) (t0 + 165000) (t0 + 170000)
  unless going.isEmpty do
    IO.println s!"cut short at 170 s with {going.size} jobs still going"
    IO.Process.exit 1
  let some res := out.mapM id | IO.println "some jobs did not run"; return 1
  IO.println s!"done in {(← IO.monoMsNow) - t0} ms"
  let st := res.foldl (fun a (_, x) => a + x) {}
  let lo := st.w.lo potD
  let hi := st.w.hi potD
  IO.println s!"bounds of these jobs: {lo} ≤ {hi} / 2^{R} (gap {hi - lo}); scaled ×{every}: gap {(hi - lo) * every}"
  IO.println s!"gap split (units 2^-{R}, scaled ×{every}):"
  IO.println s!"  open text: upper {units every st.w.text}, lower {units every st.textLo}, width {units every (st.w.text - st.textLo)}"
  IO.println s!"  data leaves: upper {units every st.w.dhi}, lower {units every st.dataLo}, width {units every (st.w.dhi - st.dataLo)}"
  IO.println s!"  undecided: {st.w.undec * every}"
  IO.println "counters (not scaled):"
  for (name, f) in counters do
    IO.println s!"  {name}: {f st}"
  printDim st "bits left" st.bits toString every
  printDim st "parser mode" st.mode modeName every
  printDim st "registers" st.regs toString every
  printDim st "lower charge" st.why whyName every
  printDim st "finished instructions" st.done toString every
  if extra > 0 then
    IO.println s!"mass below the sampled open text leaves, {extra} more bits with every bound (units 2^-{R + extra}):"
    IO.println "by lower charge:"
    printMass st.massWhy whyName
    IO.println "by parser mode:"
    printMass st.massMode modeName
  let dw := res.map fun (_, x) => x.w.dhi - x.dataLo
  let totW := dw.foldl (· + ·) 0
  let byW := (Array.range jobs.size).qsort fun a b => dw[a]! > dw[b]!
  IO.println s!"data width by job (unscaled, units 2^-{R}): total {units 1 totW}"
  for i in byW.extract 0 8 do
    IO.println s!"  job {i}: {units 1 dw[i]!} ({pct dw[i]!.toFloat totW.toFloat}), path {pathText jobs[i]!.path}"
  for i in byW.extract 0 3 do
    let ps := (progWidths R (freshJob jobs[i]!)).qsort fun a b => a.1 > b.1
    IO.println s!"  programs of job {i} by data width: {ps.size} with a positive width"
    for (w, p) in ps.extract 0 6 do
      IO.println s!"    {units 1 w} ({pct w.toFloat dw[i]!.toFloat}) {pathText p}"
  printTimes k jobs (res.map (·.1)) every
  return 0

/-- `u2-study-time`: the times of the jobs of `u2-run R` on the hardware threads, under the job
value `u2JobVal` (`cfg = jobval`, another name of `u2-compare`'s `default`) or a configuration of
`u2-compare`. -/
def studyTime (R : Nat) (cfg : String) (every seed slices : Nat) (cache : String) :
    IO UInt32 := do
  let every := max 1 every
  let jobs ← pick R every seed slices cache
  let k ← Run.hwThreads
  let val ← match Compare.parseVariant (if cfg == "jobval" then "default" else cfg) with
    | .ok c => pure (c.val R)
    | .error e => IO.eprintln e; return 2
  let t0 ← IO.monoMsNow
  let (out, going) ← pool k jobs (fun j => val (freshJob j)) (·.halt == 0) (t0 + 165000)
    (t0 + 170000)
  unless going.isEmpty do
    IO.println s!"cut short at 170 s with {going.size} jobs still going"
    IO.Process.exit 1
  let some res := out.mapM id | IO.println "some jobs did not run"; return 1
  IO.println s!"u2-study-time depth {R}, {cfg}: {jobs.size} jobs in {(← IO.monoMsNow) - t0} ms wall on {k} dedicated threads"
  let x := (res.map (·.2)).foldl (· + ·) 0
  IO.println s!"  {x.lo potD} ≤ {x.hi potD} / 2^{R}: gap {x.hi potD - x.lo potD}, precision {precision R (x.lo potD) (x.hi potD)}, text nodes {x.tnodes}, data nodes {x.dnodes}"
  printTimes k jobs (res.map (·.1)) every
  return 0

/-- The commands of this module. -/
def commands : List Command := [
  { names := ["u2-study"]
    params := [req "R"]
    flags := [opt "slices" "0", opt "cache" Run.defaultCache .str, opt "every" "1",
      opt "seed" "0", opt "extra" "0", opt "msample" "1"]
    help := "the gap and the checks of the jobs of u2-run R (its frontier for --slices and --cache) split by kind, on the jobs ≡ --seed mod --every (untrusted)"
    run := fun a => study (a.nat 0) (a.nat 3) (a.nat 4) (a.nat 5) (a.nat 6) (a.nat 1) (a.str 2) },
  { names := ["u2-study-time"]
    params := [req "R"]
    flags := [opt "slices" "0", opt "cache" Run.defaultCache .str, opt "cfg" "jobval" .str,
      opt "every" "1", opt "seed" "0"]
    help := "the times of the jobs of u2-run R (its frontier for --slices and --cache) under u2JobVal (--cfg jobval) or a u2-compare configuration, and their schedules on the hardware threads (untrusted)"
    run := fun a => studyTime (a.nat 0) (a.str 3) (a.nat 4) (a.nat 5) (a.nat 1) (a.str 2) }]

end Chaitin.U2.Study
