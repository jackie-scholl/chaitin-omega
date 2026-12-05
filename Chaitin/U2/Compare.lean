module

public import Chaitin.U2.Estimate
public import Chaitin.U2.Cells
public import Chaitin.U2.EqClose
public import Chaitin.U2.SureHalt
public import Chaitin.U2.DeadOld

/-!
# `omega u2-compare`: two job values on one random sample

`u2-compare R A B [--samples n] [--seed s] [--budget S] [--full 1] [--threads k]` runs one seeded
stratified random sample of the jobs at depth `R` under two configurations `A` and `B` of the job value, and estimates with
95% intervals the total gap under each, the precision difference `B − A`, the CPU-time ratio
`B / A` and the difference of `lo`. Both configurations run on the same jobs, so the differences
and ratios are estimated from the paired values per job, which cancels most of the sampling
noise. Sampling stops when `--budget` seconds have passed since the start. With `--full 1` (depth
at most 62) it then runs every job under both and checks the intervals against the exact totals.

It samples as `u2-estimate-best` does (`Chaitin.U2.Estimate`). The frontier is that of
`proxyFrontier`, from a proxy that runs each job under both `A` and `B` at depth `R − shift`, where `shift` is `min 8 R` up to depth 72
and `R − 64` above (the proxy stays at depth 64), and that measures a job by the nodes both runs
visit, not by their time, so that the frontier does not depend on the load. The sample takes up to 8
strata of similar total weight, where a job weighs the sum of its shares of the proxy's nodes and
of the proxy's gaps under `A` and under `B`. The frontier and the strata depend only on `R`, `A`
and `B` (unless the time limit stops the refinement), and the sample on the seed too. The
times are wall-clock times per run on `--threads` threads (0: all), so they include the slowdown of
a run when every core is busy, which grows with the load. Each run values its own copy of its job
(`freshJob`). Untrusted: nothing here is a proof.

A configuration is a comma-separated list of names from `variants` and `key=value` knobs from
`knobs`, applied in order to the default (the job value `u2JobVal` of the certificates), e.g.
`nolow`, `dbbudget=500` or `notext,tcap=4`. To test a new optimization, add its variant to
`variants`, in one line.

`u2-cell R CELLS` values each of the cells `CELLS` (comma-separated keys) at depth `R` as
`u2-deepen` does and prints its value and time: a benchmark of the code on chosen deep cells.
-/

@[expose] public section

namespace Chaitin.U2.Compare

open Chaitin.Cli Chaitin.U2.Estimate Chaitin.U2.Run

/-- A variant of the job value: its knobs. `t = none` stands for `R`. -/
structure Variant where
  /-- Open text stops below `2^-t`. -/
  t : Option Nat := none
  /-- Data stops below `2^-td`. -/
  td : Nat := 0
  /-- The steps before a run counts as undecided. -/
  fuel : Nat := 1000
  /-- Whether the dead check runs. -/
  dead : Bool := true
  /-- The dead check's cap on abstract values. -/
  dcap : Nat := Chaitin.U2.deadCap
  /-- The dead check's node budget. -/
  dbudget : Nat := Chaitin.U2.deadBudget
  /-- Whether the relational dead check `aDead` runs where the others fail. -/
  rel : Bool := true
  /-- The relational dead check's cap on abstract values and differences. -/
  rcap : Nat := Chaitin.U2.deadCap
  /-- `aDead`'s node budget. -/
  rbudget : Nat := Chaitin.U2.deadBudget
  /-- Whether the relational dead check runs by its earlier code (`Chaitin.U2.Old.aDeadWith`). -/
  oldRel : Bool := false
  /-- Whether the text check runs. -/
  text : Bool := true
  /-- The text check's cap on abstract values. -/
  tcap : Nat := Chaitin.U2.textCap
  /-- The text check's node budget. -/
  tbudget : Nat := Chaitin.U2.textBudget
  /-- Whether `dataBound` charges reads past the data; otherwise they count their full weight. -/
  data : Bool := true
  /-- The parameters of `dataBound`. -/
  db : DBParams := dbAt 0
  /-- Whether open text gets a lower bound (`potL`); otherwise `potL = 0`. -/
  low : Bool := true
  /-- Whether the text check, `qOf` and the table of `%` are shared among the children at an
  instruction boundary (`jobValS`, with `dataBound` and the lower bound only). -/
  share : Bool := true
  /-- The lower bound inside `=` at the open leaves (`EqLook.leafLo`). -/
  eq : EqLook := eqDefault
  /-- The symbols the potential looks ahead at `=R1,X` (`eqPot`, by default `u2EqPot`); `0`:
  `u2Pot`. -/
  potLook : Nat := 3
  /-- `chargerSure` with the slack `2^k`, if `some k`; otherwise `chargerTable`. -/
  sure : Option Nat := some 0
  /-- `chargerSure` only for programs whose text leaves at least this many bits. -/
  sgate : Nat := 32
  /-- `DGraph.relHi` only for programs whose text leaves at least this many bits (`0`: all). -/
  relSlack : Nat := Chaitin.U2.relSlack
  /-- Whether the upper charge of open text is scaled by `exitOf` of its finished code (`hiX`). -/
  exit : Bool := true

/-- The named configurations: name, what it changes, and the change. -/
def variants : List (String × String × (Variant → Variant)) := [
  ("default", "the job value of the certificates, u2JobVal", id),
  ("nolow", "no lower bound on open text (potL = 0)", fun c => { c with low := false }),
  ("notext", "no text check", fun c => { c with text := false }),
  ("nodata", "no dataBound: a read past the data counts its full weight",
    fun c => { c with data := false }),
  ("nodead", "no dead check", fun c => { c with dead := false }),
  ("noshare", "the text check, qOf and the table of % per child, not shared (jobValQ)",
    fun c => { c with share := false }),
  ("norel", "no relational dead check aDead where deadFrom fails",
    fun c => { c with rel := false }),
  ("noeq", "no lower bound inside = (eqlook=0)", fun c => { c with eq.depth := 0 }),
  ("noeqfull", "inside =, no qOfN: eqQ alone, which counts the jumps back into B as failing",
    fun c => { c with eq.full := false }),
  ("noeqclose", "the potential u2Pot, not looking ahead inside = (eqclose=0)",
    fun c => { c with potLook := 0 }),
  ("nosure", "no sureCheck: the charger chargerTable", fun c => { c with sure := none }),
  ("norelhi", "no DGraph.relHi: dataBound's upper bound without the nodes aDeadD proves dead (relhi=0)",
    fun c => { c with db.relTests := 0 }),
  ("noexithi", "open text charged pot, not scaled by exitOf of its finished code (hiX)",
    fun c => { c with exit := false }),
  ("dfsreach", "dataBound's upper bound finds the nodes that can reach % by the search DGraph.reachDfs, not the sweeps of DGraph.reach (the same nodes)",
    fun c => { c with db.dfsReach := true }),
  ("scclo", "dataBound's lower bound settles every graph by components (DGraph.loIterScc), not by one sweep where loAtW reads only nodes above (the same values)",
    fun c => { c with db.loAlg := 1 }),
  ("nosettle", "dataBound's lower bound runs Tarjan's search on every node of a graph that one sweep does not settle (DGraph.loIterScc), without first settling the nodes that read only settled nodes above them (DGraph.settleGo; the same values)",
    fun c => { c with db.loAlg := 2 }),
  ("oldrel", "the relational dead check aDead by its earlier code, Old.aDeadWith: derived hash and equality, assign through a closure (the same values)",
    fun c => { c with oldRel := true })]

/-- The knobs `key=value`. -/
def knobs : List (String × String × (Variant → Nat → Variant)) := [
  ("t", "open text stops below 2^-t", fun c v => { c with t := some v }),
  ("td", "data stops below 2^-td", fun c v => { c with td := v }),
  ("fuel", "steps before a run counts as undecided", fun c v => { c with fuel := v }),
  ("dcap", "dead check: cap on abstract values", fun c v => { c with dcap := v }),
  ("dbudget", "dead check: node budget", fun c v => { c with dbudget := v }),
  ("rcap", "aDead: cap on abstract values and differences", fun c v => { c with rcap := v }),
  ("rbudget", "aDead: node budget", fun c v => { c with rbudget := v }),
  ("tcap", "text check: cap on abstract values", fun c v => { c with tcap := v }),
  ("tbudget", "text check: node budget", fun c v => { c with tbudget := v }),
  ("dbcap", "dataBound: cap on abstract values", fun c v => { c with db.cap := v }),
  ("dbbudget", "dataBound: node budget", fun c v => { c with db.budget := v }),
  ("dblo", "dataBound: sweeps for lo", fun c v => { c with db.loRounds := v }),
  ("dbhi", "dataBound: sweeps for hi", fun c v => { c with db.hiRounds := v }),
  ("relhi", "dataBound: try aDeadD at up to this many nodes to tighten hi (0: off)",
    fun c v => { c with db.relTests := v }),
  ("relgate", "relhi: only where hi - lo at the first node is at least potD / 2^relgate",
    fun c v => { c with db.relGate := v }),
  ("relbudget", "relhi: node budget of aDeadD", fun c v => { c with db.relBudget := v }),
  ("relslack", "relhi: only for programs whose text leaves at least this many bits (0: all)",
    fun c v => { c with relSlack := v }),
  ("eqlook", "lower bound inside = over its completions of at most this many symbols (0: off)",
    fun c v => { c with eq.depth := v }),
  ("eqfullmin", "qOfN inside = at open leaves of upper charge at least E / 2^eqfullmin",
    fun c v => { c with eq.full := true, eq.fullMin := v }),
  ("eqfullbudget", "qOfN inside = with this node budget for the graphs of qOfN",
    fun c v => { c with eq.full := true, eq.fullBudget := v }),
  ("eqfullsweeps", "qOfN inside = with this many sweeps of the lower iteration of qOfN",
    fun c v => { c with eq.full := true, eq.fullRounds := v }),
  ("eqmin", "eqlook: only at open leaves of upper charge at least E / 2^eqmin",
    fun c v => { c with eq.min := v }),
  ("eqclose", "the potential eqPot: this many symbols ahead at =R1,X (0: u2Pot)",
    fun c v => { c with potLook := v }),
  ("sure", "sureCheck where a data charge is within 2^sure of potD below",
    fun c v => { c with sure := some v }),
  ("sgate", "sure: only for programs whose text leaves at least this many bits",
    fun c v => { c with sgate := v })]

/-- The variant named by `s`: its named variants and knobs applied in order to the default. -/
def parseVariant (s : String) : Except String Variant := do
  let mut c : Variant := {}
  for item in s.splitOn "," do
    match item.splitOn "=" with
    | [name] =>
      let some (_, _, f) := variants.find? (·.1 == name)
        | throw s!"unknown configuration {name}"
      c := f c
    | [k, v] =>
      let some (_, _, f) := knobs.find? (·.1 == k) | throw s!"unknown knob {k}"
      let some n := v.toNat? | throw s!"{k}={v}: not a natural number"
      c := f c n
    | _ => throw s!"cannot read {item}"
  return c

/-- The settings of `c`, in one line. -/
def Variant.show (c : Variant) : String :=
  let onOff (b : Bool) (s : String) := if b then s else "off"
  s!"t {(c.t.map toString).getD "R"} td {c.td} fuel {c.fuel}, dead check {onOff c.dead s!"cap {c.dcap} then {deadRetryCap} budget {c.dbudget}{if c.rel then s!", then aDead cap {c.rcap} budget {c.rbudget}" else ""}"}, text check {onOff c.text s!"cap {c.tcap} budget {c.tbudget}"}, dataBound {onOff c.data s!"cap {c.db.cap} budget {c.db.budget} sweeps {c.db.loRounds}/{c.db.hiRounds}{if c.db.relTests > 0 then s!", aDeadD at up to {c.db.relTests} nodes where hi - lo ≥ potD / 2^{c.db.relGate}, budget {c.db.relBudget}{if c.relSlack > 0 then s!" where the text leaves {c.relSlack} bits" else ""}" else ""}"}, open-text lower bound {onOff c.low "on"}, sharing {onOff c.share "on"}, lower bound inside = {if c.eq.depth > 0 then s!"over {c.eq.depth} symbols at leaves above E / 2^{c.eq.min}{if c.eq.full then s!", with qOfN above E / 2^{c.eq.fullMin} budget {c.eq.fullBudget} sweeps {c.eq.fullRounds}" else ""}" else "off"}, potential {if c.potLook > 0 then s!"eqPot over {c.potLook} symbols" else "u2Pot"}{match c.sure with | some k => s!", sureCheck within 2^{k} where the text leaves {c.sgate} bits" | none => ""}{if c.exit then ", open text scaled by exitOf" else ""}{if c.db.dfsReach then ", reach by reachDfs" else ""}{if c.db.loAlg == 1 then ", lo by loIterScc" else if c.db.loAlg == 2 then ", lo without settleGo" else ""}{if c.oldRel then ", aDead by Old.aDeadWith" else ""}"

/-- The dead check of `c`: `deadWith` with its knobs. -/
def Variant.deadCheck (c : Variant) : DeadCheck :=
  if c.dead then
    if c.oldRel then Old.deadWith c.dcap c.dbudget c.rel c.rcap c.rbudget
    else deadWith c.dcap c.dbudget c.rel c.rcap c.rbudget
  else fun _ _ _ => false

/-- The text check of `c`. -/
def Variant.textCheck (c : Variant) : TextCheck :=
  if c.text then textCheckWith c.tcap c.tbudget else fun _ => false

/-- The potential of `c`: `u2Pot`, looking `potLook` symbols ahead at `=R1,X` if `potLook > 0`. -/
def Variant.pot (c : Variant) : PState → Nat :=
  if c.potLook = 0 then u2Pot else eqPot (textDead textCap textBudget) u2Pot c.potLook

/-- The parts of the explorer under `c` with the charger `ch`. -/
def Variant.parts {α : Type} (c : Variant) (ch : Charger α) : Parts α :=
  ⟨c.deadCheck, c.textCheck, ch, c.pot, if c.low then potLoWith slTable c.db else fun _ => 0,
    c.exit⟩

/-- The job value of `c` with the charger `ch`: `jobValQ`, or with the lower potential 0. -/
def valWith {α : Type} (c : Variant) (ch : Charger α) (E Ed : Nat) (j : Job) : Tally :=
  let K := (c.parts ch).withX c.db
  if c.low then jobValQ K slTable c.db c.eq c.fuel E Ed j
  else
    match j.state.finish with
    | some (P, d) => exploreDataS K.dead potD K.ch Ed P c.fuel j.bits d
    | none => if K.chk j.state then 0 else exploreText K c.fuel E Ed j.bits j.state

/-- The value of the job `j` at depth `R` under `c`: with `dataBound` and the lower bound,
shared among siblings (`jobValS`) or not (`jobValQ`). -/
def Variant.val (c : Variant) (R : Nat) (j : Job) : Tally :=
  let E := u2Thresh R (c.t.getD R)
  let Ed := u2Thresh R c.td
  let c := { c with db.relBits := R - c.relSlack }
  let ch := match c.sure with
    | some k => chargerSure c.db (fun P => decide (P.textBits + c.sgate ≤ R)) (2 ^ k)
    | none => chargerTable c.db
  if c.data then
    if c.share && c.low then jobValS (c.parts ch) slTable c.db c.eq c.fuel E Ed j
    else valWith c ch E Ed j
  else valWith c Charger.full E Ed j

/-! ### Estimates -/

/-- `lo` of `y` minus `lo` of `x`, in units of `2^{-R}`, before rounding. -/
def loDiff (x y : Tally) : Float :=
  Float.ofInt ((y.loS potD : Int) - x.loS potD) / potD.toFloat

/-- `R − log2 g` with `g`'s interval, `∞` where the interval reaches 0. -/
def precCI (R : Nat) (g s : Float) : String :=
  let p (x : Float) := if x ≤ 0 then "∞" else fmtS (R.toFloat - x.log2) 2
  s!"{p g} (95%: {p (g + 1.96 * s)} to {p (g - 1.96 * s)})"

/-- The stratified estimate of the total of `ys` over all jobs, from the sampled jobs `smp`
(stratum, job) with the values `ys`: the sum over the strata of the size times the sample mean. -/
def stratEst (strata : Array (Nat × Nat)) (smp : Array (Nat × Nat)) (ys : Array Float) : Est :=
  Id.run do
  let fb := if smp.isEmpty then 0 else sumF ys / smp.size.toFloat
  let mut e : Est := 0
  for h in [0:strata.size] do
    let sel := (Array.range smp.size).filter fun i => smp[i]!.1 == h
    e := e + stratumEst strata[h]!.2 0 (sel.map (ys[·]!)) (sel.map fun _ => 0) false fb
  return e

/-- The ratio of the totals of `yb` and `ya` and its standard error (linearized: the variance of
the estimated total of `yb − ρ·ya`, over the total of `ya` squared). -/
def ratioEst (est : Array Float → Est) (ya yb : Array Float) : Option (Float × Float) :=
  let a := est ya
  let b := est yb
  if a.val ≤ 0 then none
  else
    let ρ := b.val / a.val
    let e := est ((ya.zip yb).map fun (x, y) => y - ρ * x)
    some (ρ, e.var.sqrt / a.val)

/-- `−log2 ρ` with `ρ`'s interval: the precision gained when the gap is multiplied by `ρ`. -/
def precGainCI (ρ s : Float) : String :=
  let p (x : Float) := if x ≤ 0 then "+∞" else fmtS (-x.log2) 2
  s!"{p ρ} (95%: {p (ρ + 1.96 * s)} to {p (ρ - 1.96 * s)})"

/-- Whether the 95% interval of `est` with standard error `s` contains `exact`. -/
def covers (est s exact : Float) : String :=
  if (est - exact).abs ≤ 1.96 * s then "covered" else "NOT covered"

/-- How many jobs to sample from strata of the sizes `sizes`, about `samples` in all: equal numbers,
except that a stratum smaller than its share is taken whole and its rest goes to the others;
at least 2 from each. -/
def allocate (sizes : Array Nat) (samples : Nat) : Array Nat := Id.run do
  let mut alloc := sizes.map fun _ => 0
  let mut left := samples
  let mut rest := Array.range sizes.size
  for _ in [0:sizes.size + 1] do
    if rest.isEmpty then break
    let q := left / rest.size
    let small := rest.filter (sizes[·]! ≤ q)
    if small.isEmpty then
      for h in rest do alloc := alloc.set! h (min sizes[h]! (max 2 q))
      break
    for h in small do
      alloc := alloc.set! h sizes[h]!
      left := left - sizes[h]!
    rest := rest.filter (sizes[·]! > q)
  return alloc

/-! ### The command -/

/-- Run `A` and `B` on one sample of the jobs at depth `R`; see the module docstring. -/
def compare (R : Nat) (sa sb : String) (samples seed budgetS full threads : Nat) :
    IO UInt32 := do
  let (ca, cb) ← match parseVariant sa, parseVariant sb with
    | .ok a, .ok b => pure (a, b)
    | .error e, _ | _, .error e =>
      IO.eprintln s!"u2-compare: {e}; configurations: {", ".intercalate (variants.map (·.1))}; knobs: {", ".intercalate (knobs.map (·.1))}"
      return 2
  let budget := 1000 * min 140 (max 10 budgetS)
  let workers ← if threads == 0 then hwThreads else pure threads
  -- The proxy runs both configurations, so it stops at depth 64, below `u2-estimate-best`'s 68.
  let shift := if R ≤ 72 then min 8 R else R - 64
  let tStart ← IO.monoMsNow
  IO.println s!"u2-compare depth {R}, seed {seed}: an untrusted estimate from sampled runs, not a proof"
  IO.println s!"  A = {sa}: {ca.show}"
  IO.println s!"  B = {sb}: {cb.show}"
  (← IO.getStdout).flush
  -- The frontier of `u2-estimate-best`, measured under `A` and `B` at depth `R − shift` by the
  -- nodes visited (not the time), so that it does not depend on the load.
  let stragglers ← IO.mkRef false
  let nodes (rs : Array (Nat × Tally)) : Nat × Tally × Tally :=
    let a := rs[0]!.2
    let b := rs[1]!.2
    (a.tnodes + a.dnodes + b.tnodes + b.dnodes, a, b)
  let some (splits, jobs, px) ← proxyFrontier R shift workers
      #[ca.val (R - shift), cb.val (R - shift)] nodes tStart (budget / 4) (budget / 3) stragglers
    | IO.eprintln s!"the first proxy round at depth {R - shift} did not finish within {budget / 3000} s: depth {R} is too deep to compare"
      IO.Process.exit 1
  let tProxy ← IO.monoMsNow
  IO.println s!"frontier: {jobs.size} jobs ({splits.length} split prefixes), measured under A and B at depth {R - shift} in {tProxy - tStart} ms"
  -- Strata of similar total weight, where a job weighs its shares of the proxy's nodes and of
  -- the proxy's gaps under `A` and under `B`: the few jobs that carry much of either are in small
  -- strata, which the sample takes whole.
  let scale := jobs.map fun j => (2 ^ (min j.bits shift) : Nat).toFloat
  let share (f : Nat → Float) : Nat → Float :=
    let t := sumF ((Array.range jobs.size).map f)
    fun j => if t > 0 then f j / t else 0
  let sN := share fun j => px[j]!.1.toFloat
  let sA := share fun j => scale[j]! * gapF px[j]!.2.1
  let sB := share fun j => scale[j]! * gapF px[j]!.2.2
  let wt := (Array.range jobs.size).map fun j => (1e12 * (sN j + sA j + sB j)).round.toUInt64.toNat
  let st := Strata.of wt
  let strata := st.strata
  let alloc := allocate (strata.map (·.2)) samples
  -- One job per stratum in turn, each under `A` then `B`, so that a cut keeps the pairs.
  let queue := st.queue alloc seed
  let deadline := tStart + budget
  let hard := min (deadline + 25000) (tStart + 170000)
  let (out, going) ← runSample workers jobs #[ca.val R, cb.val R] queue deadline hard
  let tSample ← IO.monoMsNow
  let cens : Std.HashMap Nat Nat := going.foldl (fun m (i, ns) => m.insert i ns) {}
  let mut tSmp : Array (Nat × Nat) := #[]
  let mut tA : Array Float := #[]
  let mut tB : Array Float := #[]
  let mut vSmp : Array (Nat × Nat) := #[]
  let mut vA : Array Tally := #[]
  let mut vB : Array Tally := #[]
  for k in [0:queue.size] do
    let (h, j) := queue[k]!
    let ra := out[2 * k]!
    let rb := out[2 * k + 1]!
    if let (some na, some nb) := ((ra.map (·.1)).orElse fun _ => cens[2 * k]?,
        (rb.map (·.1)).orElse fun _ => cens[2 * k + 1]?) then
      tSmp := tSmp.push (h, j)
      tA := tA.push na.toFloat
      tB := tB.push nb.toFloat
    if let (some (_, xa), some (_, xb)) := (ra, rb) then
      vSmp := vSmp.push (h, j)
      vA := vA.push xa
      vB := vB.push xb
  let cut := tSmp.size < queue.size
  IO.println s!"sampled {vSmp.size} of {queue.size} queued jobs under both (in {strata.size} strata, {(alloc.zip strata).filter (fun (n, _, m) => n ≥ m) |>.size} of them whole), seed {seed}, on {workers} threads in {tSample - tProxy} ms{if cut then s!"; the {budget / 1000} s budget cut the sample short" else ""}"
  unless going.isEmpty do
    let nA := going.filter (fun (i, _) => i % 2 == 0) |>.size
    IO.println s!"  {going.size} runs were still going at the end ({nA} under A, {going.size - nA} under B): they count at their elapsed time, a lower bound, in the CPU times, and their jobs are left out of the other estimates"
  let estT := stratEst strata tSmp
  let estV := stratEst strata vSmp
  let gA := vA.map gapF
  let gB := vB.map gapF
  let eA := estV gA
  let eB := estV gB
  let dG := estV ((gA.zip gB).map fun (a, b) => b - a)
  let dLo := estV ((vA.zip vB).map fun (a, b) => loDiff a b)
  let rG := ratioEst estV gA gB
  let rT := ratioEst estT tA tB
  let cpuA := estT tA
  let cpuB := estT tB
  IO.println s!"gap:        A {fmtCI eA.val eA.var.sqrt 0} / 2^{R}"
  IO.println s!"            B {fmtCI eB.val eB.var.sqrt 0}"
  IO.println s!"            B − A {fmtCI dG.val dG.var.sqrt 0}"
  IO.println s!"precision:  A {precCI R eA.val eA.var.sqrt}"
  IO.println s!"            B {precCI R eB.val eB.var.sqrt}"
  match rG with
  | some (ρ, s) =>
    IO.println s!"            B − A {precGainCI ρ s} (gap ratio B / A {fmtCI ρ s 4})"
  | none => IO.println "            B − A: no gap under A"
  IO.println s!"CPU time:   A {fmtCI (cpuA.val / 1e9) (cpuA.var.sqrt / 1e9) 1} s, B {fmtCI (cpuB.val / 1e9) (cpuB.var.sqrt / 1e9) 1} s, summed over the jobs as timed on {workers} threads"
  if workers > 1 then
    IO.println s!"            (with every core busy each run is slower, by a factor that grows with the load; --threads 1 gives one-thread times)"
  match rT with
  | some (ρ, s) => IO.println s!"            ratio B / A {fmtCI ρ s 3}"
  | none => IO.println "            ratio B / A: no time under A"
  IO.println s!"lo:         B − A {fmtCI dLo.val dLo.var.sqrt 0} / 2^{R}"
  IO.println "  for reference, one more depth step gives about +0.8 precision for 1.5–2× the time"
  (← IO.getStdout).flush
  if full == 1 then
    if R > 62 then
      IO.println "full: only at depth ≤ 62"
    else
      let tFull ← IO.monoMsNow
      let (o2, g2) ← runSample workers jobs #[ca.val R, cb.val R]
        ((Array.range jobs.size).map (0, ·)) (tStart + 170000) (tStart + 175000)
      let some r2 := o2.mapM id
        | IO.println s!"full: cut short at 175 s with {g2.size} runs still going; no exact totals"
          IO.Process.exit 1
      let xa := (Array.range jobs.size).map fun j => r2[2 * j]!
      let xb := (Array.range jobs.size).map fun j => r2[2 * j + 1]!
      let GA := sumF (xa.map (gapF ·.2))
      let GB := sumF (xb.map (gapF ·.2))
      let DL := sumF ((xa.zip xb).map fun (a, b) => loDiff a.2 b.2)
      let TA := sumF (xa.map (·.1.toFloat))
      let TB := sumF (xb.map (·.1.toFloat))
      IO.println s!"full: every job under both in {(← IO.monoMsNow) - tFull} ms; exact totals and whether the 95% intervals cover them:"
      IO.println s!"  gap A {fmtS GA 0} ({covers eA.val eA.var.sqrt GA}), B {fmtS GB 0} ({covers eB.val eB.var.sqrt GB}), B − A {fmtS (GB - GA) 0} ({covers dG.val dG.var.sqrt (GB - GA)})"
      IO.println s!"  precision A {precision R 0 GA.round.toUInt64.toNat}, B {precision R 0 GB.round.toUInt64.toNat}"
      if let some (ρ, s) := rG then
        if GA > 0 then IO.println s!"  gap ratio B / A {fmtS (GB / GA) 4} ({covers ρ s (GB / GA)})"
      if let some (ρ, s) := rT then
        if TA > 0 then IO.println s!"  CPU time A {fmtF (TA / 1e9) 1} s ({covers cpuA.val cpuA.var.sqrt TA}), B {fmtF (TB / 1e9) 1} s ({covers cpuB.val cpuB.var.sqrt TB}), ratio B / A {fmtS (TB / TA) 3} ({covers ρ s (TB / TA)}), as timed in this run"
      IO.println s!"  lo B − A {fmtS DL 0} ({covers dLo.val dLo.var.sqrt DL})"
  IO.println s!"done in {(← IO.monoMsNow) - tStart} ms"
  (← IO.getStdout).flush
  -- Runs still going (sampled or of a dropped proxy round) are stopped by exiting.
  if !going.isEmpty || (← stragglers.get) then IO.Process.exit (if going.isEmpty then 0 else 1)
  return 0

/-- `u2-compare-cell R CELL A B`: the value of one cell at depth `R` (`t = R`, `td = 0`) under
`A` and under `B`, with the width `hi − lo` in units of `2^{-R} / potD` and the time of each. -/
def compareCell (R : Nat) (key a b : String) : IO UInt32 := do
  let some c := Cell.ofKey? key | do IO.eprintln s!"not a cell key: {key}"; return 2
  let some j := c.job ⟨R, R, 0, 1000⟩ | do IO.eprintln s!"{key}: its path does not parse"; return 2
  for s in [a, b] do
    match parseVariant s with
    | .error e => IO.eprintln e; return 2
    | .ok v =>
      let t0 ← IO.monoNanosNow
      let r ← IO.lazyPure fun _ => v.val R (freshJob j)
      let lo := r.loS potD
      let hi := r.hiS potD
      IO.println s!"{s}: lo {lo} hi {hi} width {hi - lo} in {(← IO.monoNanosNow) - t0} ns"
  return 0

/-- `u2-cell R CELLS`: the value `Cell.val` of each cell of the comma-separated list `cells` at
depth `R` with the settings of `u2-deepen` (`t = td = R`), and the time of each. -/
def cellVals (R : Nat) (cells : String) : IO UInt32 := do
  for key in cells.splitOn "," do
    let some c := Cell.ofKey? key | do IO.eprintln s!"not a cell key: {key}"; return 2
    let t0 ← IO.monoNanosNow
    let v ← IO.lazyPure fun _ => c.val ⟨R, R, R, 1000⟩
    IO.println s!"{key} R {R}: exp {v.exp} lo {v.lo} hi {v.hi} in {((← IO.monoNanosNow) - t0) / 1000000} ms"
  return 0

/-- The commands of this module. -/
def commands : List Command := [
  { names := ["u2-cell"]
    params := [req "R", req "CELLS" .str]
    help := "the value of each cell of the comma-separated list CELLS at depth R with u2-deepen's settings, and its time (untrusted)"
    run := fun a => cellVals (a.nat 0) (a.str 1) },
  { names := ["u2-compare-cell"]
    params := [req "R", req "CELL" .str, req "A" .str, req "B" .str]
    help := "the value of one cell at depth R under configurations A and B, as u2-compare runs them (untrusted)"
    run := fun a => compareCell (a.nat 0) (a.str 1) (a.str 2) (a.str 3) },
  { names := ["u2-compare"]
    params := [req "R", req "A" .str, req "B" .str]
    flags := [opt "samples" "256", opt "seed" "2026", opt "budget" "120", opt "full" "0",
      opt "threads" "0"]
    help := s!"run one random sample of the jobs at depth R under configurations A and B (untrusted); a configuration is a comma-separated list of {", ".intercalate (variants.map (·.1))} and knobs key=value ({", ".intercalate (knobs.map (·.1))}); --budget in seconds; --full 1 (R ≤ 62) checks against the exact totals"
    run := fun a => compare (a.nat 0) (a.str 1) (a.str 2) (a.nat 3) (a.nat 4) (a.nat 5) (a.nat 6)
      (a.nat 7) }]

end Chaitin.U2.Compare
