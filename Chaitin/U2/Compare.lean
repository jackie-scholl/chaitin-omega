import Chaitin.U2.Cli

/-!
# `omega u2-compare`: two job values on one random sample

`u2-compare R A B [samples] [seed] [budget] [full] [threads]` runs one seeded stratified random sample of
the jobs at depth `R` (the frontier and strata of `u2-estimate-best`) under two configurations
`A` and `B` of the job value, and estimates with 95% intervals the total gap under each, the
precision difference `B − A`, the CPU-time ratio `B / A` and the difference of `lo`. Both
configurations run on the same jobs, so the differences and ratios are estimated from the paired
values per job, which cancels most of the sampling noise. Sampling stops when `budget` seconds
have passed since the start. With `full = 1` (depth at most 62) it then runs every job under both
and checks the intervals against the exact totals. The frontier and the strata depend only on
`R` and `A` (unless the time limit stops the refinement), and the sample on the seed too. The
times are wall-clock times per run on `threads` threads (0: all), so they include the slowdown of
a run when every core is busy, which grows with the load. Each run values its own copy of its job
(`freshJob`). Untrusted: nothing here is a proof.

A configuration is a comma-separated list of names from `variants` and `key=value` knobs from
`knobs`, applied in order to the default (the job value `u2JobVal` of the certificates), e.g.
`nolow`, `dbbudget=500` or `notext,tcap=4`. To test a new optimization, add its variant to
`variants`, in one line.
-/

namespace Chaitin.U2.Compare

open Chaitin.Cli Chaitin.U2.Cli Chaitin.U2.Estimate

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
  /-- A second cap for the dead check where the first fails (0: none). -/
  dcap2 : Nat := 0
  /-- Whether `countU2`'s dead check `aDead` (with exact differences between registers, not proved
  sound) runs where the others fail: what a relational dead check would gain. -/
  rel : Bool := false
  /-- Whether the text check runs. -/
  text : Bool := true
  /-- The text check's cap on abstract values. -/
  tcap : Nat := Chaitin.U2.textCap
  /-- The text check's node budget. -/
  tbudget : Nat := Chaitin.U2.textBudget
  /-- Whether `dataBound` charges reads past the data; otherwise they count their full weight. -/
  data : Bool := true
  /-- The parameters of `dataBound`. -/
  db : DBParams := dbDefault
  /-- Whether open text gets a lower bound (`potL`); otherwise `potL = 0`. -/
  low : Bool := true
  /-- Sharing among the children of a text node that finish the same instruction (`walkShare`,
  with `dataBound` only): 0 none, 1 one text check and one `qOf` for all of them, 2 also the
  table of the program that ends there (`%`), built once for both. -/
  share : Nat := 0
  /-- Whether open text is expanded by the width `pot − potL` of its charges instead of `pot`
  (with `dataBound` only). -/
  width : Bool := false

/-- The named configurations: name, what it changes, and the change. -/
def variants : List (String × String × (Variant → Variant)) := [
  ("default", "the job value of the certificates, u2JobVal", id),
  ("nolow", "no lower bound on open text (potL = 0)", fun c => { c with low := false }),
  ("notext", "no text check", fun c => { c with text := false }),
  ("nodata", "no dataBound: a read past the data counts its full weight",
    fun c => { c with data := false }),
  ("nodead", "no dead check", fun c => { c with dead := false }),
  ("share", "one text check and one qOf per instruction boundary, shared by the sibling opcodes",
    fun c => { c with share := max c.share 1 }),
  ("sharetab", "share, and the dataBound table of the % sibling built once for qOf too",
    fun c => { c with share := 2 }),
  ("width", "expand open text by the width pot − potL instead of pot",
    fun c => { c with width := true }),
  ("rel", "also countU2's relational dead check aDead (not proved sound): what one would gain",
    fun c => { c with rel := true })]

/-- The knobs `key=value`. -/
def knobs : List (String × String × (Variant → Nat → Variant)) := [
  ("t", "open text stops below 2^-t", fun c v => { c with t := some v }),
  ("td", "data stops below 2^-td", fun c v => { c with td := v }),
  ("fuel", "steps before a run counts as undecided", fun c v => { c with fuel := v }),
  ("dcap", "dead check: cap on abstract values", fun c v => { c with dcap := v }),
  ("dbudget", "dead check: node budget", fun c v => { c with dbudget := v }),
  ("dcap2", "dead check: a second cap where the first fails (0: none)",
    fun c v => { c with dcap2 := v }),
  ("tcap", "text check: cap on abstract values", fun c v => { c with tcap := v }),
  ("tbudget", "text check: node budget", fun c v => { c with tbudget := v }),
  ("dbcap", "dataBound: cap on abstract values", fun c v => { c with db.cap := v }),
  ("dbbudget", "dataBound: node budget", fun c v => { c with db.budget := v }),
  ("dblo", "dataBound: sweeps for lo", fun c v => { c with db.loRounds := v }),
  ("dbhi", "dataBound: sweeps for hi", fun c v => { c with db.hiRounds := v })]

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
  s!"t {(c.t.map toString).getD "R"} td {c.td} fuel {c.fuel}, dead check {onOff c.dead s!"cap {c.dcap} budget {c.dbudget}"}, text check {onOff c.text s!"cap {c.tcap} budget {c.tbudget}"}, dataBound {onOff c.data s!"cap {c.db.cap} budget {c.db.budget} sweeps {c.db.loRounds}/{c.db.hiRounds}"}, open-text lower bound {onOff c.low "on"}, sharing {c.share}, expansion by {if c.width then "width" else "pot"}"

/-- The dead check of `c`: `deadFrom` at the cap `dcap`, and where it fails at `dcap2` too. -/
def Variant.deadCheck (c : Variant) : DeadCheck :=
  if c.dead then fun P pc regs =>
    deadFrom P c.dcap c.dbudget pc regs || (c.dcap2 > 0 && deadFrom P c.dcap2 c.dbudget pc regs) ||
      (c.rel && aDead P c.dbudget pc regs)
  else fun _ _ _ => false

/-- The text check of `c`. -/
def Variant.textCheck (c : Variant) : TextCheck :=
  if c.text then textCheckWith c.tcap c.tbudget else fun _ => false

/-- The parts of the explorer under `c` with the charger `ch`. -/
def Variant.parts {α : Type} (c : Variant) (ch : Charger α) : Parts α :=
  ⟨c.deadCheck, c.textCheck, ch, u2Pot, if c.low then potLoWith slTable c.db else fun _ => 0⟩

/-- The job value of `c` with the charger `ch`: `jobValQ`, or with the lower potential 0. -/
def valWith {α : Type} (c : Variant) (ch : Charger α) (E Ed : Nat) (j : Job) : Tally :=
  let K := c.parts ch
  if c.low then jobValQ K slTable c.db c.fuel E Ed j
  else
    match j.state.finish with
    | some (P, d) => exploreDataS K.dead potD K.ch Ed P c.fuel j.bits d
    | none => if K.chk j.state then 0 else exploreText K c.fuel E Ed j.bits j.state

/-- What the children of a text node that finish the same instruction share: the finished code
`B` and its registers, whether the text check holds, `qOf B`, and the program `Q = B%` with its
table at its first read, when `qOf` built one. -/
structure Memo where
  /-- The finished code. -/
  B : List Instr
  /-- The registers. -/
  nregs : Nat
  /-- Whether the text check holds. -/
  dead : Bool
  /-- `qOf B`. -/
  q : Nat
  /-- `B%` and its table, if `qOf` built it. -/
  tab : Option (Program × BTable)

/-- The `Memo` of the child `s'` (just after an instruction was finished). With `share ≥ 2`,
`qOf` is computed from the full table `mkTable` instead of `dataLo` (the same lower end), and the
table is kept for the `%` sibling. -/
def mkMemo (c : Variant) (chk : TextCheck) (s' : PState) : Memo :=
  let B := s'.done
  if chk s' then ⟨B, s'.nregs, true, 0, none⟩
  else if c.share ≥ 2 && c.fuel == qFuel then
    let Q := progQ B
    if B.all fun i => i.regsBelow Q.nregs && i != .halt then
      match outcome Q qFuel [] with
      | .halt => ⟨B, s'.nregs, false, potD, none⟩
      | .eof cf =>
        if (Q.body.toList.drop cf.pc).all (!·.isEq) then ⟨B, s'.nregs, false, potD, none⟩
        else
          let tb := mkTable Q c.db cf.pc cf.regs
          ⟨B, s'.nregs, false, ((tb.findC cf.pc cf.regs).map (·.1)).getD 0, some (Q, tb)⟩
      | _ => ⟨B, s'.nregs, false, 0, none⟩
    else ⟨B, s'.nregs, false, 0, none⟩
  else ⟨B, s'.nregs, false, qOf c.db B, none⟩

/-- `exploreTextQ` with the charger `chargerTable c.db` and the sharing `c.share` and expansion
by width `c.width` of `Variant` (untrusted: the same bounds as `exploreTextQ` without `width`, by
the argument of `Memo`, checked on samples by `u2-compare`). -/
partial def walkShare (c : Variant) (dead : DeadCheck) (chk : TextCheck) (E Ed : Nat) :
    Nat → List Instr × Nat → PState → Tally
  | b + 4, qc, s =>
    let pot := u2Pot s
    let pl := if c.low then potLoQ slTable s qc.2 else 0
    if E ≤ 2 ^ (b + 4) * (if c.width then pot - pl else pot) then Id.run do
      let ch := chargerTable c.db
      let mut acc : Tally := .tnode
      let mut memo : Option Memo := none
      for k in List.finRange 16 do
        match feed s k with
        | none => pure ()
        | some s' =>
          match s'.finish with
          | some (P, d) =>
            let x := match memo with
              | some { tab := some (Q, tb), .. } =>
                if Q.nregs == P.nregs && Q.body == P.body then some tb else none
              | _ => none
            acc := acc + exploreData dead potD ch Ed P x b c.fuel (P.start d) (P.start d) 1 0
          | none =>
            if c.share ≥ 1 && s'.atBoundary then
              let m := match memo with
                | some m => if m.nregs == s'.nregs && m.B == s'.done then m else mkMemo c chk s'
                | none => mkMemo c chk s'
              memo := some m
              unless m.dead do acc := acc + walkShare c dead chk E Ed b (m.B, m.q) s'
            else unless chk s' do
              acc := acc + walkShare c dead chk E Ed b (qCache c.db qc s'.done) s'
      return acc
    else .tnode + .ofText (2 ^ (b + 4) * pl) (2 ^ (b + 4) * pot)
  | b, qc, s =>
    .tnode + .ofText (2 ^ b * (if c.low then potLoQ slTable s qc.2 else 0)) (2 ^ b * u2Pot s)

/-- The value of the job `j` at depth `R` under `c`. -/
def Variant.val (c : Variant) (R : Nat) (j : Job) : Tally :=
  let E := u2Thresh R (c.t.getD R)
  let Ed := u2Thresh R c.td
  if c.data && (c.share > 0 || c.width) then
    let dead := c.deadCheck
    let chk := c.textCheck
    match j.state.finish with
    | some (P, d) => exploreDataS dead potD (chargerTable c.db) Ed P c.fuel j.bits d
    | none =>
      if chk j.state then 0
      else walkShare c dead chk E Ed j.bits (j.state.done, qOf c.db j.state.done) j.state
  else if c.data then valWith c (chargerTable c.db) E Ed j else valWith c Charger.full E Ed j

/-! ### Estimates -/

/-- The gap `hi − lo` of a job in units of `2^{-R}`, before rounding. -/
def gapF (x : Tally) : Float :=
  x.undec.toFloat + Float.ofInt ((x.text + x.dhi : Nat) - (x.dlo : Int)) / potD.toFloat

/-- `lo` of `y` minus `lo` of `x`, in units of `2^{-R}`, before rounding. -/
def loDiff (x y : Tally) : Float :=
  Float.ofInt (((y.halt * potD + y.dlo : Nat) : Int) - (x.halt * potD + x.dlo : Nat)) /
    potD.toFloat

/-- `x` with `d` decimals and its sign. -/
def fmtS (x : Float) (d : Nat) : String := if x < 0 then "-" ++ fmtF (-x) d else fmtF x d

/-- `v` with `d` decimals and its 95% interval, for the standard error `s`. -/
def fmtCI (v s : Float) (d : Nat) : String :=
  s!"{fmtS v d} (95%: {fmtS (v - 1.96 * s) d} to {fmtS (v + 1.96 * s) d})"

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
  let workers := if threads == 0 then max 1 (System.Platform.Internal.getHardwareConcurrency ()).toNat
    else threads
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
  let force (x : Tally) := x.halt + x.text == 0
  let measure (todo : Array Job) : IO (Option (Array (Nat × Tally × Tally))) := do
    let items := todo.flatMap fun j => #[(j.dropBits shift, false), (j.dropBits shift, true)]
    let (out, going) ← pool workers items (fun (j, w) => (if w then cb else ca).val (R - shift) (freshJob j))
      force (tStart + budget / 4) (tStart + budget / 3)
    unless going.isEmpty do stragglers.set true
    let some xs := out.mapM id | return none
    return some ((Array.range todo.size).map fun i =>
      let a := xs[2 * i]!.2
      let b := xs[2 * i + 1]!.2
      (a.tnodes + a.dnodes + b.tnodes + b.dnodes, a, b))
  let more (round : Nat) : IO Bool := do
    return round < 8 && (← IO.monoMsNow) - tStart ≤ budget / 4
  let some (splits, jobs, px) ← refineFrontier R 64 measure more (fun _ _ _ => pure ())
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
  let order := (Array.range jobs.size).qsort fun a b => wt[a]! < wt[b]!
  let strata := (cutSlices (order.map (wt[·]!)) 8).filter (·.2 > 0)
  let alloc := allocate (strata.map (·.2)) samples
  let quota := alloc.foldl max 0
  let mut g := mkStdGen seed
  let mut picks : Array (Array Nat) := #[]
  for (a, m) in strata do
    let (p, g') := shuffle (order.extract a (a + m)) g
    g := g'
    picks := picks.push (p.extract 0 alloc[picks.size]!)
  -- One job per stratum in turn, each under `A` then `B`, so that a cut keeps the pairs.
  let mut queue : Array (Nat × Nat × Bool) := #[]
  for i in [0:quota] do
    for h in (List.range picks.size).reverse do
      if let some j := (picks[h]!)[i]? then
        queue := queue.push (h, j, false) |>.push (h, j, true)
  let deadline := tStart + budget
  let hard := min (deadline + 25000) (tStart + 170000)
  let (out, going) ← pool workers queue (fun (_, j, w) => (if w then cb else ca).val R (freshJob jobs[j]!))
    force deadline hard
  let tSample ← IO.monoMsNow
  let now ← IO.monoNanosNow
  let cens : Std.HashMap Nat Nat := going.foldl (fun m (i, t0) => m.insert i (now - t0)) {}
  let mut tSmp : Array (Nat × Nat) := #[]
  let mut tA : Array Float := #[]
  let mut tB : Array Float := #[]
  let mut vSmp : Array (Nat × Nat) := #[]
  let mut vA : Array Tally := #[]
  let mut vB : Array Tally := #[]
  for k in [0:queue.size / 2] do
    let (h, j, _) := queue[2 * k]!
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
  let cut := tSmp.size < queue.size / 2
  IO.println s!"sampled {vSmp.size} of {queue.size / 2} queued jobs under both (in {strata.size} strata, {(alloc.zip strata).filter (fun (n, _, m) => n ≥ m) |>.size} of them whole), seed {seed}, on {workers} threads in {tSample - tProxy} ms{if cut then s!"; the {budget / 1000} s budget cut the sample short" else ""}"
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
    IO.println s!"            (with every core busy each run is slower, by a factor that grows with the load; threads = 1 gives one-thread times)"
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
      let all := (Array.range jobs.size).flatMap fun j => #[(j, false), (j, true)]
      let (o2, g2) ← pool workers all (fun (j, w) => (if w then cb else ca).val R (freshJob jobs[j]!)) force
        (tStart + 170000) (tStart + 175000)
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

/-- The table entry of `u2-compare`. -/
def compareCommand : Command :=
  { names := ["u2-compare"]
    params := [req "R", req "A" .str, req "B" .str, opt "samples" "256", opt "seed" "2026",
      opt "budget" "120", opt "full" "0", opt "threads" "0"]
    help := s!"run one random sample of the jobs at depth R under configurations A and B (untrusted); a configuration is a comma-separated list of {", ".intercalate (variants.map (·.1))} and knobs key=value ({", ".intercalate (knobs.map (·.1))}); budget in seconds; full = 1 (R ≤ 62) checks against the exact totals"
    run := fun a => compare (a.nat 0) (a.str 1) (a.str 2) (a.nat 3) (a.nat 4) (a.nat 5) (a.nat 6)
      (a.nat 7) }

/-- The commands of this module, which `omega` (`Main.lean`) adds to those of `Chaitin.U2.Cli`. -/
def commands : List Command := [compareCommand]

end Chaitin.U2.Compare
