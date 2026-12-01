module

public import Chaitin.U2.Cli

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

@[expose] public section

namespace Chaitin.U2.Compare

open Chaitin.Cli Chaitin.U2.Cli Chaitin.U2.Estimate

/-! ### Prototypes: unproved, used by no certificate or run

The lower bound inside `=` (`eqlook=d`): `potLoQ` is `0` there, since the straight-line
completions have no `=`. `potLoEq` sums it over the completions of the `=` in progress, up to `d`
more symbols: at the symbol that finishes the instruction (an opcode or `%`), `potLoQ` with a
lower bound `q'` on `potD · hmass` of the finished code `B'` followed by `%`. Not proved; the
argument would be `tailOf_ge_potLo` at each completion and the mass below a node being the mean
of the mass below its children. `q'` is (`eqmode`):

* `0`: `qOf B'`, a run and possibly a `dataBound` graph per completion;
* `1`: `qHalt B'`, `potD` if the run on the empty data halts without reading;
* `2`: from the halting flow of `Q = B%` (`haltFlow`), computed once per finished code `B`: the
  flow into the `%` nodes of `Q`'s graph whose abstract registers decide the new `=r,x,t`: the
  test fails (the run falls through to the straight-line rest), or holds and `t` is exactly the
  next label. -/

/-- The `%` nodes of the graph of `Q = B%` from its start with all registers `0`, each with a
lower bound on the probability (in units of `1 / potD`) that a run halts there: flow from the
start pushed `n` rounds along reads (halved) and along choices with one successor that cannot
fail, and dropped at the other choices and at unknown nodes. Unproved. -/
def haltFlow (prm : DBParams) (n : Nat) (B : List Instr) : Array (DConf × Nat) := Id.run do
  let Q := progQ B
  unless B.all fun i => i.regsBelow Q.nregs && i != .halt do return #[]
  let G := (bBuild Q prm.cap prm.budget (DConf.ofConcrete prm.cap 0 (Array.replicate Q.nregs 0))).1
  let N := G.nodes.size
  let mut cur := (Array.replicate N 0).set! 0 potD
  let mut acc := Array.replicate N 0
  for _ in [0:n] do
    let mut nxt := Array.replicate N 0
    let mut moved := false
    for i in [0:N] do
      let m := cur[i]!
      if m > 0 then
        match G.kinds[i]? with
        | some .halt => acc := acc.modify i (· + m)
        | some (.read j0 j1) =>
          nxt := (nxt.modify j0 (· + m / 2)).modify j1 (· + m / 2)
          moved := true
        | some (.choice [j] false) =>
          nxt := nxt.modify j (· + m)
          moved := true
        | _ => pure ()
    cur := nxt
    unless moved do break
  return (Array.range N).filterMap fun i =>
    if acc[i]! > 0 then G.nodes[i]?.map (·, acc[i]!) else none

/-- At a `%` node `a` of `B%`, the run of `B (=r,x,t) …` reaches the rest after the `=`. -/
def eqPasses (len : Nat) (a : DConf) : Instr → Bool
  | .eq r x t =>
    !(a.get r).canEq (a.val x) || ((a.get r).surelyEq (a.val x) && a.get t == .exact (len + 1))
  | _ => false

/-- `q'` of `eqmode = 2` for the finished code `B' = i :: B`, from the halting flow of `B`. -/
def flowQ (fl : Array (DConf × Nat)) : List Instr → Nat
  | i :: B => fl.foldl (fun acc (a, m) => if eqPasses B.length a i then acc + m else acc) 0
  | [] => 0

/-- `qOf` of the run on the empty data alone: `potD` if `Q` halts without reading, else `0`. -/
def qHalt (B : List Instr) : Nat :=
  let Q := progQ B
  if B.all fun i => i.regsBelow Q.nregs && i != .halt then
    match outcome Q qFuel [] with
    | .halt => potD
    | _ => 0
  else 0

/-- The lower bound inside `=` with `d` more symbols, in the units of `potLoQ`, with `qf` for
`q'`: the symbols that finish the instruction (an opcode or `%`, from `s.close`) add
`q' · Σ f / potD` for the values `f` of `slAt` after them, the others go one symbol deeper, where
they stay inside `=`. Unproved. -/
def potLoEq (F : Array Nat) (qf : List Instr → Nat) : Nat → PState → Nat
  | 0, _ => 0
  | d + 1, s =>
    let fin : Nat :=
      match s.close with
      | some s0 =>
        if regsNeeded s0.done ≤ s0.nregs then
          let f := ([8, 10, 11, 12, 13] : List Code).foldr (init := 0) fun c acc =>
            (match s0.start c with
              | some s' => slAt F s'
              | none => 0) + acc
          if f = 0 then 0 else qf s0.done * f / potD
        else 0
      | none => 0
    let deeper : Nat :=
      match d with
      | 0 => 0
      | _ =>
        ([0, 1, 2, 3, 4, 5, 6, 7, 9, 14, 15] : List Code).foldr (init := 0) fun c acc =>
          (match feed s c with
            | some s' =>
              match s'.mode with
              | .ops .eq _ _ => potLoEq F qf d s'
              | _ => 0
            | none => 0) + acc
    (fin + deeper) / 16

/-- The settings of the prototype lower bound inside `=`. -/
structure EqLook where
  /-- More symbols looked at (0: off). -/
  depth : Nat := 0
  /-- How `q'` is computed: 0 `qOf`, 1 `qHalt`, 2 `flowQ`. -/
  mode : Nat := 2
  /-- Whether the expansion test uses the bound too, or only the open leaves. -/
  inTest : Bool := false
  /-- The rounds of `haltFlow`. -/
  rounds : Nat := 400
  /-- Only at open leaves of upper charge at least `E / 2^min`. -/
  min : Nat := 64
  /-- The node budget of `haltFlow`'s graph. -/
  budget : Nat := 2000

/-- The halting flow of `B` with the settings `e`, computed when first needed. -/
def EqLook.flow (e : EqLook) (prm : DBParams) (B : List Instr) : Thunk (Array (DConf × Nat)) :=
  Thunk.mk fun _ => haltFlow { prm with budget := e.budget } e.rounds B

/-- `potLoQ`, and `potLoEq` inside `=` (`e.depth = 0`: `potLoQ`), with the halting flow `fl` of
the finished code. Unproved. -/
def potLoE (F : Array Nat) (prm : DBParams) (e : EqLook) (s : PState) (q : Nat)
    (fl : Thunk (Array (DConf × Nat))) (worth : Bool := true) : Nat :=
  match e.depth, s.mode with
  | d + 1, .ops .eq _ _ =>
    if !worth then 0 else
    potLoEq F (match e.mode with | 0 => qOf prm | 1 => qHalt | _ => flowQ fl.get) (d + 1) s
  | _, _ => potLoQ F s q

/-- `exploreTextS` with the lower bound `potLoE` at the open leaves, and in the test for expanding
if `e.inTest`; `fl` is the halting flow of the finished code, computed when first needed.
Unproved for `e.depth > 0`. -/
def exploreTextSE (K : Parts BTable) (fuel : Nat) (F : Array Nat) (prm : DBParams) (e : EqLook)
    (E Ed : Nat) : Nat → List Instr × Nat → Thunk (Array (DConf × Nat)) → PState → Tally
  | b + 4, qc, fl, s =>
    let hi := K.pot s
    let lo := if e.inTest then potLoE F prm e s qc.2 fl else potLoQ F s qc.2
    if K.expand.test E (b + 4) hi lo then
      let m : Thunk (Option Memo) := Thunk.mk fun _ => memoAt K.chk prm s
      (List.finRange 16).foldr (init := .tnode) fun c acc =>
        (match feed s c with
          | none => 0
          | some s' =>
            match s'.finish with
            | some (P, dd) => exploreDataM K fuel Ed m.get P b dd
            | none =>
              let fl' := if s'.atBoundary then e.flow prm s'.done else fl
              match (if s'.atBoundary then Memo.for m.get s' else none) with
              | some mm =>
                if mm.dead then 0
                else exploreTextSE K fuel F prm e E Ed b (mm.key.1, mm.q.get.1) fl' s'
              | none =>
                if K.chk s' then 0
                else exploreTextSE K fuel F prm e E Ed b (qCache prm qc s'.done) fl' s') + acc
    else
      let lo := if e.inTest then lo
        else potLoE F prm e s qc.2 fl (E ≤ 2 ^ (b + 4 + e.min) * hi)
      .tnode + .ofText (2 ^ (b + 4) * lo) (2 ^ (b + 4) * hi)
  | b, qc, fl, s =>
    let hi := K.pot s
    .tnode + .ofText (2 ^ b * potLoE F prm e s qc.2 fl (E ≤ 2 ^ (b + e.min) * hi)) (2 ^ b * hi)

/-- `jobValS` with `exploreTextSE`. Unproved for `e.depth > 0`. -/
def jobValSE (K : Parts BTable) (F : Array Nat) (prm : DBParams) (e : EqLook)
    (fuel E Ed : Nat) (j : Job) : Tally :=
  match j.state.finish with
  | some (P, dd) => exploreDataS K.dead potD K.ch Ed P fuel j.bits dd
  | none =>
    if K.chk j.state then 0
    else exploreTextSE K fuel F prm e E Ed j.bits (j.state.done, qOf prm j.state.done)
      (e.flow prm j.state.done) j.state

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
  /-- Whether the dead check tries again at `deadRetryCap` where it fails at `dcap`. -/
  dretry : Bool := true
  /-- Whether the relational dead check `aDead` runs where the others fail. -/
  rel : Bool := true
  /-- The relational dead check's cap on abstract values and differences. -/
  rcap : Nat := Chaitin.U2.deadCap
  /-- `aDead`'s node budget. -/
  rbudget : Nat := Chaitin.U2.deadBudget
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
  /-- Whether the text check, `qOf` and the table of `%` are shared among the children at an
  instruction boundary (`jobValS`, with `dataBound` and the lower bound only). -/
  share : Bool := true
  /-- Which open text is expanded. -/
  expand : Expand := .width
  /-- The unproved lower bound inside `=` (`potLoEq`). -/
  eq : EqLook := {}

/-- The named configurations: name, what it changes, and the change. -/
def variants : List (String × String × (Variant → Variant)) := [
  ("default", "the job value of the certificates, u2JobVal", id),
  ("nolow", "no lower bound on open text (potL = 0)", fun c => { c with low := false }),
  ("notext", "no text check", fun c => { c with text := false }),
  ("nodata", "no dataBound: a read past the data counts its full weight",
    fun c => { c with data := false }),
  ("nodead", "no dead check", fun c => { c with dead := false }),
  ("noretry", "the dead check at its cap only, not again at deadRetryCap where it fails",
    fun c => { c with dretry := false }),
  ("noshare", "the text check, qOf and the table of % per child, not shared (jobValQ)",
    fun c => { c with share := false }),
  ("potexp", "expand open text by its upper charge pot instead of the width pot − potL",
    fun c => { c with expand := .pot }),
  ("norel", "no relational dead check aDead where deadFrom fails",
    fun c => { c with rel := false })]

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
  ("eqlook", "UNPROVED lower bound inside = over its completions of at most this many symbols",
    fun c v => { c with eq.depth := v }),
  ("eqmode", "eqlook's bound per completion: 0 qOf, 1 qHalt, 2 halting flow (default)",
    fun c v => { c with eq.mode := v }),
  ("eqtest", "1: the expansion test uses the eqlook bound too, 0: only the open leaves",
    fun c v => { c with eq.inTest := v != 0 }),
  ("eqrounds", "eqlook: rounds of the halting flow", fun c v => { c with eq.rounds := v }),
  ("eqmin", "eqlook: only at open leaves of upper charge at least E / 2^eqmin",
    fun c v => { c with eq.min := v }),
  ("eqbudget", "eqlook: node budget of the halting flow's graph", fun c v => { c with eq.budget := v })]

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
  s!"t {(c.t.map toString).getD "R"} td {c.td} fuel {c.fuel}, dead check {onOff c.dead s!"cap {c.dcap}{if c.dretry then s!" then {deadRetryCap}" else ""} budget {c.dbudget}{if c.rel then s!", then aDead cap {c.rcap} budget {c.rbudget}" else ""}"}, text check {onOff c.text s!"cap {c.tcap} budget {c.tbudget}"}, dataBound {onOff c.data s!"cap {c.db.cap} budget {c.db.budget} sweeps {c.db.loRounds}/{c.db.hiRounds}"}, open-text lower bound {onOff c.low "on"}, sharing {onOff c.share "on"}, expansion by {match c.expand with | .pot => "pot" | .width => "width"}{if c.eq.depth > 0 then s!", UNPROVED lower bound inside = with {c.eq.depth} symbols, mode {c.eq.mode}{if c.eq.inTest then " (also in the expansion test)" else ""}" else ""}"

/-- The dead check of `c`: `deadWith` with its knobs. -/
def Variant.deadCheck (c : Variant) : DeadCheck :=
  if c.dead then deadWith c.dcap c.dbudget c.dretry c.rel c.rcap c.rbudget
  else fun _ _ _ => false

/-- The text check of `c`. -/
def Variant.textCheck (c : Variant) : TextCheck :=
  if c.text then textCheckWith c.tcap c.tbudget else fun _ => false

/-- The parts of the explorer under `c` with the charger `ch`. -/
def Variant.parts {α : Type} (c : Variant) (ch : Charger α) : Parts α :=
  ⟨c.deadCheck, c.textCheck, ch, u2Pot, if c.low then potLoWith slTable c.db else fun _ => 0,
    c.expand⟩

/-- The job value of `c` with the charger `ch`: `jobValQ`, or with the lower potential 0. -/
def valWith {α : Type} (c : Variant) (ch : Charger α) (E Ed : Nat) (j : Job) : Tally :=
  let K := c.parts ch
  if c.low then jobValQ K slTable c.db c.fuel E Ed j
  else
    match j.state.finish with
    | some (P, d) => exploreDataS K.dead potD K.ch Ed P c.fuel j.bits d
    | none => if K.chk j.state then 0 else exploreText K c.fuel E Ed j.bits j.state

/-- The value of the job `j` at depth `R` under `c`: with `dataBound` and the lower bound,
shared among siblings (`jobValS`) or not (`jobValQ`). -/
def Variant.val (c : Variant) (R : Nat) (j : Job) : Tally :=
  let E := u2Thresh R (c.t.getD R)
  let Ed := u2Thresh R c.td
  if c.data then
    if c.share && c.low then
      if c.eq.depth > 0 then jobValSE (c.parts (chargerTable c.db)) slTable c.db c.eq c.fuel E Ed j
      else jobValS (c.parts (chargerTable c.db)) slTable c.db c.fuel E Ed j
    else valWith c (chargerTable c.db) E Ed j
  else valWith c Charger.full E Ed j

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
