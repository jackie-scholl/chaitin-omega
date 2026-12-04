module

public import Chaitin.U2.Observe
public import Chaitin.U2.ParRun
public import Chaitin.U2.Render
public import Chaitin.U2.Run
public import Chaitin.U2.Sample

/-!
# `omega u2-gap`: the leaves that make up the gap

`u2-gap R [t] [td] [--slices k] [--cache DIR] [--top n] [--file F] [--probe yes]` walks the jobs
of `u2-run R t td 1000 --slices k --cache DIR` (its frontier `u2ChunkSplits`, from the same plan
`obtainPlan`, fuel 1000) with the observer walk `u2JobO`, which is the job value `u2JobVal` itself
(`Chaitin.U2.u2JobO_tally`), and keeps every leaf whose charges differ: open text, data leaves (no
bits left, or not split), runs still going with all their data read, and undecided runs. The
width `hi − lo` of a leaf is its share of the gap: the widths sum to `hiS − loS` of the run's
tally, which `u2-run` rounds to its gap. It prints the `--top` widest leaves, the `--top` data leaves
widest for their weight (which shows the intervals that stay wide, such as `[1/2, 1]`), the `--top`
complete programs with the widest data leaves, the programs' widths by text length and the widths
by kind, checks that the leaves add up to the tally `u2RunValue` of that frontier, whose weights
are those of `u2-run` (exiting with 1 if not), and with `--file` writes every leaf as TSV
(`tsvHeader`: the columns up to `text` first, then the parser mode, the registers, the charges per
unit of weight and where the leaf stopped, `Rec.stop`, then the label and registers of a data
leaf and its diagnosis, `diagHeader`). Untrusted: a diagnostic, not a proof.

Each data leaf is diagnosed (`diagnose`, once per program and configuration): the charger of
`u2-run` (`u2ChargerAt`) builds its graph again from the leaf's configuration and reports its
nodes, its edges to nodes past the budget, its nodes with a register only known as `≥` the cap,
its `choice` nodes that may fail by why (`FailAt`: an `=` whose target is only known as `≥` the
cap, one whose target is exactly a label past the program, or a label past the program), whether
both iterations reached a fixed point and `hiOk` held, and how `sureCharge` went (`SureSt`). The
first cause that holds (`Diag.cause`) names why the leaf is wide; `u2-gap` sums the data leaves by
cause, lists the widest programs per cause and the widest programs and configurations with their
diagnosis, and checks that the causes' widths add up to those of the data leaves. The graph is
built from the leaf's configuration, whereas the charger may have charged it from the program's
first table; the TSV column `same` tells whether the charges agree. With `--probe yes`, each
configuration is also charged with the larger caps, budgets and sweeps of `probeParams`, with
`sureCheck` ungated, to show whether the width shrinks. With `--sample n`, each configuration is
also run on `n` random data streams (`Sample.sampleHalt`, fuel 1000 between reads, at most 1000
reads), and its 95% interval is set against the charge (`Verdict`): below or above it, which a
sound charge rules out up to the 5% chance, likely dead, likely sure, or inside.
-/

@[expose] public section

namespace Chaitin.U2.Gap

open Chaitin.Cli Chaitin.U2

/-- The kind of a leaf with a positive width. -/
inductive Kind where
  /-- Open text: charged `2^b · potL` and `2^b · pot`. -/
  | text
  /-- A read past the data with no bits left. -/
  | zero
  /-- A read past the data where the data are not split further. -/
  | cut
  /-- A run still going after `fuel` steps with all its data read, charged by `dataBound`. -/
  | run
  /-- A run still going, charged its full weight. -/
  | undec
  deriving DecidableEq, Inhabited, Repr

/-- The kinds, in the order of `Kind.idx`. -/
def kinds : List Kind := [.text, .zero, .cut, .run, .undec]

/-- The index of a kind in `kinds`. -/
def Kind.idx : Kind → Nat
  | .text => 0 | .zero => 1 | .cut => 2 | .run => 3 | .undec => 4

/-- A short name of the kind, for the TSV. -/
def Kind.tag : Kind → String
  | .text => "text" | .zero => "data0" | .cut => "datacut" | .run => "run" | .undec => "undec"

/-- A description of the kind. -/
def Kind.name : Kind → String
  | .text => "open text"
  | .zero => "data leaf, no bits left"
  | .cut => "data leaf, not split"
  | .run => "run going after fuel, data read, charged"
  | .undec => "undecided run, full weight"

/-! ## Why a data leaf is wide -/

/-- How `sureCharge` went at a configuration. -/
inductive SureSt where
  /-- Not tried: the lower end is not within the slack below `potD`, and `sureCheck` fails or the
  upper end is below `potD`. -/
  | far
  /-- Not tried: the lower end is not within the slack below `potD`, but `sureCheck` holds. -/
  | slack
  /-- Not tried: the gate (`sureGate`) does not hold for the program. -/
  | gated
  /-- Tried, and `sureCheck` failed. -/
  | missed
  /-- `sureCheck` held, so the charge is `(potD, potD)`. -/
  | held
  deriving DecidableEq, Inhabited, Repr

/-- A short name, for the TSV. -/
def SureSt.tag : SureSt → String
  | .far => "-" | .slack => "slack" | .gated => "gated" | .missed => "missed" | .held => "held"

/-- Why a `choice` node may fail (`bstep`): an `=` whose target register is known only as `≥` a
value, an `=` whose target is exactly a label past the program, or a label past the program. -/
inductive FailAt where
  | ge
  | label
  | past
  deriving DecidableEq

/-- Why the `choice` node `a` of the program `P` may fail. -/
def failAt (P : Program) (a : DConf) : FailAt :=
  match P.body[a.pc]? with
  | some (.eq _ _ t) =>
    match a.get t with
    | .exact _ => .label
    | .ge _ => .ge
  | _ => .past

/-- The successors of a node past the end of a graph of `N` nodes: they did not fit the budget. -/
def unknownSuccs (N : Nat) : GKind → Nat
  | .halt => 0
  | .read i j => (if N ≤ i then 1 else 0) + (if N ≤ j then 1 else 0)
  | .choice js _ => js.countP (N ≤ ·)

/-- The value is known only as a lower bound (the cap was hit). -/
def isGe : DVal → Bool
  | .ge _ => true
  | .exact _ => false

/-- The data-mode graph that the charger builds from a configuration (`bBuild`, as `mkTable`),
and what came of its bounds. -/
structure Diag where
  /-- The nodes. -/
  nodes : Nat
  /-- The edges to a node that did not fit the budget (value unknown). -/
  unknown : Nat
  /-- The nodes with a register known only as `≥` the cap. -/
  geNodes : Nat
  /-- The `choice` nodes that may fail, by `FailAt`: target `≥`, exact bad label, past the end. -/
  failGe : Nat
  /-- See `failGe`. -/
  failLabel : Nat
  /-- See `failGe`. -/
  failPast : Nat
  /-- The graph passes `DGraph.ok`. -/
  ok : Bool
  /-- The lower iteration reached a fixed point within its sweeps. -/
  loConv : Bool
  /-- The upper iteration reached a fixed point within its sweeps. -/
  hiConv : Bool
  /-- The upper bound passed `hiOk` (else it fell back to `potD`). -/
  hiOk : Bool
  /-- `dataBound` at the configuration, per unit of weight. -/
  bound : Nat × Nat
  /-- How `sureCharge` went. -/
  sure : SureSt
  /-- The charges with the parameters of `probeParams`, if probed. -/
  probes : List (Nat × Nat)
  /-- The runs on random data, if sampled. -/
  sample : Option Sample.SampleResult := none
  deriving Inhabited

/-- The charge per unit of weight: `bound`, or `(potD, potD)` where `sureCheck` held. -/
def Diag.charge (d : Diag) : Nat × Nat := if d.sure == .held then (potD, potD) else d.bound

/-- The diagnosis of the charger with the parameters `prm`, the gate `gate` and the slack `slack`
of `sureCharge` at the configuration `c` of `P`, with the charges for each of `probes`. -/
def diagnose (prm : DBParams) (gate : Program → Bool) (slack : Nat) (probes : List DBParams)
    (P : Program) (c : Config) : Diag :=
  let a0 := DConf.ofConcrete prm.cap c.pc c.regs
  let G := (bBuild P prm.cap prm.budget a0).1
  let N := G.nodes.size
  let ok := G.ok P prm.cap
  let lo := G.loIter prm.loRounds (Array.replicate N 0)
  let hi := G.hiIter prm.hiRounds (G.reach.map fun b => if b then potD else 0)
  let hiOk := G.hiOk hi
  let fails := (List.range N).filterMap fun i =>
    match G.kinds[i]?, G.nodes[i]? with
    | some (.choice _ true), some a => some (failAt P a)
    | _, _ => none
  let bound := if ok then
      (lo.getD 0 0, (G.relHi P prm lo (if hiOk then hi else #[])).getD 0 potD) else (0, potD)
  let sure :=
    if ¬(bound.1 < potD ∧ potD ≤ bound.1 + slack) then
      if bound.1 < potD ∧ bound.2 = potD ∧ sureCheck P prm c.pc c.regs then .slack else .far
    else if !gate P then .gated
    else if sureCheck P prm c.pc c.regs then .held
    else .missed
  { nodes := N
    unknown := G.kinds.foldl (fun n k => n + unknownSuccs N k) 0
    geNodes := G.nodes.foldl (fun n a => if a.regs.any isGe then n + 1 else n) 0
    failGe := fails.count .ge
    failLabel := fails.count .label
    failPast := fails.count .past
    ok := ok
    loConv := !(G.loSweepW (fun _ => potD) N lo false).2
    hiConv := !(G.hiSweepF N hi false).2
    hiOk := hiOk
    bound := bound
    sure := sure
    probes := probes.map fun q =>
      sureCharge P q (fun _ => true) slack c (dataBound P q c.pc c.regs) }

/-- The parameters of `--probe`: `dbDefault` with the cap 2 and 4 times larger, and 4 times the
budget and the sweeps. -/
def probeParams : List DBParams :=
  [2, 4].map fun k =>
    { cap := k * dbDefault.cap, budget := 4 * dbDefault.budget,
      loRounds := 4 * dbDefault.loRounds, hiRounds := 4 * dbDefault.hiRounds }

/-- `diagnose` with the charger of `u2-run` at depth `R` (`u2ChargerAt R`), probing if `probe`,
and with `samples` runs on random data if it is positive. -/
def u2Diagnose (R : Nat) (probe : Bool) (samples : Nat) (P : Program) (c : Config) : Diag :=
  let d := diagnose (dbAt R) (sureGate R) 1 (if probe then probeParams else []) P c
  if samples == 0 then d else { d with sample := some (Sample.sampleHalt P c samples 1000 1000 2026) }

/-- How a configuration's sampled interval compares with its charge. -/
inductive Verdict where
  /-- Not sampled. -/
  | none
  /-- The sampled interval is below the lower charge or above the upper one. -/
  | outside
  /-- No run halted, yet the upper charge is positive. -/
  | dead
  /-- Every run halted, yet the lower charge is below `potD`. -/
  | sure
  /-- The sampled interval meets the charge. -/
  | inside
  deriving DecidableEq, Inhabited

/-- The verdicts, in the order of `Verdict.idx`. -/
def verdicts : List Verdict := [.none, .outside, .dead, .sure, .inside]

/-- The index of a verdict in `verdicts`. -/
def Verdict.idx : Verdict → Nat
  | .none => 0 | .outside => 1 | .dead => 2 | .sure => 3 | .inside => 4

/-- A short name of the verdict. -/
def Verdict.tag : Verdict → String
  | .none => "-" | .outside => "OUTSIDE" | .dead => "dead?" | .sure => "sure?" | .inside => "inside"

/-- The verdict of a diagnosis: its sample against `Diag.charge` per unit of weight. -/
def Diag.verdict (d : Diag) : Verdict :=
  match d.sample with
  | none => .none
  | some s =>
    let (l, h) := if d.sure == .held then (potD, potD) else d.bound
    let (sl, sh) := s.ci
    if sh < l.toFloat / potD.toFloat || sl > h.toFloat / potD.toFloat then .outside
    else if s.halts == 0 && h > 0 then .dead
    else if s.halts == s.samples && s.samples > 0 && l < potD then .sure
    else .inside

/-- The cause of a data leaf's width, the first that holds in this order. -/
inductive Cause where
  /-- The lower end is within the slack of `potD` (the mass may be 1, rounded down) and
  `sureGate` does not hold. -/
  | sureGated
  /-- The lower end is within the slack and `sureCheck` failed. -/
  | sureMissed
  /-- The lower end is below the slack, but `sureCheck` holds: the mass is 1, rounded down by
  more than the slack. -/
  | sureSlack
  /-- The graph fails `DGraph.ok` (never expected). -/
  | graph
  /-- The budget was hit: some successor is unknown. -/
  | budget
  /-- A choice may fail at an `=` whose target is known only as `≥` the cap. -/
  | failGe
  /-- A choice may fail at an `=` whose target is exactly a label past the program. -/
  | failLabel
  /-- A choice may fail past the last instruction. -/
  | failPast
  /-- A bound did not reach its fixed point within its sweeps. -/
  | rounds
  /-- The upper bound failed `hiOk` and fell back to `potD`. -/
  | hiCheck
  /-- None of these: the width comes from the abstraction (the minimum and maximum at a choice
  over values `≥` the cap) or is intrinsic. -/
  | unexplained
  deriving DecidableEq, Inhabited, Repr

/-- The causes, in the order of `Cause.idx`. -/
def causes : List Cause :=
  [.sureGated, .sureMissed, .sureSlack, .graph, .budget, .failGe, .failLabel, .failPast, .rounds,
    .hiCheck, .unexplained]

/-- The index of a cause in `causes`. -/
def Cause.idx : Cause → Nat
  | .sureGated => 0 | .sureMissed => 1 | .sureSlack => 2 | .graph => 3 | .budget => 4
  | .failGe => 5 | .failLabel => 6 | .failPast => 7 | .rounds => 8 | .hiCheck => 9
  | .unexplained => 10

/-- A short name of the cause. -/
def Cause.tag : Cause → String
  | .sureGated => "sure-gated" | .sureMissed => "sure-missed" | .sureSlack => "sure-slack"
  | .graph => "graph"
  | .budget => "budget" | .failGe => "fail-ge" | .failLabel => "fail-label"
  | .failPast => "fail-past" | .rounds => "rounds" | .hiCheck => "hi-check"
  | .unexplained => "none"

/-- The cause of the width of a leaf with the diagnosis `d`. -/
def Diag.cause (d : Diag) : Cause :=
  match d.sure with
  | .gated => .sureGated
  | .missed => .sureMissed
  | .slack => .sureSlack
  | .far | .held =>
    if !d.ok then .graph
    else if d.unknown > 0 then .budget
    else if d.failGe > 0 then .failGe
    else if d.failLabel > 0 then .failLabel
    else if d.failPast > 0 then .failPast
    else if !(d.loConv && d.hiConv) then .rounds
    else if !d.hiOk then .hiCheck
    else .unexplained

/-- `b` as `1` or `0`. -/
def bit (b : Bool) : String := if b then "1" else "0"

/-- The registers, separated by commas. -/
def regsText (regs : List Nat) : String := ",".intercalate (regs.map toString)

/-- The TSV fields of a diagnosis, after the configuration, with `same` when its charge is the
leaf's. -/
def Diag.tsv (d : Diag) (same : Bool) : String :=
  let pr := (List.range probeParams.length).map fun i =>
    match d.probes[i]? with
    | some (l, h) => s!"{l}\t{h}"
    | none => "-\t-"
  let sm := match d.sample with
    | some s =>
      [toString s.samples, toString s.halts, toString s.loops, toString s.fatal,
        toString s.undecided, fmtF s.ci.1 4, fmtF s.ci.2 4]
    | none => sampleHeader.map fun _ => "-"
  "\t".intercalate ([d.cause.tag, toString d.nodes, toString d.unknown, toString d.geNodes,
    toString d.failGe, toString d.failLabel, toString d.failPast, bit d.loConv, bit d.hiConv,
    bit d.hiOk, d.sure.tag, bit same] ++ pr ++ sm ++ [d.verdict.tag])
where
  /-- The TSV columns of the sample. -/
  sampleHeader : List String := ["samples", "s_halt", "s_loop", "s_fatal", "s_undec", "s_lo", "s_hi"]

/-- The TSV columns of `Diag.tsv`, after `pc` and `regvals`. -/
def diagHeader : List String :=
  ["cause", "nodes", "unknown", "ge_nodes", "fail_ge", "fail_label", "fail_past", "lo_conv",
    "hi_conv", "hi_ok", "sure", "same"] ++
    ((List.range probeParams.length).flatMap fun i => [s!"probe{i + 1}_lower", s!"probe{i + 1}_pot"]) ++
    Diag.tsv.sampleHeader ++ ["verdict"]

/-- A leaf: its kind, text (last symbol first), data bits (last first), bits left and charges, in
units of `2^{-R} / potD`, and the parser mode and the registers at it (`.data []` and the
program's registers past the text); for a data leaf, its program and configuration and their
diagnosis. -/
structure Rec where
  /-- The kind. -/
  kind : Kind
  /-- The symbols of the text, last first. -/
  rpath : List Nat
  /-- The data bits, last first. -/
  rdata : List Bool
  /-- The bits left. -/
  bits : Nat
  /-- The lower charge. -/
  lo : Nat
  /-- The upper charge. -/
  hi : Nat
  /-- The parser mode. -/
  mode : Mode := .data []
  /-- The registers. -/
  nregs : Nat := 0
  /-- The program and the configuration of a data leaf. -/
  site : Option (Program × Config) := none
  /-- The diagnosis of a data leaf. -/
  diag : Option Diag := none
  deriving Inhabited

/-- The width of a leaf. -/
def Rec.width (r : Rec) : Nat := r.hi - r.lo

/-- A leaf's charges per unit of its weight `2^bits` (in units of `1 / potD`): for open text,
`leafLo` and `pot`; for data leaves, the data bounds; for undecided runs, `0` and `potD`. -/
def Rec.perUnit (r : Rec) : Nat × Nat := (r.lo / 2 ^ r.bits, r.hi / 2 ^ r.bits)

/-- Where a leaf stopped: open text at the threshold (4 bits left or more) or at the depth (fewer
than 4, no symbol fits), a data leaf at the depth (no bits left), as narrow (its bounds at most one
unit apart) or at the data threshold, a run at the fuel. -/
def Rec.stop (r : Rec) : String :=
  match r.kind with
  | .text => if r.bits ≥ 4 then "threshold" else "depth"
  | .zero => "depth"
  | .cut => if r.perUnit.2 ≤ r.perUnit.1 + 1 then "narrow" else "threshold"
  | .run | .undec => "fuel"

/-- A data leaf (no bits left, not split, or a run charged by `dataBound`). -/
def Rec.isData (r : Rec) : Bool := r.kind == .zero || r.kind == .cut || r.kind == .run

/-- `x` is wider than `y` for its weight, or as wide and wider. -/
def Rec.relGt (x y : Rec) : Bool :=
  let a := x.width * 2 ^ y.bits
  let b := y.width * 2 ^ x.bits
  a > b || (a == b && x.width > y.width)

/-- The leaf of an event, if it is one with charges. -/
def leafOf : Ev → Option Rec
  | .text c s _ lo hi => some ⟨.text, c.rpath, c.rdata, c.bits, lo, hi, s.mode, s.nregs, none, none⟩
  | .data c P cf k lo hi =>
    some
      { kind := match k with | .zero => .zero | .cut => .cut | .run => .run
        rpath := c.rpath
        rdata := c.rdata
        bits := c.bits
        lo := lo
        hi := hi
        nregs := P.nregs
        site := some (P, cf) }
  | .undec c P w => some ⟨.undec, c.rpath, c.rdata, c.bits, 0, potD * w, .data [], P.nregs, none, none⟩
  | _ => none

/-- What the walk of one job collects. -/
structure Acc where
  /-- The leaves with a positive width. -/
  recs : Array Rec := #[]
  /-- The complete programs: the text (last symbol first), the width of their leaves and the
  number of leaves with a positive width. -/
  progs : Array (List Nat × Nat × Nat) := #[]
  /-- The tally of every event. -/
  tally : Tally := 0
  /-- The leaves whose upper charge is below the lower one. -/
  neg : Nat := 0

/-- The observer of `u2-gap`. -/
def obs (a : Acc) (e : Ev) : Acc :=
  let a := { a with tally := a.tally + e.tally }
  match e with
  | .prog c _ => { a with progs := a.progs.push (c.rpath, 0, 0) }
  | _ =>
    match leafOf e with
    | none => a
    | some r =>
      let a := if r.hi < r.lo then { a with neg := a.neg + 1 } else a
      if r.lo < r.hi then
        let a := { a with recs := a.recs.push r }
        if r.kind != .text then
          { a with progs := a.progs.modify (a.progs.size - 1) fun (p, w, n) => (p, w + r.width, n + 1) }
        else a
      else a

/-- The key of a data leaf's program and configuration: the text (last symbol first), the label
and the registers. -/
abbrev SiteKey := List Nat × Nat × List Nat

/-- The data leaves with a positive width at one program and configuration. -/
structure Group where
  /-- The leaves. -/
  leaves : Nat
  /-- Their width. -/
  width : Nat
  /-- The diagnosis at the configuration. -/
  diag : Diag
  deriving Inhabited

/-- The diagnosis of the data leaves of `recs` with the charger at depth `R`, one `u2Diagnose`
per program and configuration, and their groups. -/
def diagRecs (R : Nat) (probe : Bool) (samples : Nat) (recs : Array Rec) :
    Array Rec × Std.HashMap SiteKey Group :=
  recs.foldl (init := (#[], {})) fun (rs, m) r =>
    match r.site with
    | some (P, c) =>
      let k : SiteKey := (r.rpath, c.pc, c.regs.toList)
      let (d, m) := match m[k]? with
        | some g => (g.diag, m.insert k { g with leaves := g.leaves + 1, width := g.width + r.width })
        | none =>
          let d := u2Diagnose R probe samples P c
          (d, m.insert k ⟨1, r.width, d⟩)
      (rs.push { r with diag := some d }, m)
    | none => (rs.push r, m)

/-- The result of one job: its leaves (all of them, or none when not kept), its `top` widest
leaves and programs, the widths and leaves by kind, its tally and its leaves with `hi < lo`. -/
structure JobGap where
  /-- The data leaves by program and configuration. -/
  groups : Array (SiteKey × Group)
  /-- All the leaves with a positive width, if kept. -/
  recs : Array Rec
  /-- The widest leaves. -/
  top : Array Rec
  /-- The data leaves widest for their weight (`Rec.relGt`). -/
  topRel : Array Rec
  /-- The programs with the widest leaves. -/
  progs : Array (List Nat × Nat × Nat)
  /-- Per text length in symbols: the programs with a positive width and their width. -/
  progsByLen : Array (Nat × Nat)
  /-- Per kind (`Kind.idx`): the leaves and their width. -/
  byKind : Array (Nat × Nat)
  /-- Per bits left: the leaves and their width. -/
  byBits : Array (Nat × Nat)
  /-- Per length in `prefixLens`, the width of the leaves below each text prefix of that many
  symbols (first symbol first). -/
  byPrefix : Array (Std.HashMap (List Nat) Nat)
  /-- The tally of the job. -/
  tally : Tally
  /-- The leaves with `hi < lo`. -/
  neg : Nat

/-- What the walk of the job `j` of `u2-run R t td` (fuel `fuel`) collects. -/
def jobAcc (R t td fuel : Nat) (j : Job) : Acc := u2JobO obs fuel (u2Thresh R t) (u2Thresh R td) j {}

/-- The prefix lengths, in symbols, by which `u2-gap` sums the widths. -/
def prefixLens : List Nat := [3, 5, 8]

/-- Add `n` leaves of width `w` at `i`, growing `a` as needed. -/
def addAt (a : Array (Nat × Nat)) (i : Nat) (nw : Nat × Nat) : Array (Nat × Nat) :=
  let a := if i < a.size then a else a ++ Array.replicate (i + 1 - a.size) (0, 0)
  a.modify i fun (n, x) => (n + nw.1, x + nw.2)

/-- The walk of the job `j` of `u2-run R t td` (fuel `fuel`), with its data leaves diagnosed
(`diagRecs`, probed if `probe`, sampled `samples` times), keeping all its leaves when `keep`
holds. -/
def gapJob (R t td fuel top : Nat) (keep probe : Bool) (samples : Nat) (j : Job) : JobGap :=
  let a := jobAcc R t td fuel j
  let (recs, groups) := diagRecs j.depth probe samples a.recs
  let a := { a with recs }
  let byKind := a.recs.foldl (init := Array.replicate kinds.length (0, 0)) fun k r =>
    k.modify r.kind.idx fun (n, w) => (n + 1, w + r.width)
  let byBits := a.recs.foldl (init := #[]) fun k r => addAt k r.bits (1, r.width)
  let byPrefix := prefixLens.toArray.map fun L =>
    a.recs.foldl (init := ({} : Std.HashMap (List Nat) Nat)) fun m r =>
      let p := r.rpath.reverse.take L
      m.insert p (m.getD p 0 + r.width)
  let top' := (a.recs.qsort fun x y => x.width > y.width).extract 0 top
  let topRel := ((a.recs.filter (·.isData)).qsort Rec.relGt).extract 0 top
  let wide := a.progs.filter (·.2.1 > 0)
  let progs := (wide.qsort fun x y => x.2.1 > y.2.1).extract 0 top
  let progsByLen := wide.foldl (init := #[]) fun k (p, w, _) => addAt k p.length (1, w)
  { groups := groups.toArray, recs := if keep then a.recs else #[], top := top', topRel, progs,
    progsByLen, byKind, byBits,
    byPrefix, tally := a.tally, neg := a.neg }

/-- The text of the symbols `p`, first first. -/
def pathText (p : List Nat) : String :=
  Text.toString (p.map fun c => ⟨c % 16, Nat.mod_lt _ (by decide)⟩)

/-- The text of the symbols `rp`, last first. -/
def textOf (rp : List Nat) : String := pathText rp.reverse

/-- The data bits `rd`, last first. -/
def dataOf (rd : List Bool) : String := String.ofList (rd.reverse.map fun b => if b then '1' else '0')

/-- `x` in units of `2^{-R}` from units of `2^{-R} / potD`. -/
def u (x : Nat) : Float := x.toFloat / potD.toFloat

/-- The symbol of the instruction. -/
def opChar : Op → Char
  | .eq => '=' | .set => '&' | .add => '+' | .read => '!'

/-- A parser mode: the instruction in progress with `R` for each finished operand and the token
in progress (`·` none, a name, `0`, or `1…` for a constant), `idle` or `data`. -/
def modeKey : Mode → String
  | .idle => "idle"
  | .data _ => "data"
  | .ops op args tok =>
    let t := match tok with
      | .none => "·"
      | .name v => Text.toString ((nameDigits v).map letterCode)
      | .num _ z => if z then "0" else "1…"
    String.ofList [opChar op] ++ String.join (args.map fun _ => "R,") ++ t

/-- The columns of the TSV. -/
def tsvHeader : String :=
  "\t".intercalate (["kind", "width", "lo", "hi", "bits_left", "data", "text", "mode", "regs",
    "pot", "lower", "stop", "pc", "regvals"] ++ diagHeader)

/-- The TSV line of a leaf, with `-` in the columns of the diagnosis where it has none. -/
def Rec.tsv (r : Rec) : String :=
  let site := match r.site with
    | some (_, c) => s!"{c.pc}\t{regsText c.regs.toList}"
    | none => "-\t-"
  let diag := match r.diag with
    | some d => d.tsv (d.charge == r.perUnit)
    | none => "\t".intercalate (diagHeader.map fun _ => "-")
  s!"{r.kind.tag}\t{r.width}\t{r.lo}\t{r.hi}\t{r.bits}\t{dataOf r.rdata}\t{textOf r.rpath}\t{modeKey r.mode}\t{r.nregs}\t{r.perUnit.2}\t{r.perUnit.1}\t{r.stop}\t{site}\t{diag}"

/-- The cause of a leaf, `-` if it has no diagnosis. -/
def Rec.causeTag (r : Rec) : String := (r.diag.map (·.cause.tag)).getD "-"

/-- The report of `u2-gap` on the data leaves by cause, from their groups by program and
configuration `gs`, with `total` the width of all leaves and `dataW` that of the data leaves; it
tells whether the causes' widths sum to `dataW`. -/
def diagReport (R top : Nat) (total : Nat) (gs : Std.HashMap SiteKey Group) (dataW : Nat) :
    IO Bool := do
  let gs := gs.toArray
  let share (w : Nat) := pct w.toFloat total.toFloat
  let wd (w : Nat) := s!"{pad 10 (fmtF (u w) 2)} {pad 15 (toString w)}"
  let wu := s!"width (units 2^-{R}, then 2^-{R} / {potD})"
  let byCause := gs.foldl (init := Array.replicate causes.length (0, 0, 0)) fun a (_, g) =>
    a.modify g.diag.cause.idx fun (c, n, w) => (c + 1, n + g.leaves, w + g.width)
  let sumW := byCause.foldl (· + ·.2.2) 0
  IO.println s!"data leaves by cause (the first that holds at the leaf's configuration, for the charger of u2-run from there): configurations, leaves, {wu}, share of the data leaves, share of the gap"
  for c in causes do
    let (k, n, w) := byCause[c.idx]!
    if k > 0 then
      IO.println s!"  {pad 11 c.tag} {pad 7 (toString k)} {pad 9 (toString n)} {wd w} {pad 7 (pct w.toFloat sumW.toFloat)} {pad 7 (share w)}"
  let ok := sumW == dataW
  IO.println s!"check: the causes' widths {if ok then "sum to" else "DO NOT sum to"} the width of the data leaves, {dataW}"
  let byProg := gs.foldl (init := ({} : Std.HashMap (List Nat × Nat) (Nat × Nat × Nat)))
    fun m ((rp, _, _), g) =>
      let k := (rp, g.diag.cause.idx)
      let (c, n, w) := m.getD k (0, 0, 0)
      m.insert k (c + 1, n + g.leaves, w + g.width)
  let progs := byProg.toArray.qsort fun x y => x.2.2.2 > y.2.2.2
  let k := min top 5
  IO.println s!"the {k} programs per cause with the widest data leaves: {wu}, share of the gap, configurations, leaves, text"
  for c in causes do
    let ps := (progs.filter (·.1.2 == c.idx)).extract 0 k
    if !ps.isEmpty then
      IO.println s!"  {c.tag}"
      for ((rp, _), (cs, n, w)) in ps do
        IO.println s!"    {wd w} {pad 7 (share w)} {pad 6 (toString cs)} {pad 7 (toString n)}  {textOf rp}"
  let tops := (gs.qsort fun x y => x.2.width > y.2.width).extract 0 top
  let f (q : Nat × Nat) := s!"{fmtF (q.1.toFloat / potD.toFloat) 6}+{q.2 - q.1}"
  let probes := if gs.all (·.2.diag.probes.isEmpty) then "" else
    String.join (probeParams.map fun q =>
      s!", the same at cap {q.cap}, budget {q.budget} and {q.loRounds} sweeps, sureCheck ungated")
  IO.println s!"the {tops.size} of {gs.size} programs and configurations with the widest data leaves: {wu}, share of the gap, leaves, cause, nodes, unknown edges, nodes with a register ≥ cap, choices that may fail (ge/label/past), lo and hi converged, hiOk, sure, lower per unit + width per unit (units 1/{potD}){probes}, text, pc, registers"
  for ((rp, pc, regs), g) in tops do
    let d := g.diag
    let pr := String.join (d.probes.map fun q => s!" {pad 12 (f q)}")
    let sm := match d.sample with
      | some s => s!" {pad 17 s!"[{fmtF s.ci.1 4}, {fmtF s.ci.2 4}]"} {pad 7 d.verdict.tag}"
      | none => ""
    IO.println s!"  {wd g.width} {pad 7 (share g.width)} {pad 6 (toString g.leaves)} {pad 11 d.cause.tag} {pad 5 (toString d.nodes)} {pad 4 (toString d.unknown)} {pad 5 (toString d.geNodes)} {pad 8 s!"{d.failGe}/{d.failLabel}/{d.failPast}"} {bit d.loConv}{bit d.hiConv} {bit d.hiOk} {pad 6 d.sure.tag} {pad 12 (f d.charge)}{pr}{sm}  {textOf rp} pc {pc} [{regsText regs}]"
  if gs.any (·.2.diag.sample.isSome) then
    let byV := gs.foldl (init := Array.replicate verdicts.length (0, 0, 0)) fun a (_, g) =>
      a.modify g.diag.verdict.idx fun (c, n, w) => (c + 1, n + g.leaves, w + g.width)
    IO.println s!"data leaves by the sampled 95% interval against the charge (OUTSIDE: below or above it; dead?: no run halted, upper charge positive; sure?: every run halted, lower charge below 1): configurations, leaves, {wu}, share of the data leaves, share of the gap"
    for v in verdicts do
      let (k, n, w) := byV[v.idx]!
      if k > 0 then
        IO.println s!"  {pad 8 v.tag} {pad 7 (toString k)} {pad 9 (toString n)} {wd w} {pad 7 (pct w.toFloat sumW.toFloat)} {pad 7 (share w)}"
    let out := gs.filter (·.2.diag.verdict == .outside)
    for ((rp, pc, regs), g) in out.extract 0 top do
      IO.println s!"  OUTSIDE: {textOf rp} pc {pc} [{regsText regs}] charge {f g.diag.charge}, sampled {repr g.diag.sample}"
  return ok

/-- `u2-gap`: see the module docstring. -/
def gapCmd (R t td top : Nat) (file : String) (slices : Nat) (cache : String) (probe : Bool)
    (samples : Nat) : IO UInt32 := do
  let fuel := 1000
  let m : ChunkGen.ChunkCert := ⟨"", fuel, R, t, td, slices⟩
  let (some p, _) ← Run.obtainPlan m (← Run.openCache cache) false
    | throw (IO.userError "no frontier")
  let splits := p.splits
  let jobs := runOrder (u2Jobs splits R)
  IO.println s!"u2-gap depth {R}, t {t}, td {td}: the leaves of the {jobs.length} jobs of u2-run {R} {t} {td} (u2ChunkSplits {fuel} {R} {t} {td} {p.share}; untrusted)"
  (← IO.getStdout).flush
  let t0 ← IO.monoMsNow
  let keep := file != ""
  let res := (parMap (fun j => gapJob R t td fuel top keep probe samples (freshJob j)) jobs).toArray
  let tally := res.foldl (· + ·.tally) 0
  let byKind := res.foldl (init := Array.replicate kinds.length (0, 0)) fun k g =>
    (k.zip g.byKind).map fun ((n, w), (n', w')) => (n + n', w + w')
  let neg := res.foldl (· + ·.neg) 0
  IO.println s!"walked in {(← IO.monoMsNow) - t0} ms"
  let run := u2RunValue fuel (u2Thresh R t) (u2Thresh R td) R splits
  let lo := tally.lo potD
  let hi := tally.hi potD
  let total := byKind.foldl (· + ·.2) 0
  let exact := tally.hiS potD - tally.loS potD
  IO.println s!"{lo} / 2^{R} ≤ Ω_U2 ≤ {hi} / 2^{R}: gap {hi - lo} / 2^{R}; the leaves' widths sum to {fmtF (u total) 2} / 2^{R} (the gap before rounding)"
  let okRun := tally.weights == run.weights
  let okSum := total == exact && neg == 0
  IO.println s!"check: the walk's tally {if okRun then "equals" else "DIFFERS FROM"} that of u2-run ({run.lo potD} ≤ {run.hi potD}); the widths {if okSum then "sum to" else "DO NOT sum to"} hiS − loS = {exact}{if neg > 0 then s!" ({neg} leaves with hi < lo)" else ""}"
  IO.println s!"by kind: leaves with a positive width, width (units 2^-{R}), share of the gap"
  for k in kinds do
    let (n, w) := byKind[k.idx]!
    IO.println s!"  {pad 42 k.name} {pad 9 (toString n)} {pad 12 (fmtF (u w) 1)} {pad 7 (pct w.toFloat total.toFloat)}"
  let byBits := res.foldl (init := #[]) fun k g =>
    (List.range g.byBits.size).foldl (init := k) fun k i => addAt k i g.byBits[i]!
  IO.println s!"by bits left: leaves, width, share"
  for i in [0:byBits.size] do
    let (n, w) := byBits[i]!
    if n > 0 then
      IO.println s!"  {pad 3 (toString i)} {pad 9 (toString n)} {pad 12 (fmtF (u w) 1)} {pad 7 (pct w.toFloat total.toFloat)}"
  for L in prefixLens, li in [0:prefixLens.length] do
    let m := res.foldl (init := ({} : Std.HashMap (List Nat) Nat)) fun m g =>
      (g.byPrefix[li]!).fold (init := m) fun m p w => m.insert p (m.getD p 0 + w)
    let ps := m.toArray.qsort fun x y => x.2 > y.2
    IO.println s!"the {min top ps.size} of {ps.size} text prefixes of {L} symbols with the widest leaves below them: width, share, prefix"
    for (p, w) in ps.extract 0 top do
      IO.println s!"  {pad 10 (fmtF (u w) 1)} {pad 7 (pct w.toFloat total.toFloat)}  {textOf p.reverse}"
  let tops := (res.flatMap (·.top)).qsort fun x y => x.width > y.width
  IO.println s!"the {top} widest leaves: width, share, kind, cause, bits left, lo, hi (units 2^-{R}), text [data bits]"
  for r in tops.extract 0 top do
    let d := if r.rdata.isEmpty then "" else s!" [{dataOf r.rdata}]"
    IO.println s!"  {pad 10 (fmtF (u r.width) 1)} {pad 6 (pct r.width.toFloat total.toFloat)} {pad 7 r.kind.tag} {pad 11 r.causeTag} {pad 3 (toString r.bits)} {pad 10 (fmtF (u r.lo) 1)} {pad 10 (fmtF (u r.hi) 1)}  {textOf r.rpath}{d}"
  let rel := (res.flatMap (·.topRel)).qsort Rec.relGt
  IO.println s!"the {top} data leaves widest for their weight 2^bits: width / weight (units 1/{potD}), lower / weight, upper / weight (units 1), width (units 2^-{R} / {potD}), kind, stop, cause, bits left, text [data bits]"
  for r in rel.extract 0 top do
    let f (x : Nat) := fmtF (x.toFloat / potD.toFloat) 6
    let (l, h) := r.perUnit
    IO.println s!"  {pad 10 (toString (h - l))} {pad 8 (f l)} {pad 8 (f h)} {pad 16 (toString r.width)} {pad 7 r.kind.tag} {pad 9 r.stop} {pad 11 r.causeTag} {pad 3 (toString r.bits)}  {textOf r.rpath} [{dataOf r.rdata}]"
  let okDiag ← diagReport R top total ((res.flatMap (·.groups)).foldl (init := {}) fun m (k, g) =>
    match m[k]? with
    | some g' => m.insert k { g' with leaves := g'.leaves + g.leaves, width := g'.width + g.width }
    | none => m.insert k g)
    (byKind.foldl (· + ·.2) 0 - byKind[Kind.text.idx]!.2 - byKind[Kind.undec.idx]!.2)
  let progs := (res.flatMap (·.progs)).qsort fun x y => x.2.1 > y.2.1
  let pw := progs.foldl (· + ·.2.1) 0
  IO.println s!"the {top} complete programs with the widest data leaves (of {fmtF (u pw) 1} / 2^{R} in data leaves and runs): width, share of the gap, leaves, text"
  for (p, w, n) in progs.extract 0 top do
    IO.println s!"  {pad 10 (fmtF (u w) 1)} {pad 6 (pct w.toFloat total.toFloat)} {pad 6 (toString n)}  {textOf p}"
  let byLen := res.foldl (init := #[]) fun k g =>
    (List.range g.progsByLen.size).foldl (init := k) fun k i => addAt k i g.progsByLen[i]!
  IO.println s!"the complete programs with a positive width by text length: bits, programs, width, share of the gap"
  for i in [0:byLen.size] do
    let (n, w) := byLen[i]!
    if n > 0 then
      IO.println s!"  {pad 3 (toString (4 * i))} {pad 9 (toString n)} {pad 12 (fmtF (u w) 1)} {pad 7 (pct w.toFloat total.toFloat)}"
  if keep then
    let h ← IO.FS.Handle.mk file .write
    h.putStrLn s!"# u2-gap {R} {t} {td}: lo, hi and width in units of 2^-{R} / {potD}; pot and lower: hi and lo per unit of weight 2^bits_left, in units of 1 / {potD}"
    h.putStrLn tsvHeader
    for g in res do
      for r in g.recs do h.putStrLn r.tsv
    h.flush
    IO.println s!"wrote {res.foldl (· + ·.recs.size) 0} leaves to {file}"
  return if okRun && okSum && okDiag then 0 else 1

/-- The command of this module. -/
def commands : List Command := [
  { names := ["u2-gap"]
    params := [req "R", opt "t" "R", opt "td" "0"]
    flags := [opt "slices" "0", opt "cache" Run.defaultCache .str, opt "top" "30",
      opt "file" "" .str, opt "probe" "no" .str, opt "sample" "0"]
    help := "the leaves of u2-run R t td (its frontier for --slices and --cache) by their width (their share of the gap), the --top ones, by kind, by program and the data leaves by the cause of their width (--probe yes: also charged with larger caps and budgets; --sample n: also run on n random data streams and set against the charge), optionally all as TSV to --file (untrusted)"
    run := fun a => gapCmd (a.nat 0) (a.nat 1) (a.nat 2) (a.nat 5) (a.str 6) (a.nat 3) (a.str 4)
      (a.str 7 == "yes") (a.nat 8) }]

end Chaitin.U2.Gap
