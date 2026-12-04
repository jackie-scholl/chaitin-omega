module

public import Chaitin.Cli
public import Chaitin.U2.Cells

/-!
# `omega u2-table-profile`: the data tables of one cell's value

`omega u2-table-profile R CELL [--fuel 1000] [--top 10]` values the cell with the key `CELL` (as
`Cell.key` writes it in a store) at the settings of `u2-deepen` at depth `R` (`t = R`, `td = 0`),
by `jobValS` with the parts `u2Parts` wrapped (`profParts`) so that each data table that the walk
builds is built a second time and measured (`measure`): its source, its number of nodes, whether
the graph filled the node budget, the sweeps of the lower and the upper bound and whether they
settled, and the time of each phase. The walk builds a table where:

* **text**: the text check fails at an instruction boundary, where the walk takes `qOfTab` of the
  finished code (the memo of `memoAt`) or `qOf` (`qCache`); its table is that of `progQ` at its
  first read past the data (`qTableAt`), and `qCache`'s `qOf` builds only its lower end;
* **build**: the charger builds the table of a program at its first read past the data, where no
  memo hands it one (`exploreDataM`);
* **rebuild**: the charger meets a configuration outside its table and builds a new one.

A table's key is a hash of the program, `pc` and registers it starts from, so that tables of the
same graph share it whatever their source. The measuring runs in `probe`, which is the identity in
the logic and runs an action first at run time (`probeImpl`, by `implemented_by`), so the wrapped
parts compute the tally of `u2Parts` (`ChaitinTest/U2/TableProfile.lean` checks it against
`Cell.val`). The times are of the second build, so the walk itself takes about the total less the
measured time. Untrusted CLI code: no proof and no certificate uses it.
-/

@[expose] public section

namespace Chaitin.U2.TableProfile

open Chaitin.U2 Chaitin.Cli

/-! ### Measuring -/

/-- Where the walk builds a table (see the module docstring). -/
inductive Source where
  /-- A text check that fails at an instruction boundary (`qOfTab` or `qOf`). -/
  | text
  /-- The charger's table at a program's first read past the data. -/
  | build
  /-- The charger's table at a configuration outside its table. -/
  | rebuild
  deriving BEq, Repr, Inhabited

/-- The name of a source. -/
def Source.name : Source → String
  | .text => "text"
  | .build => "build"
  | .rebuild => "rebuild"

/-- The measurements of one table. -/
structure TableStat where
  /-- Where the walk built it. -/
  src : Source
  /-- A hash of the program, `pc` and registers it starts from. -/
  key : UInt64
  /-- Whether there is a table: a failing text check whose `qOf` takes no `dataLo` has none. -/
  table : Bool := true
  /-- The nodes of the graph. -/
  nodes : Nat := 0
  /-- Whether the graph filled the node budget. -/
  full : Bool := false
  /-- Whether the graph passed its check (`DGraph.ok`, skipped where the budget is positive);
  without it there are no sweeps. -/
  ok : Bool := false
  /-- The sweeps of the lower bound. -/
  loSweeps : Nat := 0
  /-- Whether the last of them changed nothing (else it stopped at `loRounds`). -/
  loDone : Bool := false
  /-- The sweeps of the upper bound. -/
  hiSweeps : Nat := 0
  /-- Whether the upper bound passed `DGraph.hiOk`. -/
  hiOk : Bool := false
  /-- The time of the graph and its check, in ns. -/
  nsBuild : Nat := 0
  /-- The time of the lower bound, in ns. -/
  nsLo : Nat := 0
  /-- The time of the reachability, the upper bound and its check, in ns. -/
  nsHi : Nat := 0
  deriving Inhabited

/-- The time of a table, in ns. -/
def TableStat.ns (s : TableStat) : Nat := s.nsBuild + s.nsLo + s.nsHi

/-- `loIter`, also giving the sweeps it took and whether the last changed nothing. -/
def loCount (G : DGraph) : Nat → Nat → Array Nat → Array Nat × Nat × Bool
  | 0, k, v => (v, k, false)
  | n + 1, k, v =>
    match G.loSweepW (fun _ => potD) G.nodes.size v false with
    | (v', true) => loCount G n (k + 1) v'
    | (v', false) => (v', k + 1, true)

/-- `hiIter`, also giving the sweeps it took. -/
def hiCount (G : DGraph) : Nat → Nat → Array Nat → Array Nat × Nat
  | 0, k, v => (v, k)
  | n + 1, k, v =>
    match G.hiSweepF G.nodes.size v false with
    | (v', true) => hiCount G n (k + 1) v'
    | (v', false) => (v', k + 1)

/-- The key of the table of `P` from `(pc, regs)`. -/
def tableKey (P : Program) (pc : Nat) (regs : Array Nat) : UInt64 :=
  mixHash (hash (reprStr P.body)) (mixHash (hash pc) (hash regs))

/-- Builds the table of `mkTableF` of `P` from `(pc, regs)` again, phase by phase, and measures it. -/
def measure (src : Source) (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) :
    IO TableStat := do
  let a0 := DConf.ofConcrete prm.cap pc regs
  let t0 ← IO.monoNanosNow
  let (G, _) ← IO.lazyPure fun _ => bBuild P prm.cap prm.budget a0
  let ok ← IO.lazyPure fun _ => 0 < prm.budget || G.ok P prm.cap
  let t1 ← IO.monoNanosNow
  let n := G.nodes.size
  let base : TableStat :=
    { src := src, key := tableKey P pc regs, nodes := n, full := decide (prm.budget ≤ n)
      ok := ok, nsBuild := t1 - t0 }
  if !ok then return base
  let (_, ls, ld) ← IO.lazyPure fun _ =>
    loCount G prm.loRounds 0 (Array.replicate G.nodes.size 0)
  let t2 ← IO.monoNanosNow
  let (hi, hs) ← IO.lazyPure fun _ =>
    hiCount G prm.hiRounds 0 (G.reach.map fun b => if b then potD else 0)
  let hok ← IO.lazyPure fun _ => G.hiOk hi
  let t3 ← IO.monoNanosNow
  return { base with loSweeps := ls, loDone := ld, hiSweeps := hs, hiOk := hok
                     nsLo := t2 - t1, nsHi := t3 - t2 }

/-- The program and configuration of the table that `qOfTab prm B` builds, if it builds one. -/
def qTableAt (B : List Instr) : Option (Program × Config) :=
  let Q := progQ B
  if B.all fun i => i.regsBelow Q.nregs && i != .halt then
    match outcome Q qFuel [] with
    | .eof c => if (Q.body.toList.drop c.pc).all (!·.isEq) then none else some (Q, c)
    | _ => none
  else none

/-- The measurements of the table of `qOfTab prm B`, or a record without a table. -/
def measureText (prm : DBParams) (B : List Instr) : IO TableStat :=
  match qTableAt B with
  | some (Q, c) => measure .text Q prm c.pc c.regs
  | none => pure { src := .text, key := hash (reprStr B), table := false }

/-- Runs `act`, appending its result to `ref`, and ignores any error. -/
def record (ref : IO.Ref (Array TableStat)) (act : IO TableStat) : BaseIO Unit :=
  (do ref.modify (·.push (← act))).catchExceptions fun _ => pure ()

/-- `probe` at run time: runs `act`, then gives `x`, as the result of the action (a match on
its `Unit` result would be compiled away, and `act` with it). -/
unsafe def probeImpl {α : Type} (act : BaseIO Unit) (x : α) : α :=
  unsafeBaseIO (do act; pure x)

/-- `x`, after running `act` at run time (`probeImpl`). -/
@[implemented_by probeImpl]
def probe {α : Type} (_act : BaseIO Unit) (x : α) : α := x

/-- The parts `K`, measuring into `ref` each table that the walk with them builds (see the module
docstring); `prm` is the walk's `DBParams`. They give the same values as `K`: `probe` is the
identity. -/
def profParts (ref : IO.Ref (Array TableStat)) (prm : DBParams) (K : Parts BTable) :
    Parts BTable :=
  { K with
    chk := fun s =>
      let d := K.chk s
      if d || !s.atBoundary then d else probe (record ref (measureText prm s.done)) d
    ch := {
      build := fun P c =>
        probe (record ref (measure .build P prm c.pc c.regs)) (K.ch.build P c)
      charge := fun P tb c =>
        match tb.findC c.pc c.regs with
        | some _ => K.ch.charge P tb c
        | none => probe (record ref (measure .rebuild P prm c.pc c.regs)) (K.ch.charge P tb c) } }

/-- The value of the cell `c` at `st`, as `Cell.val`, by the walk with `profParts`: the value,
the measurements in the order the walk built the tables, and the time of the walk in ns (with
the measuring). `none` where the path does not parse. -/
def profileCell (c : Cell) (st : Settings) : IO (Option (CellVal × Array TableStat × Nat)) := do
  match c.job st with
  | none => return none
  | some j =>
    let ref ← IO.mkRef #[]
    let K := profParts ref (dbAt j.depth) (u2Parts j.depth)
    let t0 ← IO.monoNanosNow
    let t ← IO.lazyPure fun _ =>
      jobValS K slTable (dbAt j.depth) eqDefault st.fuel (u2Thresh st.R st.t) (u2Thresh st.R st.td) j
    let t1 ← IO.monoNanosNow
    return some (.ofTally j.depth t, ← ref.get, t1 - t0)

/-! ### The summary -/

/-- The time, in ns, that a cache of every table, keyed by `TableStat.key`, would have saved
over the tables `ts`: that of each table whose graph was built before. -/
def cacheSavings (ts : Array TableStat) : Nat :=
  (ts.foldl (init := (({} : Std.HashSet UInt64), 0)) fun (seen, t) s =>
    (seen.insert s.key, if seen.contains s.key then t + s.ns else t)).2

/-- `ns` in ms, to one decimal. -/
def ms (ns : Nat) : String := fmtF (ns.toFloat / 1e6) 1

/-- The label of the bucket `[2^k, 2^(k+1))` of `n`, with `0` its own. -/
def bucketOf (n : Nat) : Nat := if n == 0 then 0 else Nat.log2 n + 1

/-- The label of the bucket `bucketOf` gives. -/
def bucketText (b : Nat) : String :=
  if b == 0 then "0" else if b == 1 then "1" else s!"{2 ^ (b - 1)}-{2 ^ b - 1}"

/-- The count and the time of the tables `ts` in each bucket of `f`, in order. -/
def byBucket (f : TableStat → Nat) (ts : Array TableStat) : List (Nat × Nat × Nat) :=
  let m : Std.HashMap Nat (Nat × Nat) := ts.foldl (init := {}) fun m s =>
    let (n, t) := m.getD (bucketOf (f s)) (0, 0)
    m.insert (bucketOf (f s)) (n + 1, t + s.ns)
  (m.toList.map fun (b, n, t) => (b, n, t)).mergeSort (·.1 ≤ ·.1)

/-- The lines of the summary of the tables `ts` of a walk of `walkNs` ns, with the `top` keys of
the most time. -/
def summary (ts : Array TableStat) (walkNs top : Nat) : List String := Id.run do
  let tabs := ts.filter (·.table)
  let total := tabs.foldl (· + ·.ns) 0
  let pct (x : Nat) : String := if total == 0 then "-" else s!"{fmtF (100 * x.toFloat / total.toFloat) 1}%"
  let own := walkNs - min walkNs total
  let share := if own == 0 then "-" else s!"{fmtF (100 * total.toFloat / own.toFloat) 1}%"
  let mut out := [s!"walk {ms walkNs} ms with the measuring, {ms total} ms of it measuring tables: the walk alone about {ms own} ms, its tables about {ms total} ms of it ({share})"]
  for src in [Source.text, .build, .rebuild] do
    let xs := ts.filter (·.src == src)
    let ys := xs.filter (·.table)
    let keys : Std.HashSet UInt64 := ys.foldl (·.insert ·.key) {}
    let t := ys.foldl (· + ·.ns) 0
    let none := if src == .text then s!", {xs.size - ys.size} without a table" else ""
    out := out ++ [s!"  {src.name}: {ys.size} tables of {keys.size} graphs{none}, {ms t} ms ({pct t})"]
  let nb := tabs.foldl (· + ·.nsBuild) 0
  let nl := tabs.foldl (· + ·.nsLo) 0
  let nh := tabs.foldl (· + ·.nsHi) 0
  out := out ++ [s!"phases: graph and check {ms nb} ms ({pct nb}), lower sweeps {ms nl} ms ({pct nl}), reach and upper {ms nh} ms ({pct nh})"]
  let bad := tabs.filter (!·.ok)
  let full := tabs.filter (·.full)
  let open_ := tabs.filter fun s => s.ok && !s.loDone
  out := out ++ [s!"graphs that fail their check: {bad.size}; that fill the budget: {full.size} ({ms (full.foldl (· + ·.ns) 0)} ms); lower sweeps stopped at loRounds: {open_.size} ({ms (open_.foldl (· + ·.ns) 0)} ms)"]
  out := out ++ ["nodes: tables, ms"]
  for (b, n, t) in byBucket (·.nodes) tabs do
    out := out ++ [s!"  {pad 10 (bucketText b)} {pad 7 (toString n)} {pad 10 (ms t)} {pct t}"]
  out := out ++ ["lower sweeps: tables, ms"]
  for (b, n, t) in byBucket (·.loSweeps) (tabs.filter (·.ok)) do
    out := out ++ [s!"  {pad 10 (bucketText b)} {pad 7 (toString n)} {pad 10 (ms t)} {pct t}"]
  let s := cacheSavings tabs
  out := out ++ [s!"a cache of every table by its graph's start would save {ms s} ms ({pct s})"]
  let byKey : Std.HashMap UInt64 (Nat × Nat × TableStat) := tabs.foldl (init := {}) fun m s =>
    let (n, t, _) := m.getD s.key (0, 0, s)
    m.insert s.key (n + 1, t + s.ns, s)
  let hot := (byKey.toList.mergeSort fun a b => a.2.2.1 ≥ b.2.2.1).take top
  out := out ++ [s!"the {hot.length} graphs of the most time: key, tables, ms, nodes, lower sweeps, upper sweeps, source"]
  for (k, n, t, s) in hot do
    out := out ++ [s!"  {k} {pad 5 (toString n)} {pad 9 (ms t)} {pad 6 (toString s.nodes)} {pad 4 (toString s.loSweeps)}{if s.loDone then " " else "+"} {pad 4 (toString s.hiSweeps)} {s.src.name}"]
  return out

/-! ### The command -/

/-- `u2-table-profile R CELL`: profiles the cell with the key `key` at depth `R`. -/
def profileCmd (R : Nat) (key : String) (fuel top : Nat) : IO UInt32 := do
  let some c := Cell.ofKey? key | do
    IO.eprintln s!"not a cell key: {key}"
    return 2
  let st : Settings := ⟨R, R, 0, fuel⟩
  IO.println s!"u2-table-profile: the cell {key} at R {R} t {R} td 0 fuel {fuel} (untrusted measurements)"
  match ← profileCell c st with
  | none =>
    IO.println "its path does not parse: no tables"
    return 0
  | some (v, ts, ns) =>
    IO.println s!"value: exp {v.exp} lo {v.lo} hi {v.hi}"
    for l in summary ts ns top do IO.println l
    return 0

/-- The command of this module. -/
def commands : List Command := [
  { names := ["u2-table-profile"], params := [req "R", req "cell" .str]
    flags := [opt "fuel" "1000", opt "top" "10"]
    help := "value one cell at depth R as u2-deepen does, measuring each data table its walk builds (untrusted): sources, nodes, sweeps, phases, repeats, and the graphs of the most time"
    run := fun a => profileCmd (a.nat 0) (a.str 1) (a.nat 2) (a.nat 3) }]

end Chaitin.U2.TableProfile
