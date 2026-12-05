module

public import Chaitin.U2.Cells
public import Chaitin.U2.LeafSample
public import Chaitin.U2.Store
public import Chaitin.Interrupt
meta import Lean.Elab.Command
meta import Chaitin.Cli
meta import Chaitin.U2.Run

/-!
Iterative deepening on a fixed partition, kept in the fact store (`Chaitin.U2.Store`), and its
seal: the commands `u2-deepen`, `u2-seal`, `u2-store-status`, `u2-store-compact` and
`u2-store-purge`.

**The store.** Its directory is `<root>/<storeKey>`: the store's semantics key and the format of
the cell values (`cellsFormat`), so that a store whose cell keys or values meant something else is
not read. Its partition is the frontier `u2Partition fuel R0 R0 0 autoShare` of `u2-run <R0>` when it
is created (`R0` is `--from`), with that call and its splits in the partition's note
(`partitionNote`), and stays fixed: a later process reads the cells from their keys and checks
that they cover the frontier of the splits with this code (`Partition.Covers`: they are disjoint
and every cell of that frontier extends one of them). So a change to the deciders that moves the
frontier of `u2Partition` keeps the store, and so does a stronger text check that drops cells from
the frontier of the splits: it prints a note, and the cells that the frontier no longer reaches
(`Partition.live` leaves them out) carry no mass, so they are left out of the bounds and not
deepened. Cells that do not cover it (a weaker text check reaches text below no cell) are refused,
naming a cell of the frontier that extends none, or two cells of which one extends the other
(`coverProblem`). A fact is the value `Cell.val c st` of a cell
`c` (its key) at the settings `st` (`R t td fuel`), with the numbers of its `CellVal` (in units of
`2^{-exp} / potD`) and the code key `cellCode` of the code that computed it (`Cell.val` and what it
imports). Such a fact holds whatever code produced it, if that code is sound
(`Chaitin.U2.Cell.val_holds`), so facts of other code are used too, and the facts of one cell are
intersected.

**Splits.** A live cell can be split (`u2-store-split`, which appends its key to the store's splits
files, `Store.addSplits`): its path joins the splits, and the cells below it become those of the
frontier below it (`refineWalk`, which walks it as `frontierCells` does): a child for each symbol
that `feed` accepts, a child that finishes a program a cell of its own, one whose text the text
check kills left out (no program below it halts), and one that is split too walked in turn. A cell
of a finished program is split into its 16 data extensions by 4 bits (`refineData`, as
`dataCells`), if no word of fewer than 4 more data bits halts (`dataSplits`, which `u2-store-split`
checks), so the data walk of one program is cut into cells too; a child's walk starts from its own
data and builds its own tables.
`Refined.build` refines the store's cells by every split of its splits files: each live cell that is
split is replaced by the cells below it, in order, so cells that are the frontier of the store's
splits stay the frontier of all the splits. That frontier is taken at the depth `frontierDepth`,
deep enough for every split to take effect (`frontier` splits a path only with 4 bits left), and the
refined cells must cover it (`Partition.Covers`), as the store's cells must. A process reads the
splits when it opens the store and, in `u2-deepen`, again whenever it claims a batch; the keys of the
refined cells are then of the store (`Store.addKnown`). The facts of a split cell stay in use: the
best value of a split cell (a node), `Refined.best`, is the intersection of its facts and of the sum
of the best values of the cells and nodes just below it, which cover it, and the bounds are the sum
of the best values of the store's live cells (`Refined.value`), so a split never loosens them. A cell
with no fact of its own takes the depth of the nearest node above it with one (`Refined.depth?`), so
that the children of a cell deepened to `d` are valued first at the next depth after `d`, and its
estimated gap and time are its share of that node's (`Refined.lineage`). With no splits files, the
cells, bounds and order are those of the store's cells.

**`u2-deepen`** keeps `--threads` worker threads busy with a queue of cells (`startWorkers`). The
candidates are the cells whose next depth (`nextDepth`: `R0`, then in steps of `--step` after their
deepest fact) is at most `--to`, but those whose facts pin their mass exactly (`View.exact`), the
shallowest first and, at one depth, the largest gap per estimated CPU second first (`candBefore`:
the cell's gap in the store over its nanoseconds at the new depth, grown by `costGrowth` from the
deepest time measured, by this process or in the samples logs of the store, `readTimings`:
untrusted estimates). The times of the samples logs keep a rerun from starting with no measurement,
where every cell would have the same estimate and the order would be by gap alone, most expensive
first. Whenever the queue holds less than half a batch of work, it
claims the next batch, about `batchMs` of work per thread, and appends it to the queue, most
expensive first; as cells finish it appends their facts to its log. Its bounds are the sum of the
best fact of each live cell (the intersection of its facts, `CellVal.trivial` for a cell with
none), `Partition.coverValue` of the best facts: untrusted, which it says once at the start. A cell
claimed by another process (one claim per cell and depth) is skipped, and one whose fact appears
after this process claims it is released, so two processes never compute the same cell at the same
depth. It stops at `--to`, or once `--seconds` have passed or `--batches` batches were claimed,
after finishing the batches claimed, with exit code `exitStopped`; a rerun resumes.

**Output.** Every line after the first ones starts with the time since the start, `[m:ss]` (or
`[h:mm:ss]`), then a word: `start` (the facts in the store, the precision `-log2(hi − lo)` of the
bounds, `precisionOf`, and the cells at each depth of their deepest fact), `round` when the round
changes, `batch` after each batch, `interrupted` and `end` (the precision at the start and the end,
and the cells at each depth). The round is the shallowest next depth of an open cell (a live one
that is not exact) up to `--to` (`progressOf`). A `batch` line (`batchLine`) gives the precision
with its change since this process started, the round with how many open cells have a fact at its
depth and the share of the gap still in the cells below it, the share of the gap in open text
leaves when the samples know it (`textShare`), and the batch's cells, depths, time and CPU.

**Interrupts.** On SIGINT, SIGTERM or SIGHUP (`Chaitin.Interrupt.watch`, which `u2DeepenCmd`
installs and `Config.interrupt` passes on), the main loop, which wakes every few milliseconds, stops
at once: it stops the claims' heartbeat and waits for it, so that it cannot rewrite a claim
released, releases every claim held, prints an `interrupted` line with their number and the `end`
line, closes its facts log (the facts appended stay) and its samples log, and exits with
`128 + n` for the signal `n` (`Chaitin.Interrupt.exitSignal`), without waiting for the cells in
progress, whose values are dropped. A second signal exits at once. Printing never fails, so that
the claims are released when the reader of the output is gone. To log the output, pipe it to
`tee -i -a deepen.log`: with `-i`, Ctrl-C leaves `tee` running, so the last lines reach the log.

**Leaf samples.** With `--sample-rate r` (`defaultSampleRate`; `none` turns it off), a worker
values a cell by one observer walk (`cellWork`, `LeafSample.sampleCell`) whose value is `Cell.val`
(`cellWork_fst`), and which also keeps each of the cell's leaves with a positive width (those of
`u2-gap`) independently, a leaf of width `w` with the probability `min(1, w · M / 2^K)`. The
factor `M / 2^K` is set before the walk (`LeafSample.keepOf`) so that about `r` leaves are kept
per CPU-second of the walk, whatever the depth: from the item's estimated nanoseconds (`Item.est`)
and its cell's estimated gap at the new depth (`gapEst`: its best bound, shrunk by
`gapShrink` per 4 bits deepened). The draws come from a generator seeded by the cell, its
settings and `r`, so a rerun keeps the same leaves. The kept
leaves get `u2-gap`'s detail (its TSV columns, the data leaves diagnosed), and go with a line per
cell valued to the process's samples log `samples-<name>.log` beside its facts log
`facts-<name>.log` (`samplesPath`; `Chaitin.U2.LeafSample` describes the lines). The workers are
numbered from 0; each records which cell it starts and when (`Started`), and the main loop writes a
`start` line for it (the key, the depth, the worker, the nanoseconds since the log was opened, the
estimate) before the cell's `cell` line, which repeats the worker and the start, so that a profile
taken at some time can be matched to the cells running then, also those still running. The log's
first line gives the file system's clock at the start of those nanoseconds. The `cell` line also
counts the walk's events of each kind, in all and per child of the cell (`LeafSample.St.count`),
a measure of its cost that `omega u2-cost-fit` fits to the nanoseconds. The facts and
their format are the same with or without samples. Since each leaf is kept on its own, the leaves
of the cells' deepest facts, each weighted by `1/p`, estimate the store's gap without bias. The
`cell` line also gives the width of all the cell's open text leaves and of all its other leaves,
kept or not, which sum to its gap; at the start the process reads them back from the samples logs
in the store (`readBreakdowns`), for the `text` share of its `batch` lines. Untrusted: diagnostics, not facts; `u2-store-compact` and `u2-store-purge` leave them alone.

**`u2-seal`** takes, for each live cell of the refined partition (`Refined.part`), the settings of
its deepest fact, or else of the deepest fact of the nearest node above it with one (the cells
below a split, at its settings, sum to about its value), or else `R0`; it writes that assignment, after
the splits of the splits files, to a file in the store under its hash, and computes every live
cell's value at it with this code, on worker threads: the value of the live cell at index `i` is
`Cell.val` of that cell at its assignment, and the values are summed by `sealOf`, which is
`Partition.coverValueAt` of the assignment by `sealOf_eq`. So `Chaitin.U2.Ω_U2_bounds_cover`
proves the printed bounds, on the refined partition of the store's splits and cells; it prints the
store's bounds (untrusted) next to them.
-/

@[expose] public section

namespace Chaitin.U2.Deepen

open Chaitin.Cli Chaitin.U2.Run

/-! ### Keys -/

/-- The name of the store's directory: the semantics key of `Chaitin.U2.Store` and the format of
the cell values, `cellsFormat`. -/
def storeKey : String := s!"{Store.semanticsKey}-cells{cellsFormat}"

/- The code that computes a fact is `Cell.val`: `Chaitin.U2.Cells` and what it imports. This
command reads their sources while this module is built and defines `cellModules` and `cellCode`
from them (as `Chaitin.U2.Run.codeKey` is defined); a fact records the code key of its producer, so
that `u2-store-purge` can drop the facts of code later found unsound. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let root ← Chaitin.Cli.repoRoot (← getFileName)
  let imps (m : Name) : List Name := match env.getModuleIdx? m with
    | some i => (env.header.moduleData[i.toNat]!.imports.map (·.module)).toList
    | none => []
  let mut todo := [`Chaitin.U2.Cells]
  let mut mods : List Name := []
  for _ in [0:100000] do
    let m :: rest := todo | break
    todo := rest
    unless mods.contains m do
      mods := m :: mods
      todo := imps m ++ todo
  let others := mods.filter fun m => ![`Init, `Std, `Lean, `Chaitin].contains m.getRoot
  unless others.isEmpty do
    throwError "Chaitin.U2.Cells imports {others.take 5}, which the code key does not cover"
  let ours := ((mods.filter (·.getRoot == `Chaitin)).map toString).toArray.qsort (· < ·) |>.toList
  let srcs ← ours.mapM fun m => do
    let p := (root / System.mkFilePath (m.splitOn ".")).addExtension "lean"
    return (m, ← IO.FS.readFile p)
  elabCommand (← `(
    /-- The modules whose sources `cellCode` hashes: `Chaitin.U2.Cells` and what it imports. -/
    def $(mkIdent `cellModules) : List String := $(quote ours)))
  elabCommand (← `(
    /-- The code key of the facts that this code computes: `Chaitin.U2.Run.codeKeyOf` of the
    sources of `cellModules`, computed when this module is built. -/
    def $(mkIdent `cellCode) : String := $(quote (codeKeyOf srcs))))

/-! ### The partition -/

/-- The note of the store partition of `u2Partition fuel R0 R0 0 share`, whose splits are
`splits`: the call and the splits, as cell keys separated by commas. -/
def partitionNote (fuel R0 share : Nat) (splits : List (List Nat)) : String :=
  s!"u2Partition {fuel} {R0} {R0} 0 {share} splits {",".intercalate (splits.map fun q => Cell.key ⟨q⟩)}"

/-- What the note of a store partition states: the call of `u2Partition` that made it and its
splits. -/
structure Origin where
  /-- The fuel. -/
  fuel : Nat
  /-- The depth `R0`, also the threshold `t`. -/
  R0 : Nat
  /-- The share of `u2ChunkSplits`. -/
  share : Nat
  /-- The splits. -/
  splits : List (List Nat)
  deriving Repr, BEq, Inhabited

/-- The origin that the note `s` states (`partitionNote`), if it states one. -/
def parseNote (s : String) : Option Origin := do
  let ["u2Partition", fuel, R0, t, td, share, "splits", ss] := s.splitOn " " | none
  let [fuel, R0, t, td, share] ← [fuel, R0, t, td, share].mapM String.toNat? | none
  guard (t == R0 && td == 0)
  let splits ← if ss.isEmpty then some [] else
    (ss.splitOn ",").mapM fun k => (Cell.ofKey? k).map (·.path)
  return { fuel, R0, share, splits }

/-- The store partition of the cell partition `P` made by `u2Partition fuel R0 R0 0 share`. -/
def storePartition (fuel R0 share : Nat) (P : Partition) : Store.Partition :=
  { settings := { R := R0, t := R0, td := 0, fuel }
    note := partitionNote fuel R0 share P.splits
    cells := (P.cells.map Cell.key).toArray }

/-- Why the cells of `P` do not cover its frontier (`Partition.Covers`), if they do not: two cells
with one text, a cell that extends another, or a cell of the frontier that extends none. Only for
messages: `Partition.Covers` decides. -/
def coverProblem (P : Partition) : Option String := Id.run do
  let mut byWord : Std.HashMap Word Cell := {}
  for c in P.cells do
    if let some d := byWord[c.word]? then
      return some s!"the cells {d.key} and {c.key} are one text"
    byWord := byWord.insert c.word c
  for c in P.cells do
    for k in [0:c.path.length] do
      if let some d := byWord[c.word.take (4 * k)]? then
        return some s!"the cell {c.key} extends the cell {d.key}"
  for f in P.frontier do
    unless f.prefixWords.any byWord.contains do
      return some s!"the cell {f.key} of the frontier extends no cell of the store (did the text check get weaker?)"
  return none

/-- The origin and the cell partition of the store partition `p`: the splits that its note states
and the cells of its keys, which must cover the frontier of the splits with this code
(`Partition.Covers`), and a note when they are not that frontier. -/
def cellsOf (p : Store.Partition) : Except String (Origin × Partition × Option String) := do
  let some o := parseNote p.note
    | throw s!"the store's partition {p.id} has no note of u2Partition and its splits"
  let some cells := p.cells.toList.mapM Cell.ofKey?
    | throw s!"a key of the store's partition {p.id} is not a cell's"
  let P : Partition := ⟨o.R0, o.splits, cells⟩
  unless P.Covers do
    throw s!"the cells of the store's partition {p.id} do not cover the frontier of its splits at depth {o.R0} with this code (`Partition.Covers`): {(coverProblem P).getD "no reason found"}; the store cannot be used, start another one"
  let F := P.frontier
  if cells == F then return (o, P, none)
  let n := P.live.length
  return (o, P, some s!"the frontier of the splits of the store's partition {p.id} at depth {o.R0} with this code is not its cells (did the text check change?), but they cover it (`Partition.Covers`): its {F.length} cells extend {n} of the {cells.length} cells; the other {cells.length - n} carry no mass, and are left out of the bounds and not deepened")

/-- The store under `root` with the partition of the settings `fuel` and `R0`: the one it has, if
it was created with these settings, or else, for a new store, `u2Partition fuel R0 R0 0 share`. A
store created with other settings is an error. With the note of `cellsOf`. -/
def openDeepen (root : System.FilePath) (fuel R0 share : Nat) (cl : Claims := {}) :
    IO (Store.Store × Origin × Partition × Option String) := do
  let dir := root / storeKey
  if let some q ← Store.readPartition dir then
    let (o, P, note) ← IO.ofExcept (cellsOf q |>.mapError IO.userError)
    unless o.fuel == fuel && o.R0 == R0 do
      throw (IO.userError s!"the store {dir} was created with --from {o.R0} --fuel {o.fuel}, not --from {R0} --fuel {fuel}: rerun with those, or give another --store")
    return (← Store.openStore root (some q) cl storeKey, o, P, note)
  let P := u2Partition fuel R0 R0 0 share
  let s ← Store.openStore root (some (storePartition fuel R0 share P)) cl storeKey
  return (s, { fuel, R0, share, splits := P.splits }, P, none)

/-- The store under `root`, which must exist, with its origin, cell partition and the note of
`cellsOf`. -/
def openExisting (root : System.FilePath) (cl : Claims := {}) :
    IO (Store.Store × Origin × Partition × Option String) := do
  let dir := root / storeKey
  let some q ← Store.readPartition dir
    | throw (IO.userError s!"there is no store at {dir}: `u2-deepen` creates it")
  let (o, P, note) ← IO.ofExcept (cellsOf q |>.mapError IO.userError)
  return (← Store.openStore root (some q) cl storeKey, o, P, note)

/-- The sum of the values `F` of the cells `live`: `Partition.coverValue` of a partition whose live
cells they are and that covers its frontier, which `cellsOf` checked. -/
def sumOf (live : List Cell) (F : Cell → CellVal) : Option CellVal :=
  some (CellVal.sum (live.map F))

/-! ### Splits -/

/-- The cells below a cell of the program `P` with the data `d` and `b` bits left at the path
`path`, as `dataCells` splits it with the splits `H`, in order, and each path that it splits (a
node), with the cells and nodes just below it: its 16 data extensions by 4 bits. -/
def refineData (H : Std.HashSet (List Nat)) (P : Program) :
    List Nat → Nat → List Bool → List Cell × List (List Nat × List Cell)
  | path, b + 4, d =>
    if H.contains path && dataSplits P d then
      let below := (List.finRange 16).map fun c =>
        ((⟨path ++ [c.val]⟩ : Cell), refineData H P (path ++ [c.val]) b (d ++ Code.toBits c))
      (below.flatMap (·.2.1), (path, below.map (·.1)) :: below.flatMap (·.2.2))
    else ([⟨path⟩], [])
  | path, _, _ => ([⟨path⟩], [])

/-- The frontier below the path `path` with parser state `s` and `b` bits left, as `frontier`
walks it with `textCheck` and the splits `H`, and below a finished program as `dataCells` does
(`refineData`), so as `frontierCells` does: its cells, in order, and each path that it splits (a
node), with the cells and nodes just below it. -/
def refineWalk (H : Std.HashSet (List Nat)) :
    List Nat → Nat → PState → List Cell × List (List Nat × List Cell)
  | path, b + 4, s =>
    if H.contains path then
      let below : List (Cell × List Cell × List (List Nat × List Cell)) :=
        (List.finRange 16).flatMap fun c =>
          match feed s c with
          | none => []
          | some s' =>
            match s'.finish with
            | some (P, d) => [(⟨path ++ [c.val]⟩, refineData H P (path ++ [c.val]) b d)]
            | none =>
              if textCheck s' then []
              else [(⟨path ++ [c.val]⟩, refineWalk H (path ++ [c.val]) b s')]
      (below.flatMap (·.2.1), (path, below.map (·.1)) :: below.flatMap (·.2.2))
    else ([⟨path⟩], [])
  | path, _, _ => ([⟨path⟩], [])

/-- The depth of the frontier of a partition of depth `R0` refined by the splits `extra`: `R0`
without them, and else deep enough that each of them has 4 bits left, so that `frontier` splits
it when it reaches it. -/
def frontierDepth (R0 : Nat) (extra : List (List Nat)) : Nat :=
  if extra.isEmpty then R0 else max R0 (4 * extra.foldl (fun m p => max m p.length) 0 + 4)

/-- A store's cell partition refined by the splits of its splits files (see the module
docstring). -/
structure Refined where
  /-- The store's cell partition (`cellsOf`). -/
  base : Partition
  /-- The split keys read (`Store.readSplits`). -/
  keys : Array String
  /-- The paths of the split keys that are cells' keys, in order. -/
  extra : List (List Nat)
  /-- The refined partition: `base` itself without splits, and else the store's splits followed
  by `extra` at the depth `frontierDepth`, and the store's cells, each live one that is split
  replaced by the cells below it. -/
  part : Partition
  /-- The live cells of `part` (`Partition.live`): the frontier that `u2-deepen` deepens. -/
  live : List Cell
  /-- The live cells of `base`, whose values add up to the bounds. -/
  tops : List Cell
  /-- The cells and nodes just below each node, by its path. -/
  children : Std.HashMap (List Nat) (List Cell)
  /-- The node just above each cell or node below one, by its path. -/
  parent : Std.HashMap (List Nat) (List Nat)

/-- The cell partition `P` of a store refined by the split keys `keys` (`Refined`); an error if
the refined cells do not cover the frontier of all the splits (`Partition.Covers`). -/
def Refined.build (P : Partition) (keys : Array String) : Except String Refined := do
  let extra := (keys.toList.filterMap Cell.ofKey?).map (·.path)
  let tops := P.live
  if extra.isEmpty then
    return { base := P, keys, extra, part := P, live := tops, tops, children := {}, parent := {} }
  let R := frontierDepth P.R0 extra
  let splits := P.splits ++ extra
  let H := Std.HashSet.ofList splits
  let X := Std.HashSet.ofList extra
  let T := Std.HashSet.ofList (tops.map (·.path))
  let walks := P.cells.map fun c =>
    match c.state with
    | some s =>
      if X.contains c.path && T.contains c.path then
        match s.finish with
        | some (Q, d) => refineData H Q c.path (R - 4 * c.path.length) d
        | none => refineWalk H c.path (R - 4 * c.path.length) s
      else ([c], [])
    | none => ([c], [])
  let part : Partition := ⟨R, splits, walks.flatMap (·.1)⟩
  unless part.Covers do
    throw s!"the store's cells refined by its {extra.length} splits do not cover the frontier of the splits at depth {R} with this code (`Partition.Covers`): {(coverProblem part).getD "no reason found"}"
  let nodes := walks.flatMap (·.2)
  let parent := nodes.foldl (fun m (p, ch) => ch.foldl (fun m d => m.insert d.path p) m) {}
  return { base := P, keys, extra, part, live := part.live, tops,
           children := Std.HashMap.ofList nodes, parent }

/-- The store's cell partition `P` refined by the split keys `keys` (`Refined.build`), with the
keys of its cells and nodes added to the store's (`Store.addKnown`). -/
def refineWith (s : Store.Store) (P : Partition) (keys : Array String) : IO Refined := do
  let r ← IO.ofExcept ((Refined.build P keys).mapError IO.userError)
  let nodes := r.children.toList.map fun (p, _) => Cell.key ⟨p⟩
  s.addKnown ((r.part.cells.map Cell.key ++ nodes).filter (!s.keys.contains ·))
  return r

/-- The splits of `r` for a message: empty without splits. -/
def splitsText (r : Refined) : String :=
  if r.keys.isEmpty then "" else s!", refined by {r.keys.size} splits to {r.live.length} live cells"

/-- The store's cell partition `P` refined by the splits of its splits files (`refineWith`). -/
def refineStore (s : Store.Store) (P : Partition) : IO Refined := do
  refineWith s P (← s.readSplits)

/-- The cell `c` and the nodes above it, nearest first, each with the share of it that `c` is
(untrusted, for estimates): `1` for `c`, divided by the number of cells and nodes below each node
on the way up. -/
def Refined.lineage (r : Refined) (c : Cell) : List (Cell × Float) :=
  go (r.part.R0 / 4 + 1) c.path 1
where
  /-- The lineage from the path `p`, `k` levels at most, with `p`'s share `w`. -/
  go : Nat → List Nat → Float → List (Cell × Float)
    | 0, p, w => [(⟨p⟩, w)]
    | k + 1, p, w =>
      match r.parent[p]? with
      | some q => (⟨p⟩, w) :: go k q (w / (((r.children[q]?).map List.length).getD 1).toFloat)
      | none => [(⟨p⟩, w)]

/-! ### Facts and what a store holds -/

/-- The fact of the value `v` of the cell `c` at the settings `st`, by the code `code`. -/
def factOf (c : Cell) (st : Settings) (v : CellVal) (code : String) : Store.Fact :=
  { key := c.key, R := st.R, t := st.t, td := st.td, fuel := st.fuel, lo := v.lo, hi := v.hi,
    exp := v.exp, code }

/-- The settings of the fact `f`. -/
def settingsOf (f : Store.Fact) : Settings := ⟨f.R, f.t, f.td, f.fuel⟩

/-- The value of a bound: its ends, at its exponent. -/
def valOfBound (b : Store.Bound) : CellVal := ⟨b.exp, b.lo, b.hi⟩

/-- The settings of `u2-deepen` at the depth `R`: text and data share the threshold `2^-R`, so a
read past the data is split on its next bit whenever an open text leaf of the same width would be
expanded. With data never split (`td = 0`), the program `!a+b,a+c,1=b,c,a%`, which halts on the
data bit `0` and loops on `1`, kept a fixed gap of `2^-69` at every depth: about a third of the gap
at depth 92. -/
def settingsAt (fuel R : Nat) : Settings := ⟨R, R, R, fuel⟩

/-- The next depth of a cell whose deepest fact is at `d`: `R0` if it has none (or none as deep),
or else the first depth `R0 + k · step` past `d`. -/
def nextDepth (R0 step : Nat) : Option Nat → Nat
  | none => R0
  | some d => if d < R0 then R0 else R0 + ((d - R0) / step + 1) * step

/-- What a process has read of a store, followed as its logs grow: for each key the best bound and
the deepest fact, and how many lines of each log it read. -/
structure View where
  /-- The best bound of each key (`Store.intersectAll`). -/
  best : Std.HashMap String Store.Bound := {}
  /-- The fact of the largest depth of each key (`Store.deepestAll`). -/
  deepest : Std.HashMap String Store.Fact := {}
  /-- The lines read of each log, by its path. -/
  read : Std.HashMap String Nat := {}
  /-- The purged codes when the logs were read. -/
  purged : Std.HashSet String := {}
  /-- The facts read, by depth. -/
  byDepth : Std.HashMap Nat Nat := {}
  /-- The facts read, by code. -/
  byCode : Std.HashMap String Nat := {}
  /-- The facts read. -/
  facts : Nat := 0
  /-- The lines that do not check, skipped. -/
  damaged : Nat := 0
  /-- The logs whose last line is cut short, at the last read. -/
  torn : Nat := 0
  /-- The facts of purged codes, ignored. -/
  purgedFacts : Nat := 0
  /-- The facts of keys outside the partition, ignored. -/
  unknown : Nat := 0
  /-- The keys of the store's facts beyond its partition's cells when the logs were read
  (`Store.known`). -/
  known : Std.HashSet String := {}

/-- The view `v` with the facts `fs` of the store `s`, but those of purged codes and of keys
outside the partition, which it counts. -/
def View.add (v : View) (s : Store.Store) (fs : Array Store.Fact) : View := Id.run do
  let mut ok := #[]
  let mut np := 0
  let mut nu := 0
  for f in fs do
    if v.purged.contains f.code then np := np + 1
    else if s.knows v.known f.key then ok := ok.push f
    else nu := nu + 1
  return { v with
    best := Store.intersectAll v.best ok
    deepest := Store.deepestAll v.deepest ok
    facts := v.facts + ok.size
    byDepth := ok.foldl (fun m f => m.insert f.R (m.getD f.R 0 + 1)) v.byDepth
    byCode := ok.foldl (fun m f => m.insert f.code (m.getD f.code 0 + 1)) v.byCode
    purgedFacts := v.purgedFacts + np
    unknown := v.unknown + nu }

/-- The view `v` with the lines appended to the store's logs since it was read, but the log
`own`, whose facts the caller adds (`View.add`) as it appends them. When the purged codes
changed, or the store's keys beyond its partition's cells (`Store.addKnown`, after a split), every
log is read again from its start (the facts of `own` then too). A log rewritten by a compaction is
read again; its facts are the same, so only the counts of facts change. -/
def View.refresh (v : View) (s : Store.Store) (warn : Bool := true)
    (own : Option System.FilePath := none) : IO View := do
  let purged ← s.purgedCodes
  let known ← s.known.get
  let same := purged.size == v.purged.size && purged.toList.all v.purged.contains &&
    known.size == v.known.size
  let mut v := if same then v else { purged, known }
  let mut torn := 0
  for p in ← s.logs do
    if same && own == some p then continue
    let (r, k) ← s.readLogFrom p (v.read.getD p.toString 0) warn
    v := { v.add s r.facts with
      read := v.read.insert p.toString k
      damaged := v.damaged + r.damaged }
    if r.torn then torn := torn + 1
  return { v with torn }

/-- The best value of the cell `c` in the view: the intersection of its facts, or
`CellVal.trivial` when it has none or they do not intersect. -/
def View.val (v : View) (c : Cell) : CellVal :=
  match v.best[c.key]? with
  | some b => if b.consistent then valOfBound b else .trivial
  | none => .trivial

/-- The depth of the deepest fact of the cell `c`, if it has one. -/
def View.depth? (v : View) (c : Cell) : Option Nat := v.deepest[c.key]?.map (·.R)

/-- Whether the facts of the cell `c` pin its mass exactly (`lo = hi`): then no depth improves
them, and `u2-deepen` deepens it no further. -/
def View.exact (v : View) (c : Cell) : Bool :=
  match v.best[c.key]? with
  | some b => b.consistent && b.lo == b.hi
  | none => false

/-- The keys whose facts do not intersect, sorted: their producers were unsound. -/
def View.inconsistent (v : View) : Array String :=
  ((v.best.toArray.filter fun (_, b) => !b.consistent).map (·.1)).qsort (· < ·)

/-- The best value of the cell or node `c` by the values `F` of each (its facts), `k` levels
deep at most: `F c`, intersected for a node with the sum of the best values of the cells and nodes
just below it, which cover it. -/
def Refined.bestWith (r : Refined) (F : Cell → CellVal) : Nat → Cell → CellVal
  | 0, c => F c
  | k + 1, c =>
    match r.children[c.path]? with
    | some ch => (F c).inter (CellVal.sum (ch.map (r.bestWith F k)))
    | none => F c

/-- The best value of the cell or node `c` in the view (untrusted): the intersection of its facts
and, for a node, of the sum of the best values below it (`Refined.bestWith`). -/
def Refined.best (r : Refined) (v : View) (c : Cell) : CellVal :=
  r.bestWith v.val (r.part.R0 / 4 + 1) c

/-- The bounds of the view (untrusted): the sum of the best values of the store's live cells. -/
def Refined.value (r : Refined) (v : View) : Option CellVal := sumOf r.tops (r.best v)

/-- The deepest fact of the cell `c`, or else of the nearest node above it with one. -/
def Refined.deepest? (r : Refined) (v : View) (c : Cell) : Option Store.Fact :=
  (r.lineage c).findSome? fun (a, _) => v.deepest[a.key]?

/-- The depth of the cell `c` for `u2-deepen`: that of its deepest fact, or else of the nearest
node above it with one (`Refined.deepest?`). -/
def Refined.depth? (r : Refined) (v : View) (c : Cell) : Option Nat := (r.deepest? v c).map (·.R)

/-- The cells of `cells` by the depth of their deepest fact, by depth, and the number with none. -/
def byDepth (v : View) (cells : List Cell) : List (Nat × Nat) × Nat := Id.run do
  let mut m : Std.HashMap Nat Nat := {}
  let mut nf := 0
  for c in cells do
    match v.depth? c with
    | some d => m := m.insert d (m.getD d 0 + 1)
    | none => nf := nf + 1
  return ((m.toArray.qsort (·.1 < ·.1)).toList, nf)

/-- Counts by depth as `60: 12, 64: 3`, and those with no fact. -/
def depthText (l : List (Nat × Nat)) (nf : Nat) : String :=
  let parts := l.map fun (d, n) => s!"{d}: {n}"
  let parts := if nf > 0 then parts ++ [s!"no fact: {nf}"] else parts
  if parts.isEmpty then "none" else ", ".intercalate parts

/-- The lines that print the bounds of the value `v` on `Ω_U2`: its `CellVal.bounds` at its
exponent, their precision and their fixed bits. -/
def valueLines (v : CellVal) : List String :=
  let (lo, hi) := v.bounds
  [s!"{lo} / 2^{v.exp} ≤ Ω_U2 ≤ {hi} / 2^{v.exp}", ((sharedLine v.exp lo hi).drop 2).toString]

/-! ### Progress of `u2-deepen` -/

/-- The precision `-log2(hi − lo)` of the bounds of `v` on `Ω_U2` (`CellVal.bounds`), `none` when
they meet. -/
def precisionOf (v : CellVal) : Option Float :=
  let (lo, hi) := v.bounds
  if hi ≤ lo then none else some (v.exp.toFloat - Float.log2 (hi - lo).toFloat)

/-- `x` with `d` decimals and its sign (`fmtF` prints negative numbers as `0`). -/
def fmtSigned (x : Float) (d : Nat) (plus : Bool := false) : String :=
  if x < 0 then "-" ++ fmtF (-x) d else (if plus then "+" else "") ++ fmtF x d

/-- A precision with 4 decimals, `∞` for `none`. -/
def precisionText : Option Float → String
  | some p => fmtSigned p 4
  | none => "∞"

/-- The change of the precision from `p0` to `p`, with 4 decimals and its sign: empty when either
is `∞`. -/
def changeText (p0 p : Option Float) : String :=
  match p0, p with
  | some a, some b => fmtSigned (b - a) 4 true
  | _, _ => ""

/-- The gap `hi − lo` of a cell's value, as a real: its width over `potD · 2^exp`. -/
def gapOf (v : CellVal) : Float :=
  Float.scaleB (v.hi - v.lo).toFloat (-((v.exp + potD.log2 : Nat) : Int))

/-- A candidate's gap per estimated nanosecond: its gap `g` over its estimate `ns`, taken as at
least 1 so that the rate is never `NaN` or infinite. -/
def gapRate (g ns : Float) : Float := g / max ns 1

/-- The order in which `u2-deepen` claims candidates `(i, d, rate, w)` (the cell's index, its new
depth, its `gapRate` and its weight): the shallowest first, then the highest rate, then the
heaviest, then the lowest index. -/
def candBefore (a b : Nat × Nat × Float × Nat) : Bool :=
  let (i, d, r, w) := a
  let (j, d', r', w') := b
  d < d' || (d == d' && (r > r' || (r == r' && (w > w' || (w == w' && i < j)))))

/-- `x` as a percentage with no decimals. -/
def pct0 (x : Float) : String := fmtF (100 * x) 0 ++ "%"

/-- The time `ms` since the start as `[m:ss]`, or `[h:mm:ss]` from an hour on. -/
def clock (ms : Nat) : String :=
  let s := ms / 1000
  if s < 3600 then s!"[{s / 60}:{padNum 2 (s % 60)}]"
  else s!"[{s / 3600}:{padNum 2 (s / 60 % 60)}:{padNum 2 (s % 60)}]"

/-- Where a run of `u2-deepen` stands, by the facts of a view. -/
structure Progress where
  /-- The round: the shallowest next depth (`nextDepth`), at most `--to`, of a live cell that is
  not exact, if any is left to deepen. -/
  target : Option Nat
  /-- The open cells: the live cells whose facts do not pin their mass (`View.exact`). -/
  openCells : Nat
  /-- The open cells with a fact at the round's depth or deeper. -/
  reached : Nat
  /-- The share of the gap of the bounds in the open cells below the round's depth (with no fact
  as deep). -/
  below : Float
  deriving Repr

/-- The estimated gap (a mass) of the cell `c` (untrusted): that of its best value if it has facts,
and else its share (`Refined.lineage`) of the gap of the nearest node above it with facts, or of the
trivial value. -/
def Refined.gap (r : Refined) (v : View) (c : Cell) : Float :=
  match (r.lineage c).find? fun (a, _) => v.best.contains a.key with
  | some (a, w) => w * gapOf (r.best v a)
  | none => gapOf CellVal.trivial

/-- The progress (`Progress`) of the live cells of `r` by the view `v`, for the depths `R0`,
`R0 + step`, … up to `to`, with the depths `Refined.depth?` and the gaps `Refined.gap`. -/
def progressOf (v : View) (r : Refined) (R0 step : Nat) (to : Option Nat) : Progress := Id.run do
  let live := r.live
  let opens := live.filter (!v.exact ·)
  let mut target : Option Nat := none
  for c in opens do
    let d := nextDepth R0 step (r.depth? v c)
    if to.all (d ≤ ·) then target := some ((target.map (min d)).getD d)
  let total := live.foldl (fun a c => a + r.gap v c) 0
  let mut reached := 0
  let mut below : Float := 0
  if let some T := target then
    for c in opens do
      if (r.depth? v c).any (T ≤ ·) then reached := reached + 1
      else below := below + r.gap v c
  return { target, openCells := opens.length, reached,
           below := if total > 0 then below / total else 0 }

/-- What the samples logs give of the gap of a cell (untrusted): the settings of the walk, and the
width of its open text leaves and of its other leaves (`LeafSample.CellSample.textWidth`,
`restWidth`). -/
abbrev Breakdowns := Std.HashMap String (Settings × Nat × Nat)

/-- The breakdowns `m` with one of the cell `key` at `st`, kept if it is at least as deep as the
one `m` has. -/
def Breakdowns.add (m : Breakdowns) (key : String) (st : Settings) (text rest : Nat) : Breakdowns :=
  match m[key]? with
  | some (st', _) => if st'.R ≤ st.R then m.insert key (st, text, rest) else m
  | none => m.insert key (st, text, rest)

/-- The breakdowns of the `cell` lines (`LeafSample.parseCellLine`) of the samples logs in the
directory `dir`, each cell's deepest. -/
def readBreakdowns (dir : System.FilePath) : IO Breakdowns := do
  let mut m : Breakdowns := {}
  for e in ← dir.readDir do
    unless e.fileName.startsWith "samples-" && e.fileName.endsWith ".log" do continue
    let h ← IO.FS.Handle.mk e.path .read
    repeat
      let l ← h.getLine
      if l.isEmpty then break
      if let some (k, st, t, r) := LeafSample.parseCellLine ((l.splitOn "\n").headD "") then
        m := m.add k st t r
  return m

/-- The measured time of each cell: its key, mapped to the depth and the nanoseconds of its deepest
walk in the `cell` lines (`LeafSample.parseCellNs`) of the samples logs in the directory `dir`, the
last read at that depth. Untrusted: only the order and size of the batches depend on it. -/
def readTimings (dir : System.FilePath) : IO (Std.HashMap String (Nat × Nat)) := do
  let mut m : Std.HashMap String (Nat × Nat) := {}
  for e in ← dir.readDir do
    unless e.fileName.startsWith "samples-" && e.fileName.endsWith ".log" do continue
    let h ← IO.FS.Handle.mk e.path .read
    repeat
      let l ← h.getLine
      if l.isEmpty then break
      if let some (k, R, ns) := LeafSample.parseCellNs ((l.splitOn "\n").headD "") then
        if (m[k]?).all (·.1 ≤ R) then m := m.insert k (R, ns)
  return m

/-- The share of the gap of the bounds that the open text leaves hold, over the live cells `live`
whose deepest fact in `v` has a breakdown in `bd` at its settings, each cell's share weighted by
its gap in `v`; and the share of the gap that these cells hold. `none` when none of them has a
gap. Untrusted: the breakdowns come from the samples logs. -/
def textShare (v : View) (live : List Cell) (bd : Breakdowns) : Option (Float × Float) := Id.run do
  let mut total : Float := 0
  let mut covered : Float := 0
  let mut text : Float := 0
  for c in live do
    let g := gapOf (v.val c)
    total := total + g
    if let some f := v.deepest[c.key]? then
      if let some (st, t, r) := bd[c.key]? then
        if st == settingsOf f && t + r > 0 then
          covered := covered + g
          text := text + g * t.toFloat / (t + r).toFloat
  if covered > 0 && total > 0 then some (text / covered, covered / total) else none

/-- The line that `u2-deepen` prints after the batch `b`, at `ms` since its start: the precision
`p` and its change since `p0`, the round of `pr`, the share of the gap in open text leaves
(`textShare`) if known, and the batch: its `k` cells at the depths `ds`, done `wallMs` after it was
claimed, with `ns` nanoseconds of CPU. -/
def batchLine (ms b : Nat) (p0 p : Option Float) (pr : Progress) (text : Option (Float × Float))
    (k : Nat) (ds : List Nat) (wallMs ns : Nat) : String :=
  let ch := changeText p0 p
  let prec := s!"precision {precisionText p}{if ch.isEmpty then "" else s!" ({ch})"}"
  let round := match pr.target with
    | some T => s!"round →{T}: {pr.reached}/{pr.openCells} open cells ({pct0 (pr.reached.toFloat / (max pr.openCells 1).toFloat)}), {pct0 pr.below} of gap left in cells below {T}"
    | none => s!"no round left: {pr.openCells} open cells, all at --to"
  let text := match text with
    | some (t, c) => [s!"text {fmtF (100 * t) 1}% of gap (over cells holding {pct0 c} of it)"]
    | none => []
  let batch := s!"{k} cells at {",".intercalate (ds.map toString)} in {fmtF (wallMs.toFloat / 1000) 1} s, {fmtF (ns.toFloat / 1e9) 1} s CPU"
  " · ".intercalate ([s!"{clock ms} batch {b}", prec, round] ++ text ++ [batch])

/-- The line that `u2-deepen` prints at the start of a round, and with its last line: the cells at
each depth of their deepest fact, and how many are exact. -/
def depthsLine (bd : List (Nat × Nat)) (nf exact : Nat) : String :=
  s!"cells at each depth: {depthText bd nf}; {exact} exact"

/-! ### Claims of cells -/

/-- The claim of the cell `c` at the depth `R`. -/
def claimKey (R : Nat) (c : Cell) : String := s!"R{R} {c.key}"

/-- Claims `key` in the store, taking over a claim not written for `Claims.staleMs` before `now`
(file system milliseconds): whether this process holds it now. -/
def claimCell (s : Store.Store) (key : String) (now : Nat) : IO Bool := do
  if ← s.tryClaim key then return true
  let q := s.claimFile key
  if ← Store.isFresh q now s.cl.staleMs then return false
  if ← q.pathExists then
    IO.eprintln s!"warning: the claim {q} was not written for {s.cl.staleMs / 1000} s; taking it over"
    s.release key
  s.tryClaim key

/-- A cell to compute: its index in the partition, the depth, the batch and the estimated
nanoseconds. -/
structure Item where
  /-- The index of the cell. -/
  i : Nat
  /-- The depth. -/
  d : Nat
  /-- The batch. -/
  batch : Nat
  /-- The estimated nanoseconds. -/
  est : Float
  /-- The estimated gap (a mass) of the cell at the depth (`gapEst`), if it has a fact. -/
  gap : Option Float := none
  /-- The cell. -/
  cell : Cell
  /-- The settings of its value. -/
  st : Settings

/-- A computed cell: its item, the nanoseconds it took, its value and the sample of its leaves. -/
structure Done where
  /-- The item. -/
  item : Item
  /-- The nanoseconds. -/
  ns : Nat
  /-- The value, `Cell.val item.cell item.st`. -/
  val : CellVal
  /-- The sample of its leaves, if sampled. -/
  sample : Option LeafSample.CellSample := none
  /-- The worker that computed it. -/
  worker : Nat := 0
  /-- When it started, in nanoseconds since the process's start (`Started`). -/
  start : Nat := 0

/-- A cell that a worker started: the item, the worker and when, in nanoseconds since the
process's start. -/
abbrev Started := Item × Nat × Nat

/-- The value of a cell at `st` and, for `some r`, the sample of its leaves at the rate `r` from
the same walk (`LeafSample.sampleCell`, `LeafSample.keepOf` for the estimated nanoseconds `est` and
gap `gap`); for `none`, `Cell.val` alone. The value is `Cell.val c st` either way
(`cellWork_fst`). -/
def cellWork (r : Option LeafSample.Rate) (est : Float) (gap : Option Float) (c : Cell)
    (st : Settings) : CellVal × Option LeafSample.CellSample :=
  match r with
  | some r => LeafSample.sampleCell r.text (LeafSample.keepOf r est gap) c st
  | none => (c.val st, none)

theorem cellWork_fst (r : Option LeafSample.Rate) (est : Float) (gap : Option Float) (c : Cell)
    (st : Settings) : (cellWork r est gap c st).1 = c.val st := by
  cases r with
  | none => rfl
  | some r => exact LeafSample.sampleCell_fst _ _ c st

/-- `n` worker threads, numbered from 0: each takes the next item of `queue`, pushes it to
`started` with its number and the time (in nanoseconds since the monotonic time `t0`, the
process's start), computes its value (`Cell.val`, by `cellWork r`, with the sample of its leaves
for `some r`) and pushes it to `results`, until `stop` is set and the queue is empty. -/
def startWorkers (n : Nat) (r : Option LeafSample.Rate) (t0 : Nat) (queue : IO.Ref (List Item))
    (started : IO.Ref (Array Started)) (results : IO.Ref (Array Done)) (stop : IO.Ref Bool) :
    IO (Array (Task (Except IO.Error Unit))) :=
  (Array.range n).mapM fun w => IO.asTask (prio := .dedicated) do
    repeat
      let next ← queue.modifyGet fun
        | [] => (none, [])
        | x :: r => (some x, r)
      match next with
      | some it =>
        let ta ← IO.monoNanosNow
        started.modify (·.push (it, w, ta - t0))
        let r := cellWork r it.est it.gap it.cell it.st
        discard <| forceIO (fun (x, _) => decide (x.lo ≤ x.hi)) r
        let tb ← IO.monoNanosNow
        results.modify (·.push { item := it, ns := tb - ta, val := r.1, sample := r.2, worker := w,
                                 start := ta - t0 })
      | none =>
        if ← stop.get then break
        IO.sleep 5

/-- A task that rewrites each claim file in `held` every `cl.beatMs`, until `stop` is set. It opens
a claim without creating it, so that it never brings back a released one. -/
def startHeldBeat (held : IO.Ref (Std.HashSet String)) (cl : Claims) (stop : IO.Ref Bool) :
    IO (Task (Except IO.Error Unit)) :=
  IO.asTask (prio := .dedicated) do
    let mut n := 0
    let mut last ← IO.monoMsNow
    repeat
      if ← stop.get then break
      IO.sleep 50
      if (← IO.monoMsNow) - last ≥ cl.beatMs then
        n := n + 1
        last ← IO.monoMsNow
        for q in ← held.get do
          try
            let h ← IO.FS.Handle.mk q .readWrite
            h.putStr (← claimText n)
            h.flush
          catch _ => pure ()

/-! ### `u2-deepen` -/

/-- The cost growth of a cell per 4 bits of depth that `u2-deepen` assumes for its estimates
(untrusted; only the size of its batches depends on it). -/
def costGrowth : Float := 3

/-- The default `--sample-rate`, 0.5: leaves kept per CPU-second of the walks, on average, so a
few megabytes of samples per hour on 16 threads. -/
def defaultSampleRate : LeafSample.Rate := ⟨5, 1⟩

/-- The factor by which `u2-deepen` assumes a cell's gap shrinks per 4 bits of depth, for the rate
of its leaf samples (untrusted; only how many leaves it keeps depends on it): `2^{-0.8}`. -/
def gapShrink : Float := Float.exp2 (-0.8)

/-- The estimated gap (a mass) of a cell at the depth `d` from its best value `v` in the store,
from facts as deep as `d0`: `v`'s gap shrunk by `gapShrink` per 4 bits from `d0` to `d`. -/
def gapEst (v : CellVal) (d0 d : Nat) : Float :=
  gapOf v * Float.pow gapShrink ((d - d0).toFloat / 4)

/-- The samples log beside the facts log `p`: `facts-<name>` becomes `samples-<name>`. -/
def samplesPath (p : System.FilePath) : System.FilePath :=
  let n := p.fileName.getD "facts-.log"
  p.withFileName ("samples-" ++ ((n.dropPrefix? "facts-").map (·.toString)).getD n)

/-- Opens the samples log of the facts log `log` and writes its first lines: what it is (with the
store's semantics, partition and rate, and the file system's clock at the monotonic time `t0`,
from which its `start_ns` columns count) and the columns (`LeafSample.headerLines`). -/
def openSamples (log : Store.Log) (t0 : Nat) (r : LeafSample.Rate) :
    IO (System.FilePath × IO.FS.Handle) := do
  let p := samplesPath log.path
  let h ← IO.FS.Handle.mk p .writeNew
  let fs ← Store.fsNowMs log.store.dir
  let lag := (← IO.monoNanosNow) - t0
  h.putStr (String.join (([s!"# u2-deepen leaf samples, semantics {log.store.sem} partition {log.store.part.id} host {log.host} pid {log.pid}, rate {r.text} kept leaves per CPU-second: a sample of each valued cell's leaves with a positive width; start_ns 0 is the file-system time {fs} ms minus {lag} ns"] ++
    LeafSample.headerLines).map (· ++ "\n")))
  h.flush
  return (p, h)

/-- The settings of a run of `u2-deepen`. -/
structure Config where
  /-- The root of the store. -/
  root : System.FilePath := Store.defaultStore
  /-- The depth of the partition, and the first depth. -/
  R0 : Nat := 60
  /-- The last depth, if any. -/
  to : Option Nat := none
  /-- The step between depths. -/
  step : Nat := 4
  /-- The seconds after which no batch starts, if any. -/
  seconds : Option Nat := none
  /-- The batches after which it stops, if any. -/
  batches : Option Nat := none
  /-- The worker threads; `0` for every hardware thread. -/
  threads : Nat := 0
  /-- The fuel. -/
  fuel : Nat := 1000
  /-- The share of the frontier of a new store's partition. -/
  share : Nat := autoShare
  /-- The milliseconds of work per thread that a batch aims at. -/
  batchMs : Nat := 3000
  /-- The code key of the facts written. -/
  code : String := cellCode
  /-- The timing of the claims. -/
  cl : Claims := {}
  /-- Whether to print. -/
  verbose : Bool := true
  /-- The rate of the leaf samples (`LeafSample`), kept leaves per CPU-second, or `none` for no
  samples. -/
  sampleRate : Option LeafSample.Rate := some defaultSampleRate
  /-- The flag of an interrupt (`Chaitin.Interrupt.watch`): once it holds a signal's number, the
  run stops at once, releasing its claims. -/
  interrupt : Option (IO.Ref (Option Nat)) := none

/-- What `u2-deepen` printed after a batch. -/
structure Status where
  /-- The batch, from 1. -/
  batch : Nat
  /-- The milliseconds since the start. -/
  ms : Nat
  /-- The cells computed in the batch. -/
  cells : Nat
  /-- Their depths. -/
  depths : List Nat
  /-- The cells by the depth of their deepest fact. -/
  byDepth : List (Nat × Nat)
  /-- The cells with no fact. -/
  missing : Nat
  /-- The cells whose facts pin their mass exactly (`View.exact`). -/
  exact : Nat
  /-- The bounds: the sum of the best value of each live cell (`sumOf`). -/
  value : Option CellVal
  /-- Their precision (`precisionOf`). -/
  precision : Option Float
  /-- The progress. -/
  progress : Progress
  /-- The share of the gap in open text leaves and the share of the gap it is known over
  (`textShare`), if known. -/
  text : Option (Float × Float)
  deriving Repr

/-- The cost of one depth, in this process. -/
structure DepthCost where
  /-- The cells computed. -/
  cells : Nat := 0
  /-- Their nanoseconds. -/
  ns : Nat := 0
  /-- The nanoseconds of the most expensive one. -/
  maxNs : Nat := 0
  /-- Its key. -/
  maxKey : String := ""

/-- The cost `d` with one more cell, of the key `k`, that took `ns` nanoseconds. -/
def DepthCost.add (d : DepthCost) (k : String) (ns : Nat) : DepthCost :=
  { cells := d.cells + 1, ns := d.ns + ns, maxNs := max d.maxNs ns,
    maxKey := if ns > d.maxNs then k else d.maxKey }

/-- What a run of `u2-deepen` did. -/
structure Report where
  /-- Whether every cell has a fact at `--to`; otherwise it stopped by `--seconds`, `--batches`
  or an interrupt. -/
  done : Bool
  /-- The signal that interrupted it, if one did. -/
  interrupted : Option Nat := none
  /-- The claims it released when interrupted. -/
  released : Nat := 0
  /-- The bounds at the start. -/
  start : Option CellVal := none
  /-- What it printed after each batch. -/
  statuses : Array Status
  /-- The cells computed here. -/
  computed : Nat
  /-- The cost of each depth here. -/
  costs : List (Nat × DepthCost)
  /-- The bounds at the end. -/
  value : Option CellVal
  /-- The samples log, if sampling. -/
  samplesFile : Option System.FilePath := none
  /-- The leaves written to it. -/
  sampled : Nat := 0

/-- Runs `u2-deepen` (see the module docstring) with the settings `cfg`. -/
def deepen (cfg : Config) : IO Report := do
  if cfg.step == 0 then throw (IO.userError "--step must be positive")
  let t0 ← IO.monoMsNow
  let threads ← if cfg.threads == 0 then hwThreads else pure cfg.threads
  let (s, o, P, note) ← openDeepen cfg.root cfg.fuel cfg.R0 cfg.share cfg.cl
  let ref0 ← refineStore s P
  let weightsOf (cells : Array Cell) : Array Nat :=
    cells.map fun c => ((c.job (settingsAt o.fuel o.R0)).map Job.weight).getD 0
  -- Printing never fails: after an interrupt the pipe to a `tee` may be gone, and the claims
  -- must still be released.
  let say (msg : String) : IO Unit := do
    if cfg.verbose then
      try
        IO.println msg
        (← IO.getStdout).flush
      catch _ => pure ()
  let interrupted : IO (Option Nat) := match cfg.interrupt with
    | some r => r.get
    | none => pure none
  if let some n := note then say s!"note: {n}"
  say s!"the store {s.dir}: {P.live.length} cells of u2Partition {o.fuel} {o.R0} {o.R0} 0 {o.share} (partition {s.part.id}){splitsText ref0}; depths {o.R0}, {o.R0 + cfg.step}, … to {(cfg.to.map toString).getD "none"}, on {threads} threads, code {cfg.code}"
  say s!"untrusted: the precision -log2(hi - lo) below is that of the bounds from the facts in the store; `u2-seal` proves them"
  let budget := threads.toFloat * cfg.batchMs.toFloat * 1e6
  let unknown := budget / (4 * threads).toFloat
  s.withLog fun log => do
    let t0ns ← IO.monoNanosNow
    let slog ← cfg.sampleRate.mapM (openSamples log t0ns)
    if let some (p, _) := slog then
      say s!"leaf samples (untrusted), about {(cfg.sampleRate.map (·.text)).getD ""} leaves kept per CPU-second, each with a probability proportional to its width: {p}"
    let queue ← IO.mkRef ([] : List Item)
    let results ← IO.mkRef (#[] : Array Done)
    let started ← IO.mkRef (#[] : Array Started)
    let stop ← IO.mkRef false
    let held ← IO.mkRef ({} : Std.HashSet String)
    -- Set on an interrupt: the workers are left to the end of the process, not waited for.
    let abandon ← IO.mkRef false
    let workers ← startWorkers threads cfg.sampleRate t0ns queue started results stop
    let beat ← startHeldBeat held cfg.cl stop
    try
      let mut ref := ref0
      let mut live := ref.live
      let mut cells := live.toArray
      let mut weights := weightsOf cells
      let mut sampled := 0
      let mut v ← View.refresh {} s cfg.verbose log.path
      let mut bdm : Breakdowns ← if slog.isSome then readBreakdowns s.dir else pure {}
      let value0 := ref.value v
      let p0 := value0.bind precisionOf
      let depthsNow (v : View) (live : List Cell) : String :=
        let (bd, nf) := byDepth v live
        depthsLine bd nf (live.filter v.exact).length
      say s!"{clock 0} start · {v.facts} facts in the store · precision {precisionText p0} · {depthsNow v live}"
      let mut round := (progressOf v ref o.R0 cfg.step cfg.to).target
      if let some T := round then say s!"{clock 0} round →{T} · {depthsNow v live}"
      let mut statuses : Array Status := #[]
      let mut measured ← readTimings s.dir
      let mut costs : Std.HashMap Nat DepthCost := {}
      -- The batches claimed and not finished: their cells left, cells, depths, nanoseconds and
      -- start (ms).
      let mut open_ : Std.HashMap Nat (Nat × Nat × List Nat × Nat × Nat) := {}
      let mut pending : Std.HashSet (String × Nat) := {}
      let mut nb := 0
      let mut computed := 0
      let mut told := false
      let mut done := false
      let mut claiming := true
      let mut nextTry := 0
      let mut intr : Option Nat := none
      repeat
        -- An interrupt: stop at once, dropping the cells in progress.
        if let some n := (← interrupted) then
          intr := some n
          break
        -- Store what the workers computed, and release its claims.
        let res ← results.modifyGet fun r => (r, #[])
        -- After the results: every cell among them started before it was pushed, so its start
        -- line comes before its cell line.
        let sts ← started.modifyGet fun r => (r, #[])
        if let some (_, h) := slog then
          unless sts.isEmpty do
            h.putStr (String.join (sts.toList.map fun (it, w, t) =>
              LeafSample.startLine it.cell.key it.d w t it.est.toUInt64.toNat ++ "\n"))
            h.flush
        if !res.isEmpty then
          let fs := res.map fun r => factOf r.item.cell r.item.st r.val cfg.code
          log.append fs.toList
          v := v.add s fs
          if let some (_, h) := slog then
            let xs := res.filterMap (·.sample)
            let ls := res.flatMap fun r =>
              (r.sample.map (·.lines cfg.code r.item.est.toUInt64.toNat r.ns r.worker r.start)).getD #[]
            h.putStr (String.join (ls.toList.map (· ++ "\n")))
            h.flush
            sampled := sampled + xs.foldl (· + ·.recs.size) 0
            bdm := xs.foldl (fun m x => m.add x.cell.key x.st x.textWidth x.restWidth) bdm
          for r in res do
            let q := s.claimFile (claimKey r.item.d r.item.cell)
            held.modify (·.erase q.toString)
            release q
            pending := pending.erase (r.item.cell.key, r.item.d)
            measured := measured.insert r.item.cell.key (r.item.d, r.ns)
            costs := costs.insert r.item.d ((costs.getD r.item.d {}).add r.item.cell.key r.ns)
            if let some (n, k, ds, ns, t) := open_[r.item.batch]? then
              open_ := open_.insert r.item.batch (n - 1, k, ds, ns + r.ns, t)
          computed := computed + res.size
          -- A line after each batch that is done.
          let fin := ((open_.toArray.filter fun (_, (n, _)) => n == 0).qsort (·.1 < ·.1))
          unless fin.isEmpty do
            v ← v.refresh s cfg.verbose log.path
            let (bd, nf) := byDepth v live
            let value := ref.value v
            let precision := value.bind precisionOf
            let progress := progressOf v ref o.R0 cfg.step cfg.to
            let text := if slog.isSome then textShare v live bdm else none
            let ms := (← IO.monoMsNow) - t0
            let exact := (live.filter v.exact).length
            for (b, (_, k, ds, ns, tb)) in fin do
              open_ := open_.erase b
              let st : Status :=
                { batch := b, ms, cells := k, depths := ds, byDepth := bd, missing := nf, exact, value,
                  precision, progress, text }
              statuses := statuses.push st
              say (batchLine ms b p0 precision progress text k ds (t0 + ms - tb) ns)
            if progress.target != round then
              round := progress.target
              if let some T := round then say s!"{clock ms} round →{T} · {depthsNow v live}"
        if claiming then
          if cfg.batches.any (nb ≥ ·) then claiming := false
          else if let some sec := cfg.seconds then
            if nb > 0 && (← IO.monoMsNow) ≥ t0 + 1000 * sec then claiming := false
        -- Claim a batch once the cells waiting for a thread are less than half a batch of work.
        let now ← IO.monoMsNow
        let queued := (← queue.get).foldl (fun a it => a + it.est) 0
        if claiming && now ≥ nextTry && queued < budget / 2 then
          -- New splits: the frontier changes, and the facts are read again with its keys.
          let ks ← s.readSplits
          if ks.size != ref.keys.size then
            ref ← refineWith s P ks
            live := ref.live
            cells := live.toArray
            weights := weightsOf cells
            say s!"{clock (now - t0)} splits · {ref.keys.size} splits in the store · {ref.live.length} live cells"
          v ← v.refresh s cfg.verbose log.path
          -- The candidates, with their depths and estimated nanoseconds.
          let mean (d : Nat) : Option Float := (costs[d]?).bind fun c =>
            if c.cells == 0 then none else some (c.ns.toFloat / c.cells.toFloat)
          let grow (k : Nat) : Float := Float.pow costGrowth (k.toFloat / 4)
          -- A cell not measured takes its share of the nearest node above it that was.
          let est (c : Cell) (d : Nat) : Option Float :=
            match (ref.lineage c).findSome? fun (a, w) => (measured[a.key]?).map (w, ·) with
            | some (w, r, ns) => some (w * ns.toFloat * grow (d - r))
            | none => (mean d).orElse fun _ => (mean (d - cfg.step)).map (· * grow cfg.step)
          let mut cands : Array (Nat × Nat × Option Float) := #[]
          for h : i in [0:cells.size] do
            let d := nextDepth o.R0 cfg.step (ref.depth? v cells[i])
            if cfg.to.all (d ≤ ·) && !v.exact cells[i] && !pending.contains (cells[i].key, d) then
              cands := cands.push (i, d, est cells[i] d)
          if cands.isEmpty then
            if pending.isEmpty then
              done := true
              claiming := false
            else nextTry := now + 50
          else
            let keyed := cands.map fun (i, d, e) =>
              ((i, d, gapRate (ref.gap v cells[i]!) (e.getD unknown), weights[i]!), e)
            let sorted := (keyed.qsort fun a b => candBefore a.1 b.1).map fun ((i, d, _), e) =>
              (i, d, e)
            -- Claim about `batchMs` of work per thread.
            let fsNow ← Store.fsNowMs s.dir
            let mut acc : Float := 0
            let mut claimed : Array (Nat × Nat × Float) := #[]
            for (i, d, e) in sorted do
              if acc ≥ budget then break
              if ← claimCell s (claimKey d cells[i]!) fsNow then
                claimed := claimed.push (i, d, e.getD unknown)
                acc := acc + e.getD unknown
            if claimed.isEmpty then
              if pending.isEmpty && !told then
                say s!"waiting for {sorted.size} cells that other processes claimed"
                told := true
              nextTry := now + (if pending.isEmpty then cfg.cl.pollMs else 50)
            else
              told := false
              -- Read again: another process may have stored some of them and released its claims.
              v ← v.refresh s cfg.verbose log.path
              let mut kept : Array (Nat × Nat × Float) := #[]
              for (i, d, e) in claimed do
                if (v.depth? cells[i]!).all (· < d) then kept := kept.push (i, d, e)
                else release (s.claimFile (claimKey d cells[i]!))
              unless kept.isEmpty do
                nb := nb + 1
                -- The most expensive first, whatever their depth, so that the batch ends evenly.
                let gap (c : Cell) (d : Nat) : Option Float :=
                  (v.depth? c).map fun d0 => gapEst (v.val c) d0 d
                let items := (kept.qsort fun a b => a.2.2 > b.2.2).map fun (i, d, e) =>
                  ({ i, d, batch := nb, est := e, gap := gap cells[i]! d, cell := cells[i]!,
                     st := settingsAt o.fuel d } : Item)
                held.modify fun h => items.foldl (fun h it => h.insert (s.claimFile (claimKey it.d it.cell)).toString) h
                pending := items.foldl (fun p it => p.insert (it.cell.key, it.d)) pending
                let ds := ((Std.HashSet.ofArray (items.map (·.d))).toArray.qsort (· < ·)).toList
                open_ := open_.insert nb (items.size, items.size, ds, 0, ← IO.monoMsNow)
                queue.modify (· ++ items.toList)
        if !claiming && pending.isEmpty then break
        IO.sleep 5
      let mut released := 0
      if let some n := intr then
        -- Stop the heartbeat first, so that it cannot rewrite a claim after it is released, then
        -- release every claim held; the workers are not waited for.
        abandon.set true
        queue.set []
        stop.set true
        discard <| IO.wait beat
        let hs ← held.get
        held.set {}
        for q in hs do release q
        released := hs.size
        say s!"{clock ((← IO.monoMsNow) - t0)} interrupted by {Interrupt.signalName n}: released {released} claims, dropped the {pending.size} cells claimed and not stored; rerun to resume"
      let bad := v.inconsistent
      unless bad.isEmpty do
        try IO.eprintln s!"error: the facts of {bad.size} cells do not intersect, so a producer is unsound (`u2-store-status` lists them): their values are left out"
        catch _ => pure ()
      let byCost := (costs.toArray.qsort (·.1 < ·.1)).toList
      if intr.isNone then
        for (d, c) in byCost do
          say s!"depth {d}: {c.cells} cells computed here, {fmtF (c.ns.toFloat / 1e9) 1} s of CPU; the largest, {c.maxKey}, {fmtF (c.maxNs.toFloat / 1e9) 2} s ({pct c.maxNs.toFloat c.ns.toFloat} of the depth's CPU)"
      let value := ref.value v
      let p := value.bind precisionOf
      let ch := changeText p0 p
      say s!"{clock ((← IO.monoMsNow) - t0)} end · precision {precisionText p0} → {precisionText p}{if ch.isEmpty then "" else s!" ({ch})"} · {computed} cells computed here · {depthsNow v live}"
      if done then
        say s!"every cell has a fact at depth {(cfg.to.map toString).getD "none"}"
      else if intr.isNone then
        say s!"stopped after {nb} batches: rerun to resume"
      if let some (p, _) := slog then say s!"{sampled} leaves sampled to {p}"
      let samplesFile := slog.map (·.1)
      return { done, interrupted := intr, released, start := value0, statuses, computed,
               costs := byCost, value, samplesFile, sampled }
    finally
      queue.set []
      stop.set true
      unless ← abandon.get do
        for w in workers do discard <| IO.wait w
        discard <| IO.wait beat
      for q in ← held.get do release q
      if let some (_, h) := slog then try h.flush catch _ => pure ()

/-- The number of `s`, or `none` for `"none"`; anything else is an error naming the option
`flag`. -/
def optNat (flag s : String) : Except String (Option Nat) :=
  if s == "none" then .ok none else
    match s.toNat? with
    | some n => .ok (some n)
    | none => .error s!"--{flag} takes a number or `none`, not {s}"

/-- The rate of `--sample-rate`: a decimal, or `none` for no samples. -/
def optRate (s : String) : Except String (Option LeafSample.Rate) :=
  if s == "none" then .ok none else
    match LeafSample.Rate.parse? s with
    | some r => .ok (some r)
    | none => .error s!"--sample-rate takes a decimal or `none`, not {s}"

/-- `u2-deepen` with its options: the exit code `0` when every cell has a fact at `--to`,
`exitStopped` when it stopped by `--seconds` or `--batches`, and `Interrupt.exitSignal n` (`128 + n`)
when the signal `n` (SIGINT, SIGTERM or SIGHUP) interrupted it. Then it exits the process at once,
once the claims are released and the logs closed, without waiting for the cells in progress. -/
def u2DeepenCmd (R0 step threads fuel : Nat) (to seconds batches store sampleRate : String) :
    IO UInt32 := do
  let opts := do
    return (← optNat "to" to, ← optNat "seconds" seconds, ← optNat "batches" batches,
      ← optRate sampleRate)
  match opts with
  | .error e =>
    IO.eprintln s!"omega u2-deepen: {e}"
    return exitUsage
  | .ok (to, seconds, batches, sampleRate) =>
    if step == 0 then
      IO.eprintln "omega u2-deepen: --step must be positive"
      return exitUsage
    let w ← Interrupt.watch
    let cfg : Config :=
      { root := store, R0, to, step, seconds, batches, threads, fuel, sampleRate }
    let r ← try deepen { cfg with interrupt := some w.flag } finally w.stop
    if let some n := r.interrupted then
      try (← IO.getStdout).flush catch _ => pure ()
      IO.Process.exit (Interrupt.exitSignal n).toUInt8
    return if r.done then 0 else exitStopped

/-! ### `u2-seal` -/

/-- The assignment of the settings `m` by cell key, `dflt` for the other cells. -/
def assignmentOf (m : Std.HashMap String Settings) (dflt : Settings) : Assignment :=
  fun c => m.getD c.key dflt

/-- The key line of an assignment file of the partition `id`. -/
def assignmentKey (id : String) : String := s!"u2 seal assignment partition {id}"

/-- The line of the settings `st`. -/
def settingsText (st : Settings) : String := s!"R {st.R} t {st.t} td {st.td} fuel {st.fuel}"

/-- The text of an assignment file after its key line: the default settings, then the splits after
the store's (`Refined.extra`), if any, then each cell's settings. -/
def assignmentText (dflt : Settings) (cells : List (Cell × Settings))
    (splits : List (List Nat) := []) : String :=
  s!"default {settingsText dflt}\n" ++
    String.join (splits.map fun p => s!"split {Cell.key ⟨p⟩}\n") ++
    String.join (cells.map fun (c, st) => s!"cell {c.key} {settingsText st}\n")

/-- The settings of the words `R r t t td d fuel f`. -/
def parseSettings : List String → Option Settings
  | ["R", R, "t", t, "td", td, "fuel", fuel] => do
    return ⟨← R.toNat?, ← t.toNat?, ← td.toNat?, ← fuel.toNat?⟩
  | _ => none

/-- The default and the settings by cell key of the text `assignmentText` wrote (its splits are
read by `parseAssignmentSplits`). -/
def parseAssignment (s : String) : Option (Settings × Std.HashMap String Settings) := do
  let d :: ls := (s.splitOn "\n").dropLast | none
  let "default" :: dw := d.splitOn " " | none
  let dflt ← parseSettings dw
  let m ← ls.foldlM (fun (m : Std.HashMap String Settings) l => do
    match l.splitOn " " with
    | ["split", _] => return m
    | "cell" :: k :: w => return m.insert k (← parseSettings w)
    | _ => none) {}
  return (dflt, m)

/-- The splits of the text `assignmentText` wrote, in order. -/
def parseAssignmentSplits (s : String) : Option (List (List Nat)) :=
  ((s.splitOn "\n").filterMap fun l => match l.splitOn " " with
    | ["split", k] => some k
    | _ => none).mapM fun k => (Cell.ofKey? k).map (·.path)

/-- The sum of the values `vals` of the live cells of `P` (`Partition.live`), in order, if the
cells cover the frontier (`Partition.Covers`): what `u2-seal` computes, with each value computed in
a task of its own. -/
def sealOf (P : Partition) (vals : List CellVal) : Option CellVal :=
  if P.Covers then some (CellVal.sum vals) else none

/-- **The glue of `u2-seal`**: values computed one per live cell, each the cell's `Cell.val` at its
settings, summed by `sealOf`, are `Partition.coverValueAt`, whose bounds `Ω_U2_bounds_cover`
proves. -/
theorem sealOf_eq {P : Partition} {A : Assignment} {vals : List CellVal}
    (hl : vals.length = P.live.length)
    (hv : ∀ i (h₁ : i < vals.length) (h₂ : i < P.live.length),
      vals[i] = P.live[i].val (A P.live[i])) :
    sealOf P vals = P.coverValueAt A := by
  have : vals = P.live.map fun c => c.val (A c) :=
    List.ext_getElem (by simp [hl]) fun i h₁ h₂ => by simp [hv i h₁ (by simpa using h₂)]
  subst this
  rfl

/-- What `u2-seal` computed. -/
structure Sealed where
  /-- The proved bounds: `sealOf` of the live cells' values at the assignment. -/
  value : Option CellVal
  /-- The store's bounds (untrusted). -/
  stored : Option CellVal
  /-- The default settings of the assignment. -/
  dflt : Settings
  /-- The settings of each live cell, in order. -/
  settings : List Settings
  /-- The assignment file. -/
  file : System.FilePath
  /-- Its hash. -/
  hash : String
  /-- The partition, as the bounds' theorem names it. -/
  partition : String
  /-- The partition the bounds are on: the store's cells refined by its splits (`Refined.part`). -/
  part : Partition

/-- Seals the store under `root` (see the module docstring) on `threads` worker threads (`0` for
every hardware thread). -/
def sealStore (root : System.FilePath) (threads : Nat) (verbose : Bool := true)
    (cl : Claims := {}) :
    IO Sealed := do
  let threads ← if threads == 0 then hwThreads else pure threads
  let (s, o, P, note) ← openExisting root cl
  let say (msg : String) : IO Unit := do
    if verbose then
      IO.println msg
      (← IO.getStdout).flush
  if let some n := note then say s!"note: {n}"
  let ref ← refineStore s P
  let live := ref.live
  let v ← View.refresh {} s verbose
  let dflt := settingsAt o.fuel o.R0
  let A : Assignment := fun c => ((ref.deepest? v c).map settingsOf).getD dflt
  let cells := live.toArray
  let items := cells.map fun c => (c, A c)
  let body := assignmentText dflt items.toList ref.extra
  let hash := Store.checkOf body
  let file := s.dir / s!"assignment-{hash}.txt"
  writeKeyed file (assignmentKey s.part.id) body
  let partition := if !ref.extra.isEmpty then
      s!"⟨{ref.part.R0}, S, C⟩ : Partition, with S the splits of the partition {s.part.id} of {s.dir} followed by those of the assignment file (`parseAssignmentSplits`), and C the partition's cells refined by them (`Refined.build`)"
    else if P.cells != P.frontier then
      s!"⟨{o.R0}, S, C⟩ : Partition, with S the splits and C the cells of the partition {s.part.id} of {s.dir}"
    else if o.splits == u2ChunkSplits o.fuel o.R0 o.R0 0 o.share then
      s!"u2Partition {o.fuel} {o.R0} {o.R0} 0 {o.share}"
    else s!"Partition.ofSplits {o.R0} S, with S the splits of the partition {s.part.id} of {s.dir}"
  let (bd, nf) := byDepth v live
  say s!"sealing the store {s.dir}: {cells.size} cells{if ref.keys.isEmpty then "" else s!" (its cells refined by {ref.keys.size} splits)"}; the settings of each cell's deepest fact (or of the nearest split cell above it with one), at each depth of its own: {depthText bd nf}{if nf > 0 then s!" (those with none at their split cell's, or else at depth {o.R0})" else ""}"
  say s!"the assignment: {file} (hash {hash}); computing every cell at it with this code ({cellCode}) on {threads} threads"
  let t0 ← IO.monoMsNow
  let far := t0 + 1000000000000
  let (out, _) ← pool threads items (fun (c, st) => c.val st) (fun x => decide (x.lo ≤ x.hi)) far far
  let some vals := out.mapM id | throw (IO.userError "a cell was not computed")
  let value := sealOf ref.part (vals.toList.map (·.2))
  let ms := (← IO.monoMsNow) - t0
  let stored := ref.value v
  if let some x := value then
    let (lo, hi) := x.bounds
    say s!"{lo} / 2^{x.exp} ≤ Ω_U2 ≤ {hi} / 2^{x.exp}   ({ms} ms)"
    say (sharedLine x.exp lo hi)
    say s!"  by Ω_U2_bounds_cover (in Chaitin.U2) on ({partition}).coverValueAt A, with A the assignment of the file {file} (hash {hash}; `Chaitin.U2.Deepen.parseAssignment`, `assignmentOf`), with Lean {Lean.versionString}"
  else say "the cells do not cover the frontier: no bounds"
  if let some y := stored then
    let (lo, hi) := y.bounds
    say s!"the store's bounds (untrusted: facts from the store): {lo} / 2^{y.exp} ≤ Ω_U2 ≤ {hi} / 2^{y.exp}"
    say (sharedLine y.exp lo hi)
  return { value, stored, dflt, settings := items.toList.map (·.2), file, hash, partition,
           part := ref.part }

/-! ### `u2-store-status`, `u2-store-compact` and `u2-store-purge` -/

/-- Prints what the store under `root` holds: its key, partition, logs, facts by depth and code,
cells by depth, bounds, and the cells whose facts do not intersect. -/
def storeStatus (root : System.FilePath) : IO UInt32 := do
  let (s, o, P, note) ← openExisting root
  let ref ← refineStore s P
  let cells := ref.live
  let v ← View.refresh {} s
  let logs ← s.logs
  let now ← Store.fsNowMs s.dir
  let live ← logs.filterM fun p => Store.isFresh (Store.livePath p) now s.cl.staleMs
  IO.println s!"the store {s.dir} (semantics and format {storeKey})"
  IO.println s!"  partition {s.part.id}: {P.cells.length} cells of u2Partition {o.fuel} {o.R0} {o.R0} 0 {o.share}"
  if let some n := note then IO.println s!"  note: {n}"
  IO.println s!"  {ref.keys.size} splits in {(← s.splitFiles).size} splits files; the frontier: {cells.length} live cells, {ref.children.size} split cells above them"
  IO.println s!"  {logs.size} logs ({live.size} being written), {v.facts} facts; skipped: {v.damaged} damaged lines, {v.torn} torn last lines, {v.purgedFacts} facts of purged codes, {v.unknown} of keys outside the partition"
  let fd := (v.byDepth.toArray.qsort (·.1 < ·.1)).toList
  IO.println s!"  facts at each depth: {depthText fd 0}"
  for (c, n) in (v.byCode.toArray.qsort (·.1 < ·.1)) do
    IO.println s!"  facts of the code {c}: {n}{if c == cellCode then " (this code)" else ""}"
  let (bd, nf) := byDepth v cells
  IO.println s!"  {if note.isSome || !ref.keys.isEmpty then "live " else ""}cells at each depth of their deepest fact: {depthText bd nf}"
  if let some x := ref.value v then
    for l in valueLines x do IO.println s!"  {l}"
    IO.println "  untrusted: facts from the store; `u2-seal` recomputes them"
  let bad := v.inconsistent
  if bad.isEmpty then IO.println "  no cell has facts that do not intersect"
  else
    IO.println s!"  error: the facts of {bad.size} cells do not intersect, so a producer is unsound:"
    for k in bad do
      if let some b := v.best[k]? then
        IO.println s!"    {k}: {b.loFact.body} and {b.hiFact.body}"
  return if bad.isEmpty then 0 else 1

/-- Prints what a compaction or a purge did. -/
def printCompacted (c : Store.Compacted) : IO Unit := do
  IO.println s!"rewrote {c.logs} logs into {(c.file.map toString).getD "none"}: {c.kept} facts kept, {c.dropped} dropped; {c.live} logs of running processes left alone"

/-! ### `u2-store-split` -/

/-- Why the cell of the key `k` cannot be split, if it cannot, where `live` holds the paths of the
live cells of the store's frontier (`Refined.live`): it must be one of them, and, at a finished
program, one whose data `dataSplits` splits. -/
def splitProblem (live : Std.HashSet (List Nat)) (k : String) : Option String :=
  match Cell.ofKey? k with
  | none => some s!"{k} is not a cell's key"
  | some c =>
    if !live.contains c.path then some s!"{k} is not a live cell of the store's frontier"
    else
      match c.state with
      | none => some s!"the text of {k} does not parse"
      | some s =>
        match s.finish with
        | some (P, d) =>
          if dataSplits P d then none
          else some s!"{k} is a program whose runs on its data followed by each word of fewer than 4 bits do not all read past their data within {dataSplitFuel} steps (`dataSplits`), so a shorter word may halt"
        | none => none

/-- What `splitStore` did. -/
structure SplitDone where
  /-- The store's refined partition before. -/
  before : Refined
  /-- And after. -/
  after : Refined
  /-- The splits file written. -/
  file : System.FilePath

/-- Splits the cells of the keys `keys` in the store under `root` (`Store.addSplits`), after
checking that each can be split (`splitProblem`): otherwise nothing is written. -/
def splitStore (root : System.FilePath) (keys : List String) (cl : Claims := {}) :
    IO SplitDone := do
  let (s, _, P, _) ← openExisting root cl
  let before ← refineStore s P
  if keys.isEmpty then throw (IO.userError "no key to split")
  let live := Std.HashSet.ofList (before.live.map (·.path))
  for k in keys do
    if let some why := splitProblem live k then
      throw (IO.userError s!"cannot split {k}: {why}; nothing was split")
  let file ← s.addSplits keys.eraseDups
  return { before, after := ← refineStore s P, file }

/-! ### The command table -/

/-- The commands of this module. -/
def commands : List Command := [
  { names := ["u2-deepen"], params := []
    flags := [opt "from" "60", opt "to" "none" .str, opt "step" "4", opt "seconds" "none" .str,
      opt "batches" "none" .str, opt "store" Store.defaultStore .str, opt "threads" "0",
      opt "fuel" "1000", opt "sample-rate" defaultSampleRate.text .str]
    help := s!"deepen the cells of the fixed partition of u2-run <from> by --step, from --from to --to, in batches on --threads worker threads (0: all), keeping each cell's value in the store and printing a line after each batch: the precision -log2(hi - lo) of the bounds (untrusted) and its change, the round, and the share of the gap in open text leaves; --seconds S or --batches N stop it (exit {exitStopped}), SIGINT, SIGTERM or SIGHUP at once, releasing its claims (exit 128 + the signal's number), and a rerun resumes; several processes may share the store; each valued cell's leaves with a positive width are sampled to a samples log in the store (untrusted), each leaf kept independently with a probability proportional to its width, about --sample-rate r leaves per CPU-second (a decimal; none: no samples)"
    run := fun a => u2DeepenCmd (a.nat 0) (a.nat 2) (a.nat 6) (a.nat 7) (a.str 1) (a.str 3)
      (a.str 4) (a.str 5) (a.str 8) },
  { names := ["u2-seal"], params := []
    flags := [opt "store" Store.defaultStore .str, opt "threads" "0"]
    help := "recompute every live cell of the store at the settings of its deepest fact with this code: the proved bounds of Ω_U2_bounds_cover, next to the store's"
    run := fun a => do discard <| sealStore (a.str 0) (a.nat 1); return 0 },
  { names := ["u2-store-status"], params := []
    flags := [opt "store" Store.defaultStore .str]
    help := "what the store holds: its partition, facts by depth and code, cells by depth, bounds (untrusted), and facts that do not intersect (exit 1)"
    run := fun a => storeStatus (a.str 0) },
  { names := ["u2-store-compact"], params := []
    flags := [opt "store" Store.defaultStore .str]
    help := "rewrite the logs of finished processes into one, keeping each cell's best facts by each code"
    run := fun a => do
      let (s, _) ← openExisting (a.str 0)
      printCompacted (← s.compact)
      return 0 },
  { names := ["u2-store-purge"], params := [req "code" .str]
    flags := [opt "store" Store.defaultStore .str]
    help := "drop the facts of the code key <code> (a producer found unsound), also those that running processes append later, and compact"
    run := fun a => do
      let (s, _) ← openExisting (a.str 1)
      printCompacted (← s.purge (a.str 0))
      return 0 },
  { names := ["u2-store-split"], params := [req "keys" .str]
    flags := [opt "store" Store.defaultStore .str]
    help := "split the live cells of the store's frontier with the comma-separated keys <keys>: each is replaced by the cells below it, one symbol (or, past a finished program, 4 data bits) longer, which u2-deepen values from the next depth after its deepest fact on, and whose sum bounds its value (the facts of a split cell stay in use)"
    run := fun a => do
      let keys := ((a.str 0).splitOn ",").filter (!·.isEmpty)
      let d ← splitStore (a.str 1) keys
      IO.println s!"split {keys.eraseDups.length} cells into {d.file}: the frontier has {d.after.live.length} live cells (it had {d.before.live.length}); the store has {d.after.keys.size} splits"
      return 0 }]

end Chaitin.U2.Deepen
