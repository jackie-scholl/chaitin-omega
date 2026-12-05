module

public import Chaitin.U2.Compare
public import Chaitin.U2.Deepen

/-!
# `omega u2-bench` and `omega u2-compare-units`: bounded units of a deepening round

A deepening round values every live cell of the store (`Chaitin.U2.Deepen`) at the depth `R`; its
cells range over four orders of magnitude in CPU time. A **unit** is a path (a `Cell` key) valued at
`R`, whose time is about `--target` seconds or less: a piece of the round small enough to rerun, time
and profile. Any path is a cell key (`Cell.ofKey?`), and a cell's value is the sum of the values of
its 16 children (its key and one more hex digit), which take about the same time together.

**`u2-bench R [--store DIR] [--units N] [--seed S] [--target S] [--threads T] [--run 1] [--save FILE]`**
draws `N` units of the round's CPU time at depth `R`:

* Each live cell of the store's frontier (its cells refined by its splits, `Refined.live`) whose
  facts do not pin its mass exactly (`View.exact`: `u2-deepen` deepens those no further) gets an
  estimated time at `R` (`estNs`), from the `cell` lines of the store's samples logs
  (`readAllTimings`): its time measured at `R` if there is one, or else its deepest time scaled by
  a growth per 4 bits (`fitGrowth`: the median over the cells measured at two depths of the growth
  between their two deepest, `defaultGrowth` when no cell has two). A cell with no time of its own
  takes its share (`Refined.lineage`) of the estimate of the nearest split cell above it with one,
  and one with neither gets the median estimate of the others.
* Systematic sampling with probability proportional to size (`ppsDraws`): the positions
  `(s + i) / N` of the total estimate, `i < N`, for a start `s` in `[0, 1)` drawn from `--seed`,
  each fall in one cell, at some position within it.
* A draw whose estimate is above the target descends (`descend`): the 16 children of its cell are
  timed at a shallower depth `R' = R − 4j` at which the cell should take a few seconds
  (`shallowDepth`), the child whose range of the cumulative times covers the draw's position is
  taken (`childAt`), with the position rescaled to it, and its estimate is the parent's times its
  share. Children whose path does not parse are trivial (their time is 0). The children of all the
  draws of one level are timed together on `--threads` threads (`pool`), with the settings of
  `u2-deepen` at `R'` (`settingsAt`).

So a draw lands in a unit with probability its estimate over the round's estimate, whatever the
shares measured at `R'`: each unit is an equal-weight draw of the round's CPU time, and per-unit
quantities (a profile's shares, a speed-up) average over the units without weights. The total
`T · mean(y / e)` of a quantity `y` measured on units of estimates `e`, for the round's estimate
`T`, estimates its total over the round without bias (`ppsEst`, Hansen–Hurwitz), whatever the
errors of the estimates, which only widen its error. A unit drawn twice counts twice.

It prints each unit: its key, its estimated seconds at `R` and its chain of shares (the cell and its
estimate, then each digit taken with its share and the depth it was timed at). With `--run 1` it
values the units at `R` with `u2-deepen`'s settings on `--threads` threads, each distinct key
once, and prints each unit's time and value, and the estimate of the round's CPU time with its
standard error. `--save FILE` writes the units to `FILE` (`unitsText`: the depth, the round's
estimate and each unit's key, estimate and chain), and `u2-bench --load FILE --run 1` reruns them.
It only reads the store: no claims, no facts, no samples.

**`u2-compare-units FILE A B [--threads T]`** values the units of `FILE` under the configurations
`A` and `B` of `Chaitin.U2.Compare` (its variants and knobs, applied after `td=R`, the data
threshold of `u2-deepen`), each unit's runs under `A` and `B` next to each other in the queue, and
prints each unit's times and gaps, and the ratios `B / A` of the round's CPU time and of its gap,
estimated from the units as above, with their errors (`ratioEst`): the units are a fixed sample
that represents the round, on which an optimization's cost and gain can be judged.

Untrusted: the times are wall-clock times on a loaded machine and nothing here is a proof.
-/

@[expose] public section

namespace Chaitin.U2.Bench

open Chaitin.Cli Chaitin.U2.Estimate Chaitin.U2.Run Chaitin.U2.Compare Chaitin.U2.Deepen

/-! ### Estimated times -/

/-- The measured times of the cells, by key: the depths and nanoseconds, by depth. -/
abbrev Timings := Std.HashMap String (Array (Nat × Nat))

/-- The timings `m` with the time `ns` of the cell `k` at the depth `R`, which replaces the one it
had at `R`. -/
def Timings.add (m : Timings) (k : String) (R ns : Nat) : Timings :=
  m.insert k (((m.getD k #[]).filter (·.1 != R)).push (R, ns) |>.qsort (·.1 < ·.1))

/-- The times of the `cell` lines (`LeafSample.parseCellNs`) of the samples logs in the directory
`dir`, the logs read in the order of their names. -/
def readAllTimings (dir : System.FilePath) : IO Timings := do
  let mut m : Timings := {}
  for e in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    unless e.fileName.startsWith "samples-" && e.fileName.endsWith ".log" do continue
    let h ← IO.FS.Handle.mk e.path .read
    repeat
      let l ← h.getLine
      if l.isEmpty then break
      if let some (k, R, ns) := LeafSample.parseCellNs ((l.splitOn "\n").headD "") then
        m := m.add k R ns
  return m

/-- The growth of a cell's time per 4 bits when no cell is measured at two depths. -/
def defaultGrowth : Float := 3.8

/-- The growth per 4 bits of the time of a cell measured at the depths and nanoseconds `ts` (by
depth), between its two deepest, if both took at least a millisecond. -/
def cellGrowth (ts : Array (Nat × Nat)) : Option Float := do
  guard (ts.size ≥ 2)
  let (ra, na) := ts[ts.size - 2]!
  let (rb, nb) := ts[ts.size - 1]!
  guard (ra < rb && na ≥ 1000000 && nb ≥ 1000000)
  return Float.exp ((nb.toFloat.log - na.toFloat.log) * 4 / (rb - ra).toFloat)

/-- The median of `xs` (the upper one of an even number), `none` when it is empty. -/
def median (xs : Array Float) : Option Float :=
  if xs.isEmpty then none else some (xs.qsort (· < ·))[xs.size / 2]!

/-- The growth per 4 bits of the timings `m`: the median of `cellGrowth`, and the number of cells
it is the median of. -/
def fitGrowth (m : Timings) : Option Float × Nat :=
  let gs := m.fold (fun acc _ ts => match cellGrowth ts with
    | some g => acc.push g
    | none => acc) #[]
  (median gs, gs.size)

/-- The estimated nanoseconds at the depth `R` of a cell measured at `ts` (by depth): its time at
`R`, or else its deepest time scaled by `g` per 4 bits; `none` with no time. -/
def estNs (g : Float) (R : Nat) (ts : Array (Nat × Nat)) : Option Float :=
  match ts.find? (·.1 == R) with
  | some (_, ns) => some ns.toFloat
  | none => ts.back?.map fun (r, ns) => ns.toFloat * Float.pow g ((R.toFloat - r.toFloat) / 4)

/-! ### Sampling -/

/-- The systematic sample with probability proportional to the weights `ws` of `n` draws from the
start `s` in `[0, 1)`: for each position `(s + i) / n` of the total, `i < n`, the index of the
item whose range of the cumulative weights holds it, and the position within that range, in
`[0, 1)`. Empty when no weight is positive. -/
def ppsDraws (ws : Array Float) (n : Nat) (s : Float) : Array (Nat × Float) := Id.run do
  let total := sumF ws
  if !(total > 0) then return #[]
  let at_ (k : Nat) : Float := (s + k.toFloat) / n.toFloat * total
  let mut out := #[]
  let mut cum := 0.0
  let mut k := 0
  let mut last := 0
  for i in [0:ws.size] do
    let w := ws[i]!
    if w > 0 then last := i
    for _ in [0:n] do
      unless k < n && at_ k < cum + w do break
      out := out.push (i, max 0 ((at_ k - cum) / w))
      k := k + 1
    cum := cum + w
  -- Positions that rounding left past the last range fall at its end.
  for _ in [k:n] do out := out.push (last, 1 - 1e-12)
  return out

/-- The child whose range of the cumulative times `ts` holds the position `p` (in `[0, 1)`) of the
parent's: its index, its share of the times and the position within its range; `none` when no
time is positive. -/
def childAt (ts : Array Float) (p : Float) : Option (Nat × Float × Float) :=
  match ppsDraws ts 1 p with
  | #[(i, q)] => some (i, ts[i]! / sumF ts, q)
  | _ => none

/-- The start in `[0, 1)` of the systematic sample of the seed `seed`. -/
def startOf (seed : Nat) : Float :=
  (LeafSample.next seed.toUInt64).1.toFloat / 18446744073709551616.0

/-- The estimate of the total of `ys` over the round from units drawn with probabilities
proportional to their estimates `es`, of total `T` (Hansen–Hurwitz): `T · mean(y / e)`, with the
variance `T² s² / n` of `n` independent draws (a single draw counts as 100% uncertain). -/
def ppsEst (T : Float) (es ys : Array Float) : Est :=
  let zs := (es.zip ys).map fun (e, y) => if e > 0 then y / e else 0
  let n := zs.size
  if n == 0 then 0 else
    let m := sumF zs / n.toFloat
    let s2 := if n < 2 then m * m else sumF (zs.map fun z => (z - m) * (z - m)) / (n - 1).toFloat
    ⟨T * m, T * T * s2 / n.toFloat⟩

/-! ### The descent -/

/-- The depth `R − 4j` (`j ≥ 1`) at which a cell estimated at `est` nanoseconds at `R` should take at
most `shallow` nanoseconds, for the growth `g` per 4 bits, but at least `bits` (the bits of its
children's paths plus 4), and at most `R`. -/
def shallowDepth (g est shallow : Float) (R bits : Nat) : Nat :=
  let j := if est ≤ shallow || g ≤ 1 then 1 else ((est / shallow).log / g.log).ceil.toUInt64.toNat
  min R (max (R - 4 * max 1 j) bits)

/-- The nanoseconds that a parent should take at the depth where its children are timed. -/
def shallowNs : Float := 2e9

/-- A draw on its way down: its cell, its estimated nanoseconds at `R`, its position within the
cell, the chain of shares and whether its cell cannot be split (its children took no time). -/
structure Draw where
  /-- The cell. -/
  cell : Cell
  /-- Its estimated nanoseconds at `R`. -/
  est : Float
  /-- The draw's position within it. -/
  pos : Float
  /-- The cell drawn and its estimate, then each digit taken with its share and depth. -/
  chain : Array String
  /-- Whether the cell cannot be split. -/
  stuck : Bool := false
  deriving Inhabited

/-- The 16 children of the cell `c`. -/
def children (c : Cell) : Array Cell := (Array.range 16).map fun d => ⟨c.path ++ [d]⟩

/-- The draw `d` after one step down, given the times `ts` of its cell's 16 children at the depth
`r`: the child that holds its position, or `d` stuck when no time is positive. -/
def Draw.step (d : Draw) (ts : Array Float) (r : Nat) : Draw :=
  match childAt ts d.pos with
  | some (i, sh, q) =>
    { cell := ⟨d.cell.path ++ [i]⟩, est := d.est * sh, pos := q
      chain := d.chain.push s!"+{hexDigit i} {fmtF (100 * sh) 1}% at {r}" }
  | none => { d with stuck := true }

/-- The seconds of `ns`, with `d` decimals. -/
def secs (ns : Float) (d : Nat := 2) : String := fmtF (ns / 1e9) d

/-- Takes every draw of `ds` whose estimate is above `target` nanoseconds down to a sub-cell (see
the module docstring), level by level, each level's children timed together on `workers` threads;
the draws and the number of runs timed. Exits with code 1 when a level is not done by `hard`
(monotonic ms). -/
def descend (R : Nat) (g target : Float) (workers : Nat) (ds : Array Draw) (hard : Nat) :
    IO (Array Draw × Nat) := do
  let mut ds := ds
  let mut runs := 0
  for _ in [0:64] do
    let act := (Array.range ds.size).filter fun i => ds[i]!.est > target && !ds[i]!.stuck
    if act.isEmpty then break
    -- The distinct cells to split, each with its depth.
    let mut idx : Std.HashMap String Nat := {}
    let mut parents : Array (Cell × Nat) := #[]
    for i in act do
      let d := ds[i]!
      unless idx.contains d.cell.key do
        idx := idx.insert d.cell.key parents.size
        parents := parents.push
          (d.cell, shallowDepth g d.est shallowNs R (4 * (d.cell.path.length + 1) + 4))
    let items := parents.flatMap fun (c, r) => (children c).map (·, r)
    let (out, _) ← pool workers items (fun (c, r) => c.val (settingsAt 1000 r))
      (fun v => v.lo ≤ v.hi) hard hard
    runs := runs + items.size
    let mut ts : Array Float := #[]
    for (x, (c, _)) in out.zip items do
      match x with
      | some (ns, _) => ts := ts.push (if c.state.isSome then ns.toFloat else 0)
      | none =>
        IO.eprintln s!"u2-bench: the children of the cells were not timed by the deadline; give a larger --target"
        IO.Process.exit 1
    for i in act do
      let d := ds[i]!
      let p := idx[d.cell.key]!
      ds := ds.set! i (d.step (ts.extract (16 * p) (16 * p + 16)) parents[p]!.2)
  return (ds, runs)

/-! ### The units file -/

/-- A unit: its key, its estimated nanoseconds at the depth of its file, and its chain. -/
structure BenchUnit where
  /-- The key of its cell. -/
  key : String
  /-- Its estimated nanoseconds. -/
  est : Float
  /-- Its chain of shares. -/
  chain : String
  deriving Inhabited, BEq, Repr

/-- The units' file: a first line, the depth `R`, the round's estimate `T` (in microseconds, as the
units' estimates) and a line per unit. -/
def unitsText (R : Nat) (T : Float) (us : Array BenchUnit) : String :=
  let us' := us.map fun u => s!"unit\t{u.key}\t{u.est.round.toUInt64.toNat / 1000}\t{u.chain}\n"
  s!"u2-bench units\nR\t{R}\ntotal_us\t{T.round.toUInt64.toNat / 1000}\n" ++ String.join us'.toList

/-- The depth, the round's estimate in nanoseconds and the units of a units' file, or an error. -/
def parseUnits (s : String) : Except String (Nat × Float × Array BenchUnit) := do
  let ls := (s.splitOn "\n").filter (!·.isEmpty)
  let "u2-bench units" :: rest := ls | throw "not a units file of u2-bench"
  let mut depth : Option Nat := none
  let mut total : Option Float := none
  let mut us : Array BenchUnit := #[]
  for l in rest do
    match l.splitOn "\t" with
    | ["R", r] => depth := r.toNat?
    | ["total_us", t] => total := t.toNat?.map (1000 * ·.toFloat)
    | ["unit", k, e, ch] =>
      let some _ := Cell.ofKey? k | throw s!"not a cell key: {k}"
      let some e := e.toNat? | throw s!"not an estimate: {e}"
      us := us.push { key := k, est := 1000 * e.toFloat, chain := ch }
    | _ => throw s!"cannot read the line {l}"
  let some R := depth | throw "no depth line"
  let some T := total | throw "no total line"
  return (R, T, us)

/-! ### `u2-bench` -/

/-- The live cells of the store under `root`'s frontier (its cells refined by its splits,
`refineStore`) that are not exact, the refined partition and the number of exact ones left out,
from its partition, its splits and its facts, read without writing anything. -/
def openCells (root : System.FilePath) : IO (System.FilePath × List Cell × Refined × Nat) := do
  let dir := root / storeKey
  let some q ← Store.readPartition dir
    | throw (IO.userError s!"there is no store at {dir}")
  let (_, P, _) ← IO.ofExcept (cellsOf q |>.mapError IO.userError)
  let s : Store.Store :=
    { dir, sem := storeKey, part := q, keys := Std.HashSet.ofList q.cells.toList,
      known := ← IO.mkRef {}, cl := {} }
  let r ← refineStore s P
  let v ← View.refresh {} s false
  let live := r.live
  let cells := live.filter (!v.exact ·)
  return (dir, cells, r, live.length - cells.length)

/-- The gap `hi − lo` of a cell's value in units of `2^{-R}`. -/
def gapAt (R : Nat) (v : CellVal) : Float := Float.scaleB (gapOf v) R

/-- Values the units `us` at `R` on `workers` threads, each distinct key once, and prints each
unit's time and value and the estimate of the round's CPU time from the round's estimate `T`. -/
def runUnits (R : Nat) (T : Float) (us : Array BenchUnit) (workers : Nat) : IO Unit := do
  let keys := us.foldl (fun (a : Array String) u => if a.contains u.key then a else a.push u.key) #[]
  let cells := keys.filterMap Cell.ofKey?
  let t0 ← IO.monoMsNow
  let (out, _) ← pool workers cells (fun c => c.val (settingsAt 1000 R)) (fun v => v.lo ≤ v.hi)
    (t0 + 1000000000) (t0 + 1000000000)
  let byKey : Std.HashMap String (Nat × CellVal) :=
    (keys.zip out).foldl (fun m (k, x) => match x with
      | some r => m.insert k r
      | none => m) {}
  IO.println s!"ran {keys.size} distinct units at depth {R} on {workers} threads in {(← IO.monoMsNow) - t0} ms:"
  let mut ms : Array Float := #[]
  for (u, i) in us.zipIdx do
    let (ns, v) := byKey.getD u.key (0, .trivial)
    ms := ms.push ns.toFloat
    IO.println s!"  {pad 2 (toString (i + 1))} {u.key}: {secs ns.toFloat} s (estimated {secs u.est}, ratio {fmtF (ns.toFloat / max u.est 1) 2}), exp {v.exp} lo {v.lo} hi {v.hi}, gap {fmtS (gapAt R v) 3} / 2^{R}"
  let e := ppsEst T (us.map (·.est)) ms
  IO.println s!"round's CPU time at {R}: {fmtCI (e.val / 1e9) (e.var.sqrt / 1e9) 0} s (standard error {fmtF (e.var.sqrt / 1e9) 0} s; the timings' estimate {secs T 0} s), as timed on {workers} threads"

/-- Prints the units `us` at the depth `R` of the round's estimate `T`. -/
def printUnits (R : Nat) (T : Float) (us : Array BenchUnit) : IO Unit := do
  IO.println s!"{us.size} units at depth {R} of the round's estimated {secs T 0} CPU s, each an equal-weight draw of it:"
  for (u, i) in us.zipIdx do
    IO.println s!"  {pad 2 (toString (i + 1))} {u.key} {secs u.est} s: {u.chain}"

/-- `u2-bench`: see the module docstring. -/
def bench (R : Nat) (store : String) (n seed target threads run : Nat) (save load : String) :
    IO UInt32 := do
  let workers ← if threads == 0 then hwThreads else pure threads
  if load != "none" then
    let (R, T, us) ← match parseUnits (← IO.FS.readFile load) with
      | .ok x => pure x
      | .error e => IO.eprintln s!"u2-bench: {load}: {e}"; return 2
    printUnits R T us
    if run == 1 then runUnits R T us workers
    return 0
  if R == 0 || n == 0 then
    IO.eprintln "u2-bench: give a depth R and --units N > 0, or --load FILE"
    return exitUsage
  let tStart ← IO.monoMsNow
  IO.println s!"u2-bench depth {R}, {n} units of at most about {target} s, seed {seed} (untrusted: timings and estimates)"
  let (dir, cells, ref, exact) ← openCells store
  let tm ← readAllTimings dir
  let (gf, ng) := fitGrowth tm
  let g := gf.getD defaultGrowth
  let est0 := cells.toArray.map fun c => (ref.lineage c).findSome? fun (a, w) =>
    (estNs g R (tm.getD a.key #[])).map (w * ·)
  let known := est0.filterMap id
  let fill := (median known).getD 1e9
  let ests := est0.map (·.getD fill)
  let atR := (cells.toArray.filter fun c => (tm.getD c.key #[]).any (·.1 == R)).size
  let T := sumF ests
  IO.println s!"  {cells.length} live cells of {dir} ({exact} exact, left out): {atR} measured at {R}, {known.size - atR} scaled from their deepest time by {fmtF g 2} per 4 bits ({match gf with | some _ => s!"the median over {ng} cells timed at two depths" | none => "the default"}), {ests.size - known.size} with no time at the median {secs fill} s"
  IO.println s!"  the round's estimated CPU time at {R}: {secs T 0} s"
  let s := startOf seed
  let ds := (ppsDraws ests n s).map fun (i, p) =>
    let c := cells.toArray[i]!
    ({ cell := c, est := ests[i]!, pos := p, chain := #[s!"{c.key} {secs ests[i]!} s"] } : Draw)
  let t1 ← IO.monoMsNow
  let (ds, runs) ← descend R g (1e9 * target.toFloat) workers ds (tStart + 170000)
  IO.println s!"  descent: {runs} child runs at shallow depths on {workers} threads in {(← IO.monoMsNow) - t1} ms"
  let us := ds.map fun d =>
    ({ key := d.cell.key, est := d.est, chain := ", ".intercalate d.chain.toList ++
      (if d.stuck then ", not split further (its children took no time)" else "") } : BenchUnit)
  printUnits R T us
  if save != "none" then
    IO.FS.writeFile save (unitsText R T us)
    IO.println s!"saved the units to {save}"
  if run == 1 then runUnits R T us workers
  IO.println s!"done in {(← IO.monoMsNow) - tStart} ms"
  return 0

/-! ### `u2-compare-units` -/

/-- The configuration `s` of `Chaitin.U2.Compare` for the units of depth `R`: its variants and
knobs applied after `td=R`, the data threshold of `u2-deepen`. -/
def unitVariant (R : Nat) (s : String) : Except String Variant := parseVariant s!"td={R},{s}"

/-- `u2-compare-units`: see the module docstring. -/
def compareUnits (path sa sb : String) (threads : Nat) : IO UInt32 := do
  let (R, T, us) ← match parseUnits (← IO.FS.readFile path) with
    | .ok x => pure x
    | .error e => IO.eprintln s!"u2-compare-units: {path}: {e}"; return 2
  let (ca, cb) ← match unitVariant R sa, unitVariant R sb with
    | .ok a, .ok b => pure (a, b)
    | .error e, _ | _, .error e =>
      IO.eprintln s!"u2-compare-units: {e}; configurations: {", ".intercalate (variants.map (·.1))}; knobs: {", ".intercalate (knobs.map (·.1))}"
      return 2
  let workers ← if threads == 0 then hwThreads else pure threads
  IO.println s!"u2-compare-units: {us.size} units at depth {R} of {path} (untrusted: timings)"
  IO.println s!"  A = {sa}: {ca.show}"
  IO.println s!"  B = {sb}: {cb.show}"
  let st : Settings := settingsAt 1000 R
  let keys := us.foldl (fun (a : Array String) u => if a.contains u.key then a else a.push u.key) #[]
  let jobs := keys.map fun k => ((Cell.ofKey? k).bind (·.job st))
  let t0 ← IO.monoMsNow
  let items := (Array.range keys.size).flatMap fun i => #[(i, 0), (i, 1)]
  let vals := #[ca.val R, cb.val R]
  let (out, _) ← pool workers items
    (fun (i, v) => match jobs[i]! with
      | some j => vals[v]! (freshJob j)
      | none => 0)
    forceRun (t0 + 1000000000) (t0 + 1000000000)
  IO.println s!"ran {keys.size} distinct units under A and B on {workers} threads in {(← IO.monoMsNow) - t0} ms:"
  let res (i v : Nat) : Float × Float :=
    match out[2 * i + v]!, jobs[i]! with
    | some (ns, x), some _ => (ns.toFloat, gapF x)
    | _, _ => (0, 0)
  let mut ta := #[]
  let mut tb := #[]
  let mut ga := #[]
  let mut gb := #[]
  for (u, k) in us.zipIdx do
    let i := (keys.idxOf? u.key).getD 0
    let (a, xa) := res i 0
    let (b, xb) := res i 1
    ta := ta.push a
    tb := tb.push b
    ga := ga.push xa
    gb := gb.push xb
    IO.println s!"  {pad 2 (toString (k + 1))} {u.key}: A {secs a} s, B {secs b} s (B / A {fmtF (b / max a 1) 3}); gap A {fmtS xa 3}, B {fmtS xb 3} / 2^{R}"
  let es := us.map (·.est)
  let est := ppsEst T es
  let cA := est ta
  let cB := est tb
  IO.println s!"CPU time of the round: A {fmtCI (cA.val / 1e9) (cA.var.sqrt / 1e9) 0} s, B {fmtCI (cB.val / 1e9) (cB.var.sqrt / 1e9) 0} s, as timed on {workers} threads"
  match ratioEst est ta tb with
  | some (ρ, s) => IO.println s!"  ratio B / A {fmtCI ρ s 3}"
  | none => IO.println "  ratio B / A: no time under A"
  match ratioEst est ga gb with
  | some (ρ, s) =>
    IO.println s!"gap of the round: ratio B / A {fmtCI ρ s 4}, precision B − A {precGainCI ρ s}"
  | none => IO.println "gap of the round: no gap under A"
  IO.println "  for reference, one more depth step gives about +0.8 precision for 1.5–2× the time"
  return 0

/-! ### The command table -/

/-- The commands of this module. -/
def commands : List Command := [
  { names := ["u2-bench"]
    params := [opt "R" "0"]
    flags := [opt "store" Store.defaultStore .str, opt "units" "12", opt "seed" "2026",
      opt "target" "20", opt "threads" "0", opt "run" "0", opt "save" "none" .str,
      opt "load" "none" .str]
    help := "draw --units units of the CPU time of the deepening round at depth R of the store, each a sub-cell estimated at most about --target seconds, with probability proportional to its estimated time (untrusted, reads the store only); --run 1 values them at R and estimates the round's CPU time; --save FILE writes them, --load FILE reads them back"
    run := fun a => bench (a.nat 0) (a.str 1) (a.nat 2) (a.nat 3) (a.nat 4) (a.nat 5) (a.nat 6)
      (a.str 7) (a.str 8) },
  { names := ["u2-compare-units"]
    params := [req "FILE" .str, req "A" .str, req "B" .str]
    flags := [opt "threads" "0"]
    help := "value the units of u2-bench --save FILE under configurations A and B of u2-compare (after td=R) and estimate the ratios B / A of the round's CPU time and gap (untrusted)"
    run := fun a => compareUnits (a.str 0) (a.str 1) (a.str 2) (a.nat 3) }]

end Chaitin.U2.Bench
