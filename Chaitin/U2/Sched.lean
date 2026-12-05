module

public import Chaitin.U2.LeafSample

/-!
# The cost model of `u2-deepen`'s scheduler

`u2-deepen` (`Chaitin.U2.Deepen`) values units: cells of the store's frontier, each at its next
depth. It keeps every unit under a budget of CPU time by splitting a cell predicted to take more
before it is claimed, and this module holds the pieces of that decision that need no store, which
`u2-bench` and `u2-cost-fit` share:

* **Measured times** (`Samples`, `readSamples`): the `cell` lines of the samples logs give each
  cell's nanoseconds at each depth it was walked (`LeafSample.parseCellNs`), and the walk's counts
  of each kind of event, in all and per child of the cell (`LeafSample.parseCellCost`).
* **Growth** (`fitGrowth`): a cell's time grows by a factor per 4 bits of depth, the median over
  the cells measured at two depths of the growth between their two deepest (`cellGrowth`). A cell's
  predicted time at a depth is its time measured there, or its deepest time scaled by that growth
  (`estNs`).
* **Shares** (`sharesOf`): a cell's time is shared among its children by the counts of its walk per
  child, each kind of event weighted by the fit of `u2-cost-fit` on the nanoseconds (`shareWeights`,
  `fitNonneg`: weights at least `0`), or uniformly when there is no fit or no counts. Valuing a cell
  as its children takes about its time.
* **The plan** (`planSplits`): a cell predicted over the budget is split, its children predicted at
  its time times their shares, and each still over it split in turn, a bounded number of levels deep.

Untrusted: predictions only decide which cells are split and the size of the batches; a split never
loosens the bounds (`Refined.best`).
-/

@[expose] public section

namespace Chaitin.U2.Sched

open Chaitin.U2 Chaitin.U2.LeafSample

/-! ### Measured times -/

/-- The measured times of the cells, by key: the depths and nanoseconds, by depth. -/
abbrev Timings := Std.HashMap String (Array (Nat × Nat))

/-- The timings `m` with the time `ns` of the cell `k` at the depth `R`, which replaces the one it
had at `R`. -/
def Timings.add (m : Timings) (k : String) (R ns : Nat) : Timings :=
  m.insert k (((m.getD k #[]).filter (·.1 != R)).push (R, ns) |>.qsort (·.1 < ·.1))

/-- What the samples logs give of the cost of the cells. -/
structure Samples where
  /-- The measured times. -/
  timings : Timings := {}
  /-- The `cell` lines with the columns of the walk's cost, in the order read. -/
  costs : Array CellCost := #[]
  /-- The deepest of them of each cell, the last read at its depth. -/
  deepest : Std.HashMap String CellCost := {}

/-- The samples `m` with the cost columns `c` of one more `cell` line. -/
def Samples.addCost (m : Samples) (c : CellCost) : Samples :=
  { m with
    costs := m.costs.push c
    deepest := if (m.deepest[c.key]?).all (·.R ≤ c.R) then m.deepest.insert c.key c else m.deepest }

/-- The samples `m` with what the line `l` of a samples log gives: its time and its cost columns,
if it is a `cell` line with them. -/
def Samples.addLine (m : Samples) (l : String) : Samples :=
  if !l.startsWith "cell\t" then m else
  let m := match parseCellNs l with
    | some (k, R, ns) => { m with timings := m.timings.add k R ns }
    | none => m
  match parseCellCost l with
  | some c => m.addCost c
  | none => m

/-- The samples of the samples logs in the directory `dir`, the logs read in the order of their
names. -/
def readSamples (dir : System.FilePath) : IO Samples := do
  let mut m : Samples := {}
  for e in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    unless e.fileName.startsWith "samples-" && e.fileName.endsWith ".log" do continue
    let h ← IO.FS.Handle.mk e.path .read
    repeat
      let l ← h.getLine
      if l.isEmpty then break
      m := m.addLine ((l.splitOn "\n").headD "")
  return m

/-- The times of the `cell` lines (`LeafSample.parseCellNs`) of the samples logs in the directory
`dir` (`readSamples`). -/
def readAllTimings (dir : System.FilePath) : IO Timings := return (← readSamples dir).timings

/-! ### Growth -/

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

/-! ### The fit of the nanoseconds to the counts of events -/

/-- The solution of `A x = b` for a square `A`, by Gaussian elimination with partial pivoting;
the unknowns of a pivot below `1e-12` get `0`. -/
def solve (A : Array (Array Float)) (b : Array Float) : Array Float := Id.run do
  let n := b.size
  let mut M := (A.zip b).map fun (r, y) => r.push y
  for c in [0:n] do
    let mut p := c
    for r in [c + 1:n] do
      if (M[r]!.getD c 0).abs > (M[p]!.getD c 0).abs then p := r
    if p != c then
      let rp := M[p]!
      M := (M.set! p M[c]!).set! c rp
    let piv := M[c]!.getD c 0
    if piv.abs < 1e-12 then continue
    for r in [0:n] do
      if r != c then
        let f := (M[r]!.getD c 0) / piv
        if f != 0 then
          let rc := M[c]!
          M := M.modify r fun row => (row.zip rc).map fun (x, y) => x - f * y
  return (Array.range n).map fun c =>
    let piv := M[c]!.getD c 0
    if piv.abs < 1e-12 then 0 else (M[c]!.getD n 0) / piv

/-- The weights of the least squares fit of `ys` by the rows `xs`, each row weighing `ws`, on the
terms `free`; `0` for the others and for a term that is `0` on every row. -/
def fitFree (xs : Array (Array Float)) (ys ws : Array Float) (free : Array Bool) : Array Float :=
  let m := free.size
  let norm := (Array.range m).map fun k =>
    Float.sqrt ((xs.zip ws).foldl (fun a (x, w) => a + w * (x.getD k 0) ^ 2) 0)
  let idx := (Array.range m).filter fun k => free.getD k false && norm.getD k 0 > 0
  let col (x : Array Float) (k : Nat) : Float := x.getD k 0 / norm.getD k 1
  let G := idx.map fun i => idx.map fun j =>
    (xs.zip ws).foldl (fun a (x, w) => a + w * col x i * col x j) 0 + if i == j then 1e-12 else 0
  let h := idx.map fun i => ((xs.zip ys).zip ws).foldl (fun a ((x, y), w) => a + w * col x i * y) 0
  let z := solve G h
  (Array.range m).map fun k =>
    match idx.idxOf? k with
    | some p => z.getD p 0 / norm.getD k 1
    | none => 0

/-- The weights, each at least `0`, of the fit of `ys` by the rows `xs` (each row weighing
`ws`): `fitFree` on every term, then without the most negative weight, until none is negative. -/
def fitNonneg (xs : Array (Array Float)) (ys ws : Array Float) (m : Nat) : Array Float := Id.run do
  let mut free := Array.replicate m true
  let mut w := fitFree xs ys ws free
  for _ in [0:m] do
    let mut worst : Option Nat := none
    for k in [0:m] do
      if free.getD k false && w.getD k 0 < 0 then
        if worst.all (w.getD k 0 < w.getD · 0) then worst := some k
    match worst with
    | none => break
    | some k =>
      free := free.set! k false
      w := fitFree xs ys ws free
  return w.map (max 0)

/-- The prediction of the weights `w` on the row `x`. -/
def predict (w x : Array Float) : Float := (w.zip x).foldl (fun a (u, v) => a + u * v) 0

/-- The names of the terms of the fit: the cell, then each kind of event. -/
def termNames : Array String := #["cell"] ++ kindNames

/-- The terms of the fit of a `cell` line: `1`, then its counts of each kind. -/
def termsOf (c : CellCost) : Array Float := #[1] ++ c.totals.map (·.toFloat)

/-! ### Shares -/

/-- The weights of the kinds of events (`kindNames`) by which a cell's time is shared among its
children: those of the least squares fit on the nanoseconds of the measured lines of `cs`
(`fitNonneg`, as `u2-cost-fit` prints it), without the term of the cell; `none` with fewer
measured lines than terms, or when every weight is `0`. -/
def shareWeights (cs : Array CellCost) : Option (Array Float) :=
  let cs := cs.filter (·.ns > 0)
  if cs.size < termNames.size then none else
    let w := (fitNonneg (cs.map termsOf) (cs.map (·.ns.toFloat)) (cs.map fun _ => 1)
      termNames.size).extract 1 termNames.size
    if w.all (· == 0) then none else some w

/-- The shares of a cell's time of its children with the last symbols `ds`, by the counts of its
walk `c` per child weighted by `w`: each child's weighted counts over their sum; `none` when the
sum is not positive. -/
def childShares (w : Array Float) (c : CellCost) (ds : List Nat) : Option (List Float) :=
  let cost (d : Nat) : Float := match c.children.lookup d with
    | some xs => predict w (xs.map (·.toFloat))
    | none => 0
  let cs := ds.map cost
  let t := cs.foldl (· + ·) 0
  if t > 0 then some (cs.map (· / t)) else none

/-- The shares of the time of the cell `c` of its children `ks` (cells one symbol longer):
`childShares` by the weights `w` and the cost columns of `c`'s deepest walk in `deepest`, or else
the same share for each. -/
def sharesOf (w : Option (Array Float)) (deepest : Std.HashMap String CellCost) (c : Cell)
    (ks : List Cell) : List Float :=
  let ds := ks.map fun k => k.path.getD c.path.length 16
  match w.bind fun w => (deepest[c.key]?).bind fun x => childShares w x ds with
  | some sh => sh
  | none => ks.map fun _ => 1 / ks.length.toFloat

/-! ### The plan -/

/-- The splits that bring the predicted nanoseconds `e` of the cell `c` under the budget `B`, at
most `n` levels deep: none when `e ≤ B` (unless `force`), when `n = 0` or when `c` has no
children (`kids c` is empty); and else `c`, then those of each child, predicted at `e` times its
share (`share c (kids c)`). With the units that the splits leave, each with its prediction. -/
def planSplits (B : Float) (kids : Cell → List Cell) (share : Cell → List Cell → List Float) :
    Nat → Cell → Float → (force : Bool := false) → List Cell × List (Cell × Float)
  | 0, c, e, _ => ([], [(c, e)])
  | n + 1, c, e, force =>
    let ks := kids c
    if (e ≤ B && !force) || ks.isEmpty then ([], [(c, e)]) else
      let rs := (ks.zip (share c ks)).map fun (k, w) => planSplits B kids share n k (e * w)
      (c :: rs.flatMap (·.1), rs.flatMap (·.2))

end Chaitin.U2.Sched
