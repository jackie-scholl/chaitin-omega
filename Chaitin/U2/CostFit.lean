module

public import Chaitin.U2.Deepen

/-!
# `omega u2-cost-fit`: the cost of a walk from its counts of events

For every cell that `u2-deepen` values with leaf samples, its samples log has a `cell` line with
the walk's measured nanoseconds and its counts of each kind of event (`LeafSample.parseCellCost`).
The counts are deterministic, the nanoseconds are not. `u2-cost-fit` reads the `cell` lines of the
samples logs of a store (at the depth `--R`, or at every depth) and fits the nanoseconds to the
counts, `ns ≈ w₀ + Σ_k w_k · n_k` (`w₀` per cell) with every weight at least `0`, so that the
counts measure a walk's cost in nanoseconds of the machine that measured them. It prints two fits:
least squares on the nanoseconds, where the large cells weigh most, and on the relative error, where
every cell weighs the same. For each: the weights, the share of the time that each term explains,
`R²` on the nanoseconds, and the spread of the predicted time over the measured one.

The weights at least `0` come from least squares on the terms left, dropping the most negative one
at each step until none is negative (`fitNonneg`): an active-set method that never brings a dropped
term back, so not always the optimum of the constrained problem. The columns are scaled to a norm of
`1` before the normal equations are solved. Untrusted: diagnostics.
-/

@[expose] public section

namespace Chaitin.U2.CostFit

open Chaitin.Cli Chaitin.U2.LeafSample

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

/-- `R²` of the predictions `ps` of `ys`: `1 − Σ (y − p)² / Σ (y − ȳ)²`. -/
def rSquared (ys ps : Array Float) : Float :=
  let mean := ys.foldl (· + ·) 0 / ys.size.toFloat
  let res := (ys.zip ps).foldl (fun a (y, p) => a + (y - p) ^ 2) 0
  let tot := ys.foldl (fun a y => a + (y - mean) ^ 2) 0
  if tot > 0 then 1 - res / tot else 0

/-- The `q`-quantile of the sorted `xs` (the element at `⌊q · (n − 1)⌋`). -/
def quantile (xs : Array Float) (q : Float) : Float :=
  xs.getD (q * (xs.size - 1).toFloat).floor.toUInt64.toNat 0

/-- The names of the terms of the fit: the cell, then each kind of event. -/
def termNames : Array String := #["cell"] ++ kindNames

/-- The terms of the fit of a `cell` line: `1`, then its counts of each kind. -/
def termsOf (c : CellCost) : Array Float := #[1] ++ c.totals.map (·.toFloat)

/-- A number with about four significant digits. -/
def sig (x : Float) : String :=
  if x < 0 then "-" ++ sig' (-x) else sig' x
where
  /-- `sig` of a number at least `0`. -/
  sig' (x : Float) : String :=
    if x ≥ 1000 then fmtF x 0 else if x ≥ 10 then fmtF x 1 else if x ≥ 0.1 then fmtF x 3
    else if x == 0 then "0" else fmtF x 6

/-- The lines that describe the fit `w` of the measured nanoseconds `ys` by the rows `xs`. -/
def fitLines (title : String) (xs : Array (Array Float)) (ys w : Array Float) : List String :=
  let ps := xs.map (predict w)
  let total := ys.foldl (· + ·) 0
  let share (k : Nat) := xs.foldl (fun a x => a + w.getD k 0 * x.getD k 0) 0 / total
  let ratios := ((ps.zip ys).map fun (p, y) => p / y).qsort (· < ·)
  [title, s!"  {pad 9 "term"}  {pad 14 "ns per unit"}  share of the time"] ++
    (List.range termNames.size).map (fun k =>
      s!"  {pad 9 (termNames.getD k "")}  {pad 14 (sig (w.getD k 0))}  {fmtF (100 * share k) 1}%") ++
    [s!"  R² {Deepen.fmtSigned (rSquared ys ps) 4}; predicted / measured: min {sig (quantile ratios 0)}, 10% {sig (quantile ratios 0.1)}, median {sig (quantile ratios 0.5)}, 90% {sig (quantile ratios 0.9)}, max {sig (quantile ratios 1)}"]

/-- The `cell` lines with the columns of the cost (`parseCellCost`) of the samples logs in the
directory `dir`, with a measured time. -/
def readCosts (dir : System.FilePath) : IO (Array CellCost) := do
  let mut out := #[]
  for e in ← dir.readDir do
    unless e.fileName.startsWith "samples-" && e.fileName.endsWith ".log" do continue
    for l in (← IO.FS.readFile e.path).splitOn "\n" do
      if let some c := parseCellCost l then
        if c.ns > 0 then out := out.push c
  return out

/-- `u2-cost-fit`: the fits of the cells of the store under `root` at the depth `R`, or at every
depth for `none`. -/
def costFit (root : System.FilePath) (R : Option Nat) : IO UInt32 := do
  let dir := root / Deepen.storeKey
  unless ← dir.pathExists do
    IO.eprintln s!"omega u2-cost-fit: there is no store at {dir}"
    return 1
  let cs := (← readCosts dir).filter fun c => R.all (c.R == ·)
  if cs.size < termNames.size then
    IO.eprintln s!"omega u2-cost-fit: {cs.size} cells with event counts in {dir}{(R.map (s!" at depth {·}")).getD ""}, too few to fit {termNames.size} terms"
    return 1
  let depths := cs.foldl (fun (m : Std.HashMap Nat Nat) c => m.insert c.R (m.getD c.R 0 + 1)) {}
  IO.println s!"u2-cost-fit: {cs.size} cells with event counts in the samples logs of {dir} (cells at each depth: {Deepen.depthText (depths.toArray.qsort (·.1 < ·.1)).toList 0}), {fmtF ((cs.foldl (fun a (c : CellCost) => a + c.ns) 0).toFloat / 1e9) 1} s measured; fits of ns ≈ Σ w · term with w ≥ 0 (untrusted)"
  let xs := cs.map termsOf
  let ys := cs.map (·.ns.toFloat)
  let m := termNames.size
  let abs := fitNonneg xs ys (ys.map fun _ => 1) m
  let rel := fitNonneg xs ys (ys.map fun y => 1 / (y * y)) m
  for l in fitLines "least squares on the nanoseconds:" xs ys abs do IO.println l
  for l in fitLines "least squares on the relative error:" xs ys rel do IO.println l
  return 0

/-- The commands of this module. -/
def commands : List Command := [
  { names := ["u2-cost-fit"], params := []
    flags := [opt "store" Store.defaultStore .str, opt "R" "none" .str]
    help := "fit the measured nanoseconds of the cells in the samples logs of the store (at depth --R, or at every depth) to their counts of each kind of event, with weights ≥ 0, on the nanoseconds and on the relative error: the weights, R² and the spread of predicted over measured (untrusted)"
    run := fun a => do
      match Deepen.optNat "R" (a.str 1) with
      | .ok R => costFit (a.str 0) R
      | .error e =>
        IO.eprintln s!"omega u2-cost-fit: {e}"
        return exitUsage }]

end Chaitin.U2.CostFit
