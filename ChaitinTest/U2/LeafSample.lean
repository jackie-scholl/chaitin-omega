import Chaitin.U2.Deepen

/-!
# Tests of the leaf samples of `u2-deepen`

On the 432 cells of `u2Partition 1000 32 32 0 32` at depths 32 to 40: the walk that samples gives
`Cell.val` (proved, `sampleCell_fst`, and checked); with the keep factor `M / 2^K = 1`, every leaf
with a positive width is kept and their widths sum to `hi − lo` of the cell's value; the draws are
uniform below `2^k`, the samples are the same on a rerun and differ with the seed, and the
Horvitz–Thompson estimate `Σ width / p` lands near the gap; the widths of the open text leaves and
of the others, over all leaves, sum to `hi − lo` whatever the keep factor. `keepOf` aims at the
rate: with the cell's true gap, the expected number of kept leaves is the rate times the estimated
seconds, less where a leaf is wide enough to be kept for sure. A run of `u2-deepen` writes a `cell`
line per cell computed to its samples log, and none with `--sample-rate none`.
-/

namespace Chaitin.U2.LeafSampleTests

open Chaitin.U2 Chaitin.U2.Deepen Chaitin.U2.LeafSample

def P : Partition := u2Partition 1000 32 32 0 Run.autoShare

def at32 : Settings := ⟨32, 32, 0, 1000⟩
def at36 : Settings := ⟨36, 36, 0, 1000⟩
def at40 : Settings := ⟨40, 40, 0, 1000⟩

example (tag : String) (keep : Job → Nat × Nat) (c : Cell) (st : Settings) :
    (sampleCell tag keep c st).1 = c.val st :=
  sampleCell_fst tag keep c st

example (r : Option Rate) (e : Float) (g : Option Float) (c : Cell) (st : Settings) :
    (cellWork r e g c st).1 = c.val st :=
  cellWork_fst r e g c st

/-- The keep factor `M / 2^K = 1`, which keeps every leaf, and `2^{-6}`. -/
def keepAll (_ : Job) : Nat × Nat := (1, 0)
def keep6 (_ : Job) : Nat × Nat := (1, 6)

/-- The keep factor of the default rate for a second's walk and no gap known. -/
def keepDflt : Job → Nat × Nat := keepOf defaultSampleRate 1e9 none

/- The rates read as decimals and print back. -/
#guard Rate.parse? "0.25" == some ⟨25, 2⟩ && Rate.parse? "3" == some ⟨3, 0⟩ &&
  Rate.parse? "0.05" == some ⟨5, 2⟩ && Rate.parse? "12.50" == some ⟨1250, 2⟩
#guard ["1.", ".5", "a", "1.2.3", "", "-1"].all (Rate.parse? · |>.isNone)
#guard ["0.25", "3", "0.05", "12.50", "0", defaultSampleRate.text].all fun t =>
  (Rate.parse? t).map Rate.text == some t

/- The dyadic of a real: `(1, 0)` from 1 up, `(0, 0)` for 0, else within `2^{-31}` of it. -/
#guard dyadicOf 2 == (1, 0) && dyadicOf 1 == (1, 0) && dyadicOf 0 == (0, 0) &&
  dyadicOf (0 / 0) == (0, 0) && dyadicOf 0.25 == (2 ^ 32, 34)
#guard [0.3, 1e-5, 1e-30, 1e-300, 0.999].all fun x =>
  let (M, K) := dyadicOf x
  (Float.scaleB M.toFloat (-(K : Int)) / x - 1).abs < Float.exp2 (-31)

/- The value of the walk that samples is `Cell.val`, on every cell at 32 and 40. -/
#guard P.cells.all fun c => (sampleCell "t" keepDflt c at32).1 == c.val at32
#guard P.cells.all fun c => (sampleCell "t" keepDflt c at40).1 == c.val at40

/- With `M / 2^K = 1`, every leaf with a positive width is kept, so the kept widths sum to
`hi − lo` of the value, and the kept leaves are all of them. -/
#guard [at32, at36, at40].all fun st => P.cells.all fun c =>
  match sampleCell "t" keepAll c st with
  | (v, some x) =>
    x.M == 1 && x.K == 0 && x.recs.size == x.leaves && x.keptWidth == x.width &&
      x.width == v.hi - v.lo && x.exp == v.exp
  | (_, none) => false

/- The widths of a cell's open text leaves and of its other leaves, kept or not, sum to `hi − lo`
of its value whatever the keep factor, since they count every leaf; some cells have both kinds.
The `cell` line gives them back (`parseCellLine`), and a `leaf` line or a `cell` line without them
gives none. -/
#guard [keepAll, keep6, keepDflt, fun _ => (0, 0)].all fun k => [at32, at40].all fun st =>
  P.cells.all fun c =>
    match sampleCell "t" k c st with
    | (v, some x) => x.textWidth + x.restWidth == v.hi - v.lo && x.width == v.hi - v.lo
    | (_, none) => false
#guard P.cells.any fun c => match (sampleCell "t" keepDflt c at40).2 with
  | some x => x.textWidth > 0 && x.restWidth > 0
  | none => false
#guard P.cells.all fun c => match (sampleCell "t" keep6 c at40).2 with
  | some x =>
    let ls := x.lines "c"
    parseCellLine ls[0]! == some (c.key, at40, x.textWidth, x.restWidth) &&
      (ls.toList.drop 1).all (parseCellLine · |>.isNone)
  | none => false
#guard (parseCellLine "cell\t12\t40\t40\t0\t1000\tc\t32\t66\t6\t3\t9\t1\t5").isNone

/-- The samples of the cells at 40 with `M / 2^K = 2^{-6}`: a leaf of width `w < 64` is kept with
the probability `w / 64`. -/
def s6 : List CellSample := P.cells.filterMap fun c => (sampleCell "t" keep6 c at40).2

/- Some leaves are kept and some not; a rerun keeps the same ones, and another seed others. -/
#guard s6.all fun x => x.M == 1 && x.K == 6
#guard
  let kept := s6.foldl (· + ·.recs.size) 0
  let all := s6.foldl (· + ·.leaves) 0
  0 < kept && kept < all
#guard s6.map (·.lines "c") == (P.cells.filterMap fun c => (sampleCell "t" keep6 c at40).2).map (·.lines "c")
#guard s6.map (·.recs.size) != (P.cells.filterMap fun c => (sampleCell "t" keep6 c ⟨40, 40, 0, 999⟩).2).map (·.recs.size)
#guard s6.map (·.recs.size) != (P.cells.filterMap fun c => (sampleCell "u" keep6 c at40).2).map (·.recs.size)

/- The Horvitz–Thompson estimate of the gap, `Σ w / min(1, w · M / 2^K)` over the kept leaves, is
within 10% of the widths' sum. -/
#guard
  let est := s6.foldl (fun (a : Float) (x : CellSample) => x.recs.foldl (fun (a : Float) r =>
    a + if r.width * x.M ≥ 2 ^ x.K then r.width.toFloat else (2 ^ x.K : Nat).toFloat / x.M.toFloat) a) 0
  let w := (s6.foldl (fun a (x : CellSample) => a + x.width) 0).toFloat
  (est - w).abs < 0.1 * w

/-- The expected number of kept leaves `Σ min(1, w · M / 2^K)` of each cell at 40 with a gap, for
`keepOf r` with a walk of 1 s and the cell's true gap, and whether no leaf is kept for sure. -/
def expected (r : Rate) : List (Float × Bool) :=
  P.cells.filterMap fun c => do
    let j ← c.job at40
    let v := c.val at40
    guard (v.lo < v.hi)
    let (M, K) := keepOf r 1e9 (some (gapOf v)) j
    let (_, some x) := sampleCell "t" keepAll c at40 | none
    let ws := x.recs.map (·.width)
    let e := ws.foldl (fun (a : Float) w =>
      a + if w * M ≥ 2 ^ K then 1 else Float.scaleB (w * M).toFloat (-(K : Int))) 0
    return (e, ws.all (· * M < 2 ^ K))

/- At 0.5 leaves per CPU-second no leaf is kept for sure, and the expected number is 0.5 in every
cell; at 10, it is at most 10, and less where a leaf holds more than a tenth of the gap. -/
#guard (expected ⟨5, 1⟩).length > 100 &&
  (expected ⟨5, 1⟩).all fun (e, sure) => sure && (e - 0.5).abs < 1e-6
#guard (expected ⟨10, 0⟩).all (·.1 ≤ 10 + 1e-6) && (expected ⟨10, 0⟩).any (·.1 < 9)

/- A draw below `2^k` is below `2^k`, and the draws of a generator are spread out: of 4096 draws
below 16, each value comes 256 times up to 25%. -/
#guard [1, 3, 30, 63, 64, 65, 100, 200].all fun k =>
  (List.range 50).all fun i => (drawBits k (mix i.toUInt64)).1 < 2 ^ k
#guard
  let ds := (List.range 4096).foldl (fun (s, l) _ => let (v, s) := drawBits 4 s; (s, v :: l))
    ((7 : UInt64), [])
  (List.range 16).all fun v => let n := ds.2.count v; 192 ≤ n && n ≤ 320

/- A `cell` line gives back its key, depth and nanoseconds; another line, or one that measured
nothing, gives none. -/
#guard
  let x : CellSample :=
    { cell := ⟨[1, 2]⟩, st := ⟨36, 36, 0, 1000⟩, exp := 36, M := 1, K := 0, leaves := 0,
      width := 0, textWidth := 0, restWidth := 0, recs := #[] }
  parseCellNs ((x.lines "c" 5 77)[0]!) == some ("12", 36, 77) &&
    (parseCellNs ((x.lines "c" 5 0)[0]!)).isNone && (parseCellNs "leaf\t12\t36").isNone

/- The counts of the walk's events: the text nodes and open text leaves are the tally's text nodes,
the data nodes its data nodes, the halts its halting leaves when they are all one each, and the
buckets of the children (and of the cell's own text) add up to the totals. -/
#guard P.cells.all fun c => match c.job at32, (sampleCell "t" keepDflt c at32).2 with
  | some j, some x =>
    let t := at32.jobVal j
    let n := totalsOf x.counts
    x.counts.size == nKinds * nBuckets && n[0]! + n[1]! == t.tnodes && n[4]! == t.dnodes &&
      n == (List.range nKinds).toArray.map (fun k =>
        (List.range nBuckets).foldl (fun a b => a + x.counts[countIdx b k]!) 0)
  | _, _ => false
/- The bucket `16`, the cell's own text, has one event (its expanded node, or the event of a cell
whose job is a leaf) but in a cell whose text is a whole program; some cells have events in several
children. -/
#guard P.cells.all fun c => match (sampleCell "t" keepDflt c at32).2, c.state with
  | some x, some s =>
    s.finish.isSome || (List.range nKinds).foldl (fun a k => a + x.counts[countIdx 16 k]!) 0 == 1
  | _, _ => false
#guard P.cells.any fun c => match (sampleCell "t" keepDflt c at32).2 with
  | some x => ((List.range 16).filter fun b =>
      (List.range nKinds).any fun k => x.counts[countIdx b k]! > 0).length ≥ 2
  | none => false
/- The counts of a child of an expanded cell are those of the child valued as a cell of its own:
the counts split the walk among the children exactly. -/
#guard P.cells.all fun c => match (sampleCell "t" keepDflt c at36).2 with
  | some x =>
    x.counts[countIdx 16 0]! != 1 || (List.range 16).all fun b =>
      let ys := match (sampleCell "t" keepDflt ⟨c.path ++ [b]⟩ at36).2 with
        | some y => totalsOf y.counts
        | none => Array.replicate nKinds 0
      (List.range nKinds).all fun k => x.counts[countIdx b k]! == ys[k]!
  | none => false
#guard P.cells.any fun c => match (sampleCell "t" keepDflt c at36).2 with
  | some x => x.counts[countIdx 16 0]! == 1
  | none => false
#guard bucketOf 2 [7, 3, 1] == 7 && bucketOf 1 [7, 3, 1] == 3 && bucketOf 3 [7, 3, 1] == 16 &&
  bucketOf 0 [] == 16

/-- The cost that the `cell` line of the test below gives back. -/
def cost12 : CellCost :=
  { key := "12", R := 36, est := 5, ns := 77, worker := 3, start := 1234,
    totals := #[3, 5, 0, 0, 0, 0, 0, 0, 4],
    children := [(3, #[2, 5, 0, 0, 0, 0, 0, 0, 0]), (10, #[0, 0, 0, 0, 0, 0, 0, 0, 4]),
      (16, #[1, 0, 0, 0, 0, 0, 0, 0, 0])] }

/- A `cell` line gives back the walk's cost: the worker, the start, the totals and the children,
and the readers of the older columns read it as before. A line of the columns before the cost
gives no cost, but its time and widths. -/
#guard
  let cs := ((Array.replicate (nKinds * nBuckets) 0).set! (countIdx 3 0) 2 |>.set! (countIdx 3 1) 5
    |>.set! (countIdx 16 0) 1 |>.set! (countIdx 10 8) 4)
  let x : CellSample :=
    { cell := ⟨[1, 2]⟩, st := ⟨36, 36, 0, 1000⟩, exp := 36, M := 1, K := 0, leaves := 0,
      width := 0, textWidth := 3, restWidth := 4, recs := #[], counts := cs }
  let l := (x.lines "c" 5 77 3 1234)[0]!
  let old := "\t".intercalate ((l.splitOn "\t").take 18)
  parseCellCost l == some cost12 &&
    parseCellNs l == some ("12", 36, 77) && parseCellLine l == some ("12", ⟨36, 36, 0, 1000⟩, 3, 4) &&
    (parseCellCost old).isNone && parseCellNs old == some ("12", 36, 77) &&
    parseCellLine old == some ("12", ⟨36, 36, 0, 1000⟩, 3, 4) &&
    childrenText cs == "3:2,5,0,0,0,0,0,0,0;a:0,0,0,0,0,0,0,0,4;.:1,0,0,0,0,0,0,0,0"
/- A sample with no counts (one made without the observer) writes zeros and no children. -/
#guard
  let x : CellSample :=
    { cell := ⟨[]⟩, st := ⟨36, 36, 0, 1000⟩, exp := 36, M := 1, K := 0, leaves := 0,
      width := 0, textWidth := 0, restWidth := 0, recs := #[] }
  (parseCellCost ((x.lines "c")[0]!)).map (fun c => (c.key, c.totals, c.children)) ==
    some ("-", Array.replicate nKinds 0, [])
#guard ["", "x:1", "3:1,2", "g:1,1,1,1,1,1,1,1,1", "33:1,1,1,1,1,1,1,1,1", "3:1,1,1,1,1,1,1,1,1;"].all
  (parseChildren · |>.isNone)
#guard parseChildren "-" == some [] && parseChildren ".:0,0,0,0,0,0,0,0,1" == some [(16, #[0, 0, 0, 0, 0, 0, 0, 0, 1])]
/- A `start` line gives back its fields; no other line is one. -/
#guard parseStartLine (startLine "c0d" 64 7 123456 750000000) == some ("c0d", 64, 7, 123456, 750000000) &&
  (parseStartLine "start\tc0d\t64\t7\t1").isNone && (parseStartLine "cell\tc0d\t64\t7\t1\t2").isNone &&
  (parseCellCost (startLine "c0d" 64 7 1 2)).isNone && (parseCellNs (startLine "c0d" 64 7 1 2)).isNone

/- The samples log is beside the facts log. -/
#guard samplesPath ("d" / "facts-h-1-2.log") == "d" / "samples-h-1-2.log"

/-- `act` with a new temporary directory, removed afterwards. -/
def withTemp {α : Type} (act : System.FilePath → IO α) : IO α := do
  let d ← IO.FS.createTempDir
  try act d finally IO.FS.removeDirAll d

def fast : Run.Claims := { pollMs := 10, beatMs := 10, staleMs := 600000 }

def cfg (root : System.FilePath) : Deepen.Config :=
  { root, R0 := 32, to := some 40, threads := 2, batchMs := 5, cl := fast, verbose := false,
    sampleRate := some ⟨1000, 0⟩ }

/- A run writes a `cell` line per cell computed and a `leaf` line per leaf sampled, each with the
columns of its header; with no sample rate, no samples log. -/
open Lean Elab Command in
run_cmd do
  withTemp fun root => do
    let r ← deepen (cfg root)
    let some p := r.samplesFile | throw (IO.userError "no samples log")
    let ls := ((← IO.FS.readFile p).splitOn "\n").filter (· != "")
    let cells := ls.filter (·.startsWith "cell\t")
    let leaves := ls.filter (·.startsWith "leaf\t")
    let starts := ls.filter (·.startsWith "start\t")
    let cols (h : String) := ((ls.find? (·.startsWith s!"# {h}\t")).getD "").splitOn "\t" |>.length
    unless cells.length == r.computed && leaves.length == r.sampled && r.sampled > 0 &&
        cells.all (fun l => (l.splitOn "\t").length == cols "cell") &&
        leaves.all (fun l => (l.splitOn "\t").length == cols "leaf") &&
        starts.all (fun l => (l.splitOn "\t").length == cols "start") &&
        ls.length == 1 + headerLines.length + starts.length + cells.length + leaves.length do
      throw (IO.userError s!"the samples log has {cells.length} cells and {leaves.length} leaves")
    -- Each cell valued has a `start` line before its `cell` line, with the same worker (one of
    -- the 2) and start, and the counts of its walk.
    let costs := cells.filterMap parseCellCost
    let firstStart := ls.zipIdx.foldl (fun (m : Std.HashMap (String × Nat) (Nat × Nat × Nat)) (l, i) =>
      match parseStartLine l with
      | some (k, R, w, t, _) => if m.contains (k, R) then m else m.insert (k, R) (w, t, i)
      | none => m) {}
    let cellAt := ls.zipIdx.filterMap fun (l, i) => (parseCellCost l).map (·, i)
    unless costs.length == cells.length && starts.length == cells.length &&
        cellAt.all (fun (c, i) => c.worker < 2 && c.totals.size == nKinds &&
          c.totals.foldl (· + ·) 0 > 0 &&
          (firstStart[(c.key, c.R)]?).any fun (w, t, j) => w == c.worker && t == c.start && j < i) &&
        (costs.map (·.worker)).any (· == 1) do
      throw (IO.userError s!"the start lines and the cost columns of the samples log do not match")
    -- `Sched.readSamples` gives each cell measured its deepest depth and that walk's nanoseconds,
    -- and its deepest cost columns.
    let sm ← Sched.readSamples (p.parent.getD ".")
    let ts : Std.HashMap String (Nat × Nat) := sm.timings.fold (fun m k t => m.insert k t.back!) {}
    unless sm.costs.size == costs.length && sm.deepest.size == ts.size &&
        sm.deepest.toList.all (fun (k, c) => ts[k]?.map (·.1) == some c.R) do
      throw (IO.userError s!"readSamples gives {sm.costs.size} costs, the log {costs.length}")
    let deepest := cells.foldl (fun (m : Std.HashMap String (Nat × Nat)) l =>
      match parseCellNs l with
      | some (k, R, ns) => if (m[k]?).all (·.1 ≤ R) then m.insert k (R, ns) else m
      | none => m) {}
    unless ts.size == deepest.size && ts.size > 400 &&
        deepest.toList.all (fun (k, v) => ts[k]? == some v) &&
        ts.toList.any (·.2.1 == 40) do
      throw (IO.userError s!"readSamples gives {ts.size} cells, the log {deepest.size}")
  withTemp fun root => do
    let r ← deepen { cfg root with to := some 32, sampleRate := none }
    let (s, _, _) ← openExisting root fast
    let fs ← s.dir.readDir
    unless r.samplesFile.isNone && r.computed == 432 &&
        !fs.any (·.fileName.startsWith "samples-") do
      throw (IO.userError "a samples log without a sample rate")

end Chaitin.U2.LeafSampleTests
