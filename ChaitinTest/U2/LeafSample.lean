import Chaitin.U2.Deepen

/-!
# Tests of the leaf samples of `u2-deepen`

On the 432 cells of `u2Partition 1000 32 32 0 32` at depths 32 to 40: the walk that samples gives
`Cell.val` (proved, `sampleCell_fst`, and checked); with a mass so large that `K < 0`, every leaf
with a positive width is kept and their widths sum to `hi − lo` of the cell's value; the draws are
uniform below `2^k`, the samples are the same on a rerun and differ with the seed, and the
Horvitz–Thompson estimate `Σ width / p` lands near the gap; the widths of the open text leaves and
of the others, over all leaves, sum to `hi − lo` whatever `B`. A run of `u2-deepen` writes a `cell`
line per cell computed to its samples log, and none with `--sample-mass none`.
-/

namespace Chaitin.U2.LeafSampleTests

open Chaitin.U2 Chaitin.U2.Deepen Chaitin.U2.LeafSample

def P : Partition := u2Partition 1000 32 32 0 Run.autoShare

def at32 : Settings := ⟨32, 32, 0, 1000⟩
def at36 : Settings := ⟨36, 36, 0, 1000⟩
def at40 : Settings := ⟨40, 40, 0, 1000⟩

example (B : Nat) (c : Cell) (st : Settings) : (sampleCell B c st).1 = c.val st :=
  sampleCell_fst B c st

example (B : Option Nat) (c : Cell) (st : Settings) : (cellWork B c st).1 = c.val st :=
  cellWork_fst B c st

#guard potD == 2 ^ potD.log2

/- The value of the walk that samples is `Cell.val`, on every cell at 32 and 40. -/
#guard P.cells.all fun c => (sampleCell 70 c at32).1 == c.val at32
#guard P.cells.all fun c => (sampleCell 70 c at40).1 == c.val at40

/- With `B = 1000`, `K < 0`: every leaf with a positive width is kept, so the kept widths sum to
`hi − lo` of the value, and the kept leaves are all of them. -/
#guard [at32, at36, at40].all fun st => P.cells.all fun c =>
  match sampleCell 1000 c st with
  | (v, some x) =>
    x.K < 0 && x.recs.size == x.leaves && x.keptWidth == x.width && x.width == v.hi - v.lo &&
      x.exp == v.exp
  | (_, none) => false

/- The widths of a cell's open text leaves and of its other leaves, kept or not, sum to `hi − lo`
of its value whatever `B`, since they count every leaf; some cells have both kinds. The `cell` line
gives them back (`parseCellLine`), and a `leaf` line or a `cell` line without them gives none. -/
#guard [0, 40, 66, 70, 1000].all fun B => [at32, at40].all fun st => P.cells.all fun c =>
  match sampleCell B c st with
  | (v, some x) => x.textWidth + x.restWidth == v.hi - v.lo && x.width == v.hi - v.lo
  | (_, none) => false
#guard P.cells.any fun c => match (sampleCell 70 c at40).2 with
  | some x => x.textWidth > 0 && x.restWidth > 0
  | none => false
#guard P.cells.all fun c => match (sampleCell 66 c at40).2 with
  | some x =>
    let ls := x.lines "c"
    parseCellLine ls[0]! == some (c.key, at40, x.textWidth, x.restWidth) &&
      (ls.toList.drop 1).all (parseCellLine · |>.isNone)
  | none => false
#guard (parseCellLine "cell\t12\t40\t40\t0\t1000\tc\t32\t66\t6\t3\t9\t1\t5").isNone

/-- The samples of the cells at 40 with `B = 66`, so `K = 6`: a leaf of width `w < 64` is kept with
the probability `w / 64`. -/
def s66 : List CellSample := P.cells.filterMap fun c => (sampleCell 66 c at40).2

/- Some leaves are kept and some not; a rerun keeps the same ones, and another seed others. -/
#guard s66.all (·.K == 6)
#guard
  let kept := s66.foldl (· + ·.recs.size) 0
  let all := s66.foldl (· + ·.leaves) 0
  0 < kept && kept < all
#guard s66.map (·.lines "c") == (P.cells.filterMap fun c => (sampleCell 66 c at40).2).map (·.lines "c")
#guard s66.map (·.recs.size) != (P.cells.filterMap fun c => (sampleCell 66 c ⟨40, 40, 0, 999⟩).2).map (·.recs.size)

/- The Horvitz–Thompson estimate of the gap, `Σ w / min(1, w / 2^K)` over the kept leaves, is
within 10% of the widths' sum. -/
#guard
  let est := s66.foldl (fun (a : Float) (x : CellSample) => x.recs.foldl (fun (a : Float) r =>
    a + if r.width ≥ 2 ^ x.K.toNat then r.width.toFloat else (2 ^ x.K.toNat : Nat).toFloat) a) 0
  let w := (s66.foldl (fun a (x : CellSample) => a + x.width) 0).toFloat
  (est - w).abs < 0.1 * w

/- A draw below `2^k` is below `2^k`, and the draws of a generator are spread out: of 4096 draws
below 16, each value comes 256 times up to 25%. -/
#guard [1, 3, 30, 63, 64, 65, 100, 200].all fun k =>
  (List.range 50).all fun i => (drawBits k (mix i.toUInt64)).1 < 2 ^ k
#guard
  let ds := (List.range 4096).foldl (fun (s, l) _ => let (v, s) := drawBits 4 s; (s, v :: l))
    ((7 : UInt64), [])
  (List.range 16).all fun v => let n := ds.2.count v; 192 ≤ n && n ≤ 320

/- The samples log is beside the facts log. -/
#guard samplesPath ("d" / "facts-h-1-2.log") == "d" / "samples-h-1-2.log"

/-- `act` with a new temporary directory, removed afterwards. -/
def withTemp {α : Type} (act : System.FilePath → IO α) : IO α := do
  let d ← IO.FS.createTempDir
  try act d finally IO.FS.removeDirAll d

def fast : Run.Claims := { pollMs := 10, beatMs := 10, staleMs := 600000 }

def cfg (root : System.FilePath) : Deepen.Config :=
  { root, R0 := 32, to := some 40, threads := 2, batchMs := 5, cl := fast, verbose := false }

/- A run writes a `cell` line per cell computed and a `leaf` line per leaf sampled, each with the
columns of its header; with no sample mass, no samples log. -/
open Lean Elab Command in
run_cmd do
  withTemp fun root => do
    let r ← deepen (cfg root)
    let some p := r.samplesFile | throw (IO.userError "no samples log")
    let ls := ((← IO.FS.readFile p).splitOn "\n").filter (· != "")
    let cells := ls.filter (·.startsWith "cell\t")
    let leaves := ls.filter (·.startsWith "leaf\t")
    let cols (h : String) := ((ls.find? (·.startsWith s!"# {h}\t")).getD "").splitOn "\t" |>.length
    unless cells.length == r.computed && leaves.length == r.sampled && r.sampled > 0 &&
        cells.all (fun l => (l.splitOn "\t").length == cols "cell") &&
        leaves.all (fun l => (l.splitOn "\t").length == cols "leaf") &&
        ls.length == 4 + cells.length + leaves.length do
      throw (IO.userError s!"the samples log has {cells.length} cells and {leaves.length} leaves")
  withTemp fun root => do
    let r ← deepen { cfg root with to := some 32, sampleMass := none }
    let (s, _, _) ← openExisting root fast
    let fs ← s.dir.readDir
    unless r.samplesFile.isNone && r.computed == 432 &&
        !fs.any (·.fileName.startsWith "samples-") do
      throw (IO.userError "a samples log without a sample mass")

end Chaitin.U2.LeafSampleTests
