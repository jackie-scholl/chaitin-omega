import Chaitin.U2.Deepen

/-!
Tests of the splits of a store (`Chaitin.U2.Deepen`, `Refined`), with the 432 cells of
`u2Partition 1000 32 32 0 32`: the cells refined by splits are the frontier of all the splits, also
when a split is deeper than the partition's depth allows (`frontierDepth`); the cells below a split
sum to its value at the same settings; and on stores in temporary directories, `u2-store-split`
refuses what it cannot split, a split never loosens the bounds, the cells below a split are valued
from the next depth after their split cell's, a process sees the splits that another one writes,
and the seal is `Partition.coverValueAt` of the refined partition at the assignment it writes.
-/

namespace Chaitin.U2.DeepenSplitTests

open Chaitin.U2 Chaitin.U2.Deepen Chaitin.Cli

def at32 : Settings := ⟨32, 32, 32, 1000⟩
def at36 : Settings := ⟨36, 36, 36, 1000⟩
def at40 : Settings := ⟨40, 40, 40, 1000⟩

def P : Partition := u2Partition 1000 32 32 0 Run.autoShare

#guard P.cells.length == 432 && P.Tiles

/-- Whether the cell can be split: its text parses and is not a whole program. -/
def splittable (c : Cell) : Bool :=
  match c.state with
  | some s => s.finish.isNone
  | none => false

/-- The cells of `P` that can be split. -/
def cand : List Cell := P.cells.filter splittable

/-- The refined partition of `P` by the keys `ks`, or `none` if it is refused. -/
def refined (ks : List String) : Option Refined := (Refined.build P ks.toArray).toOption

/-- `a ⊆ b`, as intervals of reals: exactly, at a common exponent. -/
def within (a b : CellVal) : Bool :=
  let E := max a.exp b.exp
  b.loAt E ≤ a.loAt E && a.hiAt E ≤ b.hiAt E

/-- `a` and `b` are the same interval. -/
def same (a b : CellVal) : Bool := within a b && within b a

/-! ### The refined partition -/

-- Without splits it is the store's partition; keys that are no cell's are left out.
#guard match refined [], refined ["zz"] with
  | some r, some r' => r.part.cells == P.cells && r.live == P.cells && r.part.R0 == 32 &&
      r.children.isEmpty && r'.part.cells == P.cells && r'.extra.isEmpty
  | _, _ => false

/-- A deep chain of splits: a cell of `P`, then one of its children, and so on, while a child can
be split, until the path is longer than `P`'s depth lets the frontier split (8 symbols at 32). -/
def chain : List Cell := Id.run do
  let some c := cand.find? fun c => c.path.length ≥ 5 | return []
  let mut out := [c]
  let mut cur := c
  for _ in [0:6] do
    let some r := refined (out.map Cell.key) | return out
    let some d := ((r.children[cur.path]?).getD []).find? splittable | return out
    out := out ++ [d]
    cur := d
  return out

/-- Splits of 30 cells, and the chain. -/
def keys : List String := ((cand.take 30) ++ chain).map Cell.key

#guard chain.length ≥ 4 && chain.any (·.path.length ≥ 8)

-- The refined cells are the frontier of all the splits, in order, at a depth where each split has
-- 4 bits left: at `P`'s own depth the deepest splits would be lost.
#guard match refined keys with
  | some r =>
    let splits := P.splits ++ keys.filterMap (Cell.ofKey? · |>.map (·.path))
    r.part.R0 > 32 && r.part.Tiles && r.part.Covers && r.live == r.part.cells &&
      r.part.cells == frontierCells r.part.R0 splits &&
      (frontierCells 32 splits).length != r.part.cells.length &&
      r.part.cells.length > P.cells.length &&
      -- Every split cell is a node, with the cells and nodes below it, and each cell of the
      -- refined partition below a split has the node above it.
      (cand.take 30 ++ chain).all (r.children.contains ·.path) &&
      r.live.all (fun c => !P.cells.contains c → r.parent.contains c.path)
  | none => false

-- The cells below a split cell, at its settings, sum to a value inside its value: for these cells,
-- strictly inside at 32 and 36, and the same for some at 44. (Not always: a decider can settle the
-- split cell's text while the cells below it, with fewer bits left, stay open.)
#guard match refined ((cand.take 12).map Cell.key) with
  | some r => (cand.take 12).all fun c =>
      let ch := (r.children[c.path]?).getD []
      !ch.isEmpty && [at32, at36, at40, ⟨44, 44, 44, 1000⟩].all fun st =>
        within (CellVal.sum (ch.map (·.val st))) (c.val st)
  | none => false
#guard match refined ((cand.take 12).map Cell.key) with
  | some r => (cand.take 12).any fun c =>
      let ch := (r.children[c.path]?).getD []
      !same (CellVal.sum (ch.map (·.val at32))) (c.val at32) &&
        same (CellVal.sum (ch.map (·.val ⟨44, 44, 44, 1000⟩))) (c.val ⟨44, 44, 44, 1000⟩)
  | none => false

/-! ### Stores -/

def fast : Run.Claims := { pollMs := 10, beatMs := 10, staleMs := 600000 }

def cfg (root : System.FilePath) : Deepen.Config :=
  { root, R0 := 32, to := some 36, threads := 2, batchMs := 5, cl := fast, verbose := false,
    sampleRate := none }

/-- `act` with a new temporary directory, removed afterwards. -/
def withTemp {α : Type} (act : System.FilePath → IO α) : IO α := do
  let d ← IO.FS.createTempDir
  try act d finally IO.FS.removeDirAll d

/-- The message of the error that `act` throws, or `""`. -/
def errorOf {α : Type} (act : IO α) : IO String := do
  match ← act.toBaseIO with
  | .ok _ => return ""
  | .error e => return toString e

/-- Whether `s` contains `t`. -/
def has (s t : String) : Bool := (s.splitOn t).length > 1

/-- Whether the values of the statuses are nested, each inside the one before. -/
def nested (sts : Array Status) : Bool :=
  let vs := sts.toList.filterMap (·.value)
  vs.length == sts.size && (vs.zip vs.tail).all fun (a, b) => within b a

open Lean Elab Command in
run_cmd withTemp fun root => do
  -- A store deepened to 36, and its copy, which is never split.
  let r1 ← deepen (cfg root)
  let some v1 := r1.value | throw (IO.userError "no bounds")
  let (s, _, _, _) ← openExisting root fast
  let v ← View.refresh {} s false
  -- The 8 cells with the largest gaps that can be split.
  let open_ := (P.cells.filter fun c => splittable c && !v.exact c).toArray.qsort
    fun a b => gapOf (v.val a) > gapOf (v.val b)
  let picked := (open_.toList.take 8)
  -- What cannot be split is refused, and then nothing is written.
  let whole := P.cells.find? fun c => match c.state.bind (·.finish) with
    | some (Q, d) => !dataSplits Q d
    | none => false
  let bad := [("zz", "is not a cell's key"), (Cell.key ⟨P.splits[1]!⟩, "is not a live cell"),
    (((whole.map Cell.key).getD "-"), "do not all read past")]
  for (k, why) in bad do
    let e ← errorOf (splitStore root [picked[0]!.key, k] fast)
    unless has e why && has e "nothing was split" do
      throw (IO.userError s!"the split of {k} says {e}, not {why}")
  unless (← s.splitFiles).isEmpty do throw (IO.userError "a refused split wrote a file")
  let d ← splitStore root ((picked.take 4).map Cell.key) fast
  let ref := d.after
  unless d.before.keys.isEmpty && ref.keys.size == 4 && ref.live.length > P.cells.length &&
      (picked.take 4).all (!ref.live.contains ·) do
    throw (IO.userError s!"the split gives {ref.live.length} cells")
  -- A cell split is no longer live, so it is not split again.
  unless has (← errorOf (splitStore root [picked[0]!.key] fast)) "is not a live cell" do
    throw (IO.userError "a split cell was split again")
  -- The bounds stay: the cells below a split have no fact yet, and its facts stay in use.
  let v ← View.refresh {} s false
  unless ref.value v == some v1 do throw (IO.userError "the split changed the bounds")
  -- A fact of a cell below a split is of the store; one of no cell's key is not.
  let kid := (ref.children[picked[0]!.path]?).getD [] |>.head!
  unless has (← errorOf (s.withLog fun l => l.append [factOf ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9]⟩ at32
      (CellVal.trivial) "x"])) "outside the partition" do
    throw (IO.userError "a fact of a key outside the partition was appended")
  -- A process that runs while another one splits: it reads the split when it claims a batch.
  -- Here it deepens to 40, the cells below the splits from 40 on (their split cell is at 36).
  let a ← IO.asTask (deepen { cfg root with to := some 40, batchMs := 1 })
  IO.sleep 20
  let d2 ← splitStore root (((picked.drop 4).take 4).map Cell.key ++
    [(((ref.children[picked[1]!.path]?).getD []).find? splittable |>.map Cell.key).getD kid.key]) fast
  let r2 ← IO.ofExcept (← IO.wait a)
  let some _ := r2.value | throw (IO.userError "no bounds")
  -- And a rerun finishes what the first missed.
  let r3 ← deepen { cfg root with to := some 40 }
  let ref ← refineStore s (← openExisting root fast).2.2.1
  let v ← View.refresh {} s false
  unless r2.start == some v1 && nested r2.statuses && r3.done && ref.keys.size == 9 &&
      ref.live.length == d2.after.live.length &&
      ref.live.all (fun c => v.exact c || ref.depth? v c == some 40) &&
      ref.parent.toList.all (fun (p, _) => (v.depth? ⟨p⟩).all (· == 40)) do
    throw (IO.userError s!"the run with splits gives {repr r2.start} and {ref.live.length} cells")
  -- The bounds are inside those before the splits, and a store with the same facts and no splits,
  -- deepened to 40, ends at bounds near them. (Not always inside them: a decider can settle the text
  -- of a cell split before it had a fact, while the cells below it, with fewer bits left, stay open.)
  let unsplit ← withTemp fun root' => do
    discard <| deepen { cfg root' with to := some 40 }
    let (s', _, P', _) ← openExisting root' fast
    return (← refineStore s' P').value (← View.refresh {} s' false)
  let some u := unsplit | throw (IO.userError "no bounds without splits")
  let some w := ref.value v | throw (IO.userError "no bounds with splits")
  let some pw := precisionOf w | throw (IO.userError "the bounds meet")
  let some pu := precisionOf u | throw (IO.userError "the bounds meet")
  unless within w v1 && r3.value == some w && (pw - pu).abs < 1 do
    throw (IO.userError s!"the bounds with splits {repr w} are not near {repr u}")
  -- The seal: each live cell at its deepest fact's settings, or its split cell's, which is
  -- `Partition.coverValueAt` of the refined partition at the assignment it writes; the store's
  -- bounds are inside.
  let sd ← sealStore root 2 false fast
  let body ← match Run.parseKeyed (assignmentKey s.part.id) (← IO.FS.readFile sd.file) with
    | .ok b => pure b
    | _ => throw (IO.userError "the assignment does not read back")
  let some (dflt, m) := parseAssignment body | throw (IO.userError "the assignment does not parse")
  let A := assignmentOf m dflt
  unless parseAssignmentSplits body == some ref.extra && sd.part.cells == ref.part.cells &&
      sd.part.splits == P.splits ++ ref.extra && sd.part.R0 == ref.part.R0 &&
      sd.value == sd.part.coverValueAt A && sd.stored == some w &&
      sd.partition.startsWith s!"⟨{ref.part.R0}, S, C⟩" && sd.value.all (within w ·) &&
      ref.live.all (fun c => A c == (((ref.deepest? v c).map settingsOf).getD at32)) do
    throw (IO.userError s!"the seal gives {repr sd.value}, the store {repr w}")

/-! ### The command -/

def cmd (name : String) : Command :=
  (Deepen.commands.find? (·.names.contains name)).getD
    { names := [], params := [], help := "", run := fun _ => pure 1 }

#guard ((parseArgs (cmd "u2-store-split") ["0a1,0a2"]).toOption.map (·.vals.toList)) ==
  some ["0a1,0a2", ".lake/omega-store"]
#guard ((parseArgs (cmd "u2-store-split") []).toOption.map (·.vals.toList)).isNone

end Chaitin.U2.DeepenSplitTests
