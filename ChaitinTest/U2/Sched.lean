import Chaitin.U2.Deepen

/-!
Tests of the scheduler of `u2-deepen` (`Chaitin.U2.Sched`, `Chaitin.U2.Deepen`): the plan of splits
on fixed predictions and shares, the shares of a cell's time by the counts of its walk per child,
the rule that decides a split, the cells below a split cell as `Refined.build` makes them (past a
finished program too, by its data), a
prediction through the lineage of a split cell, and, on stores in temporary directories with the 432
cells of `u2Partition 1000 32 32 0 32`, a run with a unit budget so small that it splits: the
frontier grows, the bounds tighten after every batch and end near those of a run without splits,
every live cell reaches the last depth, and the seal holds the store's bounds.
-/

namespace Chaitin.U2.SchedTests

open Chaitin.U2 Chaitin.U2.Deepen Chaitin.U2.Sched Chaitin.U2.LeafSample

/-! ### The plan -/

/-- Three children for a path shorter than 3 symbols, none below. -/
def kids3 (c : Cell) : List Cell :=
  if c.path.length < 3 then (List.range 3).map fun d => ⟨c.path ++ [d]⟩ else []

/-- The same share for each child. -/
def even (_ : Cell) (ks : List Cell) : List Float := ks.map fun _ => 1 / ks.length.toFloat

/-- The keys of a plan's splits and its units. -/
def keysOf (p : List Cell × List (Cell × Float)) : List String × List String :=
  (p.1.map Cell.key, p.2.map (·.1.key))

-- Under the budget: no split; over it: split, each child over it split again, two levels at most.
#guard keysOf (planSplits 10 kids3 even 2 ⟨[1]⟩ 9) == ([], ["1"])
#guard keysOf (planSplits 10 kids3 even 2 ⟨[1]⟩ 20) == (["1"], ["10", "11", "12"])
#guard keysOf (planSplits 10 kids3 even 2 ⟨[1]⟩ 100) ==
  (["1", "10", "11", "12"], ["100", "101", "102", "110", "111", "112", "120", "121", "122"])
#guard (planSplits 10 kids3 even 2 ⟨[1]⟩ 100).2.all fun (_, e) => (e - 100 / 9).abs < 1e-9
-- No level left, or no children: no split.
#guard keysOf (planSplits 10 kids3 even 0 ⟨[1]⟩ 100) == ([], ["1"])
#guard keysOf (planSplits 10 kids3 even 2 ⟨[1, 2, 3]⟩ 100) == ([], ["123"])
-- Forced (a unit that overran): split once, its children under the budget left.
#guard keysOf (planSplits 10 kids3 even 2 ⟨[1]⟩ 9 true) == (["1"], ["10", "11", "12"])
-- The shares go down the plan: a child with no share is not split.
#guard keysOf (planSplits 10 kids3 (fun _ ks => ks.map fun k => if k.path.getLast? == some 0 then 1 else 0)
    2 ⟨[1]⟩ 100) == (["1", "10"], ["100", "101", "102", "11", "12"])

/-! ### Shares -/

/-- A walk's counts: child `0` with one event of the first kind, child `3` with three of it and one
of the second, the cell's own text with many. -/
def cost : CellCost :=
  { key := "1", R := 60, est := 0, ns := 9, worker := 0, start := 0,
    totals := #[104, 1, 0, 0, 0, 0, 0, 0, 0],
    children := [(0, #[1, 0, 0, 0, 0, 0, 0, 0, 0]), (3, #[3, 1, 0, 0, 0, 0, 0, 0, 0]),
      (16, #[100, 0, 0, 0, 0, 0, 0, 0, 0])] }

def ones : Array Float := Array.replicate nKinds 1

#guard childShares ones cost [0, 3, 5] == some [0.2, 0.8, 0]
#guard childShares (#[1, 0] ++ Array.replicate 7 0) cost [0, 3] == some [0.25, 0.75]
#guard childShares ones cost [5, 6] == none
#guard sharesOf (some ones) (Std.HashMap.ofList [("1", cost)]) ⟨[1]⟩ [⟨[1, 0]⟩, ⟨[1, 3]⟩] == [0.2, 0.8]
-- No weights, no counts of the cell or none for its children: the same share for each.
#guard sharesOf none (Std.HashMap.ofList [("1", cost)]) ⟨[1]⟩ [⟨[1, 0]⟩, ⟨[1, 3]⟩] == [0.5, 0.5]
#guard sharesOf (some ones) {} ⟨[1]⟩ [⟨[1, 0]⟩, ⟨[1, 3]⟩, ⟨[1, 4]⟩, ⟨[1, 5]⟩] == [0.25, 0.25, 0.25, 0.25]
#guard sharesOf (some ones) (Std.HashMap.ofList [("1", cost)]) ⟨[1]⟩ [⟨[1, 7]⟩, ⟨[1, 8]⟩] == [0.5, 0.5]
-- Too few measured lines to fit the weights.
#guard shareWeights #[cost] == none

-- The deepest cost columns of each cell, and every line's.
#guard
  let m := (({} : Samples).addCost cost).addCost { cost with R := 64, ns := 7 } |>.addCost { cost with R := 56 }
  m.costs.size == 3 && (m.deepest["1"]?).map (·.R) == some 64

/-! ### The rule -/

-- Over the budget and few levels below a measured cell; or measured itself over 3 budgets.
#guard overBudget 10 11 0 #[] && overBudget 10 11 1 #[] && !overBudget 10 11 2 #[]
#guard !overBudget 10 9 0 #[(60, 29)] && overBudget 10 9 0 #[(56, 1), (60, 31)]
#guard !overBudget 10 9 1 #[(60, 31)]

/-! ### The cells below a split cell -/

def P : Partition := u2Partition 1000 32 32 0 Run.autoShare

/-- The program and data of a cell past a finished program. -/
def finished (c : Cell) : Option (Program × List Bool) := c.state.bind (·.finish)

/-- A cell of `P` with open text that can be split at 40. -/
def c0 : Cell := (P.cells.find? fun c => (finished c).isNone && !(splitKids 40 c).isEmpty).getD ⟨[]⟩

/-- A cell of `P` at a finished program whose data can be split at 40 (`dataSplits`). -/
def c1 : Cell := (P.cells.find? fun c => (finished c).isSome && !(splitKids 40 c).isEmpty).getD ⟨[]⟩

#guard !(splitKids 40 c0).isEmpty
#guard match Refined.build P #[c0.key] with
  | .ok r => r.children[c0.path]? == some (splitKids 40 c0) &&
      splitKids (4 * c0.path.length + 7) c0 == []
  | .error _ => false

-- A finished program's cell splits into its 16 data extensions, as `Refined.build` makes them, and
-- so does a data child in turn; one whose data `dataSplits` refuses has none. A split given twice
-- is kept once.
#guard (finished c1).isSome && (splitKids 40 c1).map (·.path) == (List.range 16).map (c1.path ++ [·])
#guard match Refined.build P #[c1.key] with
  | .ok r => r.children[c1.path]? == some (splitKids 40 c1)
  | .error _ => false
#guard match splitKids 40 c1 with
  | k :: _ => match Refined.build P #[c1.key, k.key, c1.key] with
    | .ok r => r.extra == [c1.path, k.path] && r.children[k.path]? == some (splitKids 40 k) &&
        (splitKids 40 k).length == 16
    | .error _ => false
  | [] => false
#guard P.cells.any fun c => match finished c with
  | some (Q, d) => !dataSplits Q d && splitKids 40 c == []
  | none => false

-- A child's prediction: its share of its split cell's time, grown by 4 per 4 bits, one level below.
#guard match Refined.build P #[c0.key] with
  | .ok r =>
    let ks := splitKids 40 c0
    let sm : Samples := { timings := ({} : Timings).add c0.key 32 1000 }
    ks.all fun k => match predictNs r sm none 4 k 36 with
      | some (e, lvl) => lvl == 1 && (e - 4000 / ks.length.toFloat).abs < 1e-6
      | none => false
  | .error _ => false

/-! ### A run with a unit budget

A store valued at 32 by one process, then a samples log that says that three of its cells took
`10^12` ns there: another process with a budget of 1 s, deepening to 36, splits each of them and
each of their children that can be split (two levels below the measured cell), and values the cells
below them at 36. -/

def fast : Run.Claims := { pollMs := 10, beatMs := 10, staleMs := 600000 }

def cfg (root : System.FilePath) : Deepen.Config :=
  { root, R0 := 32, to := some 32, threads := 2, batchMs := 5, cl := fast, verbose := false,
    sampleRate := none }

/-- `act` with a new temporary directory, removed afterwards. -/
def withTemp {α : Type} (act : System.FilePath → IO α) : IO α := do
  let d ← IO.FS.createTempDir
  try act d finally IO.FS.removeDirAll d

/-- `a ⊆ b`, as intervals of reals: exactly, at a common exponent. -/
def within (a b : CellVal) : Bool :=
  let E := max a.exp b.exp
  b.loAt E ≤ a.loAt E && a.hiAt E ≤ b.hiAt E

/-- Whether the values of the statuses are nested, each inside the one before. -/
def nested (sts : Array Status) : Bool :=
  let vs := sts.toList.filterMap (·.value)
  vs.length == sts.size && (vs.zip vs.tail).all fun (a, b) => within b a

/-- A `cell` line that `parseCellNs` reads: the cell `key` took `ns` at the depth `R`. -/
def timedLine (key : String) (R ns : Nat) : String :=
  "\t".intercalate (["cell", key, toString R] ++ List.replicate 14 "0" ++ [toString ns])

#guard parseCellNs (timedLine "0a" 32 7) == some ("0a", 32, 7)

open Lean Elab Command in
run_cmd do
  let unsplit ← withTemp fun root => do
    discard <| deepen (cfg root)
    deepen { cfg root with to := some 36, unitNs := none }
  let some u := unsplit.value | throwError "no bounds without splits"
  withTemp fun root => do
    discard <| deepen (cfg root)
    let (s, _, _, _) ← openExisting root fast
    let v ← View.refresh {} s false
    let big := (P.cells.filter fun c => !v.exact c && !(splitKids 36 c).isEmpty).take 3
    IO.FS.writeFile (s.dir / "samples-test.log")
      (String.join (big.map fun c => timedLine c.key 32 1000000000000 ++ "\n"))
    let want := big.foldl (fun n c => n + 1 + ((splitKids 36 c).filter fun k => !(splitKids 36 k).isEmpty).length) 0
    let r ← deepen { cfg root with to := some 36, unitNs := some 1e9 }
    let (_, _, P', _) ← openExisting root fast
    let ref ← refineStore s P'
    let v ← View.refresh {} s false
    let some w := r.value | throw (IO.userError "no bounds")
    let some pw := precisionOf w | throw (IO.userError "the bounds meet")
    let some pu := precisionOf u | throw (IO.userError "the bounds meet")
    unless big.length == 3 && r.done && r.splits == want && ref.keys.size == want &&
        ref.live.length > P.cells.length && big.all (ref.children.contains ·.path) &&
        nested r.statuses && r.statuses.all (·.maxNs > 0) &&
        ref.live.all (fun c => v.exact c || ref.depth? v c == some 36) &&
        ref.value v == some w && (pw - pu).abs < 1 do
      throw (IO.userError s!"the run splits {r.splits} cells (want {want}) into {ref.live.length}, precision {pw} against {pu}")
    -- The seal holds the store's bounds.
    let sd ← sealStore root 2 false fast
    unless sd.stored == some w && sd.value.any (within w ·) do
      throw (IO.userError s!"the seal gives {repr sd.value}, the store {repr w}")

end Chaitin.U2.SchedTests
