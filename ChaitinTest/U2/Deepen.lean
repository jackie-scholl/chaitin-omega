import Chaitin.U2.Deepen

/-!
Tests of `u2-deepen`, `u2-seal` and the store commands (`Chaitin.U2.Deepen`), on stores in
temporary directories with the 432 cells of `u2Partition 1000 32 32 0 32`, deepened from 32 to 40:
a run gives bounds that tighten after every batch and end at the intersection of each cell's values
at every depth; a run stopped after some batches and resumed gives the same bounds without
recomputing a cell; facts of another code are used and intersected; two processes on one store
split the cells; and the seal is `Partition.valueAt` of the assignment it writes. Also the
conventions that `cellsFormat` covers, pinned (`ChaitinTest/U2/DeepenCover.lean` tests stores whose
cells are not the frontier of their splits).
-/

namespace Chaitin.U2.DeepenTests

open Chaitin.U2 Chaitin.U2.Deepen Chaitin.Cli

/-! ### What the format covers

A change to any of these changes what a stored fact means: it bumps `cellsFormat` (and then the
first check below). -/

#guard cellsFormat == 1
#guard storeKey == s!"{Store.semanticsKey}-cells1"
#guard (Cell.key ⟨[]⟩, Cell.key ⟨[0, 10, 15, 3]⟩, Cell.key ⟨[1, 2]⟩) == ("-", "0af3", "12")
#guard Cell.ofKey? "0af3" == some ⟨[0, 10, 15, 3]⟩ && Cell.ofKey? "-" == some ⟨[]⟩
#guard (Cell.ofKey? "0A").isNone
#guard potD == 2 ^ 32

/-! ### The claim order: shallowest, then the most gap per nanosecond, then heaviest, then index -/

#guard gapRate 1 0 == 1 && gapRate 0 0 == 0 && gapRate 6 3 == 2
#guard
  let cs : Array (Nat × Nat × Float × Nat) :=
    #[(0, 36, gapRate 1 1000, 5), (1, 32, gapRate 1 1e9, 1), (2, 36, gapRate 4 1000, 1),
      (3, 36, gapRate 1 1000, 7), (4, 36, gapRate 1 1000, 7), (5, 32, gapRate 1 10, 1)]
  (cs.qsort candBefore).map (·.1) == #[5, 1, 2, 3, 4, 0]

example (v : CellVal) : v = ⟨v.exp, v.lo, v.hi⟩ := rfl
example (st : Settings) : st = ⟨st.R, st.t, st.td, st.fuel⟩ := rfl
example : CellVal.trivial = ⟨0, 0, potD⟩ := rfl
example (e : Nat) (x : Tally) : CellVal.ofTally e x = ⟨e, x.loS potD, x.hiS potD⟩ := rfl
example (st : Settings) (j : Job) :
    st.jobVal j = u2JobVal st.fuel (u2Thresh st.R st.t) (u2Thresh st.R st.td) j := rfl
example (c : Cell) (st : Settings) :
    c.job st = c.state.map fun s => ⟨c.path, st.R - 4 * c.path.length, s⟩ := rfl
example (c : Cell) (st : Settings) (j : Job) (h : c.job st = some j) :
    c.val st = .ofTally j.depth (st.jobVal j) := by simp [Cell.val, h]

-- A fact holds a value's numbers, and its bound gives them back.
#guard
  let v : CellVal := ⟨36, 5, 9⟩
  let f := factOf ⟨[1, 2]⟩ ⟨36, 36, 0, 1000⟩ v "c"
  (f.key, f.R, f.t, f.td, f.fuel, f.exp, f.lo, f.hi, f.code) == ("12", 36, 36, 0, 1000, 36, 5, 9, "c") &&
    valOfBound (.ofFact f) == v && settingsOf f == ⟨36, 36, 0, 1000⟩

/- The code key covers `Cells` and what it imports, and not the store or the commands. -/
#guard ["Chaitin.U2.Cells", "Chaitin.U2.Best", "Chaitin.U2.Machine", "Chaitin.U2.Frontier",
  "Chaitin.U2.Observe"].all cellModules.contains
#guard !["Chaitin.U2.Deepen", "Chaitin.U2.Store", "Chaitin.U2.Run", "Chaitin.Cli",
  "Chaitin.U2.LeafSample", "Chaitin.U2.Gap"].any cellModules.contains
#guard cellCode != Run.codeKey && cellCode.startsWith s!"lean-{Lean.versionString}-"

/-! ### The partition's note and the depths -/

#guard parseNote (partitionNote 1000 60 32 [[], [3], [3, 12]]) ==
  some { fuel := 1000, R0 := 60, share := 32, splits := [[], [3], [3, 12]] }
#guard parseNote (partitionNote 1000 60 32 []) == some { fuel := 1000, R0 := 60, share := 32, splits := [] }
#guard (parseNote "u2Partition 1000 60 59 0 32 splits -").isNone
#guard (parseNote "share 32").isNone
#guard (nextDepth 60 4 none, nextDepth 60 4 (some 60), nextDepth 60 4 (some 62),
  nextDepth 60 4 (some 64), nextDepth 60 4 (some 40)) == (60, 64, 64, 68, 60)

#guard
  let cs : List (Cell × Settings) := [(⟨[1]⟩, ⟨40, 40, 0, 1000⟩), (⟨[2, 3]⟩, ⟨36, 36, 0, 999⟩)]
  match parseAssignment (assignmentText ⟨32, 32, 0, 1000⟩ cs) with
  | some (d, m) =>
    let A := assignmentOf m d
    d == ⟨32, 32, 0, 1000⟩ && m.size == 2 && cs.all (fun (c, st) => A c == st) &&
      A ⟨[4]⟩ == d
  | none => false
#guard (parseAssignment "default R 1 t 1 td 0 fuel 9\ncell 1 R 2 t 2 td x fuel 9\n").isNone

/-- The seal's glue, on a list of computed values: `sealOf` of each live cell's value at its
settings is `Partition.coverValueAt`. -/
example (P : Partition) (A : Assignment) :
    sealOf P (P.live.map fun c => c.val (A c)) = P.coverValueAt A :=
  sealOf_eq (by simp) fun i _ _ => by simp

/-! ### Runs -/

def at32 : Settings := ⟨32, 32, 32, 1000⟩
def at36 : Settings := ⟨36, 36, 36, 1000⟩
def at40 : Settings := ⟨40, 40, 40, 1000⟩

def P : Partition := u2Partition 1000 32 32 0 Run.autoShare

#guard P.cells.length == 432

/-- The bounds of the intersection of each cell's values at 32, 36 and 40. -/
def allDepths : Option CellVal :=
  P.value fun c => ((c.val at32).inter (c.val at36)).inter (c.val at40)

/-- `a ⊆ b`, as intervals of reals: exactly, at a common exponent. -/
def within (a b : CellVal) : Bool :=
  let E := max a.exp b.exp
  b.loAt E ≤ a.loAt E && a.hiAt E ≤ b.hiAt E

/-- `a` and `b` are the same interval. -/
def same (a b : CellVal) : Bool := within a b && within b a

/-- Whether the values of the statuses are nested, each inside the one before. -/
def nested (sts : Array Status) : Bool :=
  let vs := sts.toList.filterMap (·.value)
  vs.length == sts.size && (vs.zip vs.tail).all fun (a, b) => within b a

def fast : Run.Claims := { pollMs := 10, beatMs := 10, staleMs := 600000 }

def cfg (root : System.FilePath) : Deepen.Config :=
  { root, R0 := 32, to := some 40, threads := 2, batchMs := 5, cl := fast, verbose := false }

/-- `act` with a new temporary directory, removed afterwards. -/
def withTemp {α : Type} (act : System.FilePath → IO α) : IO α := do
  let d ← IO.FS.createTempDir
  try act d finally IO.FS.removeDirAll d

open Lean Elab Command in
run_cmd do
  let some all := allDepths | throwError "the cells do not tile"
  let some u40 := P.valueAt (.uniform at40) | throwError "the cells do not tile"
  unless within all u40 do throwError "the intersection is not inside the bounds at 40"
  -- One run: the bounds tighten after every batch, and end at the intersection of each cell's
  -- values at every depth. Exact cells are deepened no further.
  let (single, sealed) ← withTemp fun root => do
    let r ← deepen (cfg root)
    unless r.done && r.statuses.size > 3 && nested r.statuses do
      throw (IO.userError s!"the run gives {r.statuses.size} statuses, done {r.done}")
    let some v := r.value | throw (IO.userError "no bounds")
    unless same v all do throw (IO.userError s!"the run ends at {repr v}, not {repr all}")
    let some last := r.statuses.back? | throw (IO.userError "no status")
    unless last.missing == 0 && last.value == r.value && last.progress.target.isNone &&
        last.precision == r.value.bind precisionOf && r.start == sumOf P.live fun _ => .trivial do
      throw (IO.userError s!"the last status is {repr last}")
    -- The rounds go up, and the share of the gap in open text leaves is known and a share.
    let rounds := r.statuses.toList.filterMap (·.progress.target)
    unless (rounds.zip rounds.tail).all (fun (a, b) => a ≤ b) && rounds.head? == some 32 &&
        r.statuses.all (fun st => st.text.all fun (t, c) => 0 ≤ t && t ≤ 1 && 0 < c && c ≤ 1) &&
        r.statuses.any (·.text.isSome) do
      throw (IO.userError s!"the rounds are {rounds}")
    let n32 := (r.costs.lookup 32).map (·.cells)
    unless n32 == some 432 && r.computed < 3 * 432 && last.exact > 0 do
      throw (IO.userError s!"the run computed {r.computed} cells, {n32} at 32")
    -- The seal recomputes each cell at its deepest fact's settings: `Partition.valueAt` of the
    -- assignment it writes, which reads back.
    let sd ← sealStore root 2 false fast
    let text ← IO.FS.readFile sd.file
    let some (dflt, m) := (match Run.parseKeyed (assignmentKey (← openExisting root fast).1.part.id) text with
        | .ok b => parseAssignment b
        | _ => none)
      | throw (IO.userError s!"the assignment {sd.file} does not read back")
    let A := assignmentOf m dflt
    unless dflt == at32 && P.cells.map A == sd.settings && sd.value == P.valueAt A &&
        sd.value == P.coverValueAt A &&
        sd.stored == r.value && sd.partition == "u2Partition 1000 32 32 0 32" &&
        sd.hash == Store.checkOf (assignmentText dflt (P.cells.map fun c => (c, A c))) do
      throw (IO.userError s!"the seal gives {repr sd.value}")
    unless (P.cells.map A).all (fun st => st == at32 || st == at36 || st == at40) &&
        (P.cells.map A).any (· == at32) do
      throw (IO.userError "the assignment is not that of the deepest facts")
    return (r, sd)
  unless sealed.value.isSome do throwError "no sealed bounds"
  -- Stopped after 3 batches and resumed: the same bounds, still tightening, and no cell computed
  -- twice. The seal of the stopped store is `Partition.valueAt` of its assignment.
  withTemp fun root => do
    let r1 ← deepen { cfg root with batches := some 3 }
    unless !r1.done && r1.statuses.size == 3 do throw (IO.userError "the run did not stop")
    let sd ← sealStore root 2 false fast
    let some (dflt, m) := (match Run.parseKeyed (assignmentKey (← openExisting root fast).1.part.id)
          (← IO.FS.readFile sd.file) with
        | .ok b => parseAssignment b
        | _ => none)
      | throw (IO.userError "the assignment does not read back")
    unless sd.value == P.valueAt (assignmentOf m dflt) do
      throw (IO.userError "the seal of a stopped run is not valueAt")
    let r2 ← deepen (cfg root)
    unless r2.done && nested (r1.statuses ++ r2.statuses) &&
        r1.computed + r2.computed == single.computed && r2.value == single.value do
      throw (IO.userError s!"the resumed run computed {r1.computed} + {r2.computed} cells")
    -- A rerun has nothing to do; another --from or --fuel is refused, naming both.
    let r3 ← deepen (cfg root)
    unless r3.done && r3.computed == 0 && r3.value == single.value do
      throw (IO.userError "the rerun computed cells")
    for bad in [{ cfg root with R0 := 36 }, { cfg root with fuel := 500 }] do
      match ← (deepen bad).toBaseIO with
      | .ok _ => throw (IO.userError "a run with other settings opened the store")
      | .error e =>
        unless (toString e).startsWith "the store " && ((toString e).splitOn "--from 32 --fuel 1000").length > 1 do
          throw (IO.userError s!"the refusal says {e}")
  -- Interrupted (the flag set once a claim is held): it stops at once with the signal, leaving no
  -- claim, and a rerun resumes and ends at the bounds of one run, computing only the cells that
  -- the first did not store.
  withTemp fun root => do
    let flag ← IO.mkRef (none : Option Nat)
    let claims := root / storeKey / "claims"
    let watcher ← IO.asTask (prio := .dedicated) do
      repeat
        -- Both nested: a `(← …)` in a condition runs before it.
        if ← claims.pathExists then
          if !(← claims.readDir).isEmpty then break
        IO.sleep 1
      flag.set (some 2)
    let r1 ← deepen { cfg root with interrupt := some flag }
    discard <| IO.wait watcher
    unless r1.interrupted == some 2 && !r1.done && (← claims.readDir).isEmpty do
      throw (IO.userError s!"the interrupted run gives {r1.interrupted}, done {r1.done}")
    let r2 ← deepen (cfg root)
    unless r2.done && r2.interrupted.isNone && r2.value == single.value &&
        r1.computed + r2.computed == single.computed && (← claims.readDir).isEmpty do
      throw (IO.userError s!"the resumed run computed {r1.computed} + {r2.computed} cells")
  -- Facts of another code are used: a store deepened to 36 by the code `old` and to 40 by `new`
  -- computes only the cells at 40, and ends at the same bounds. A fact by a third code, at 44, is
  -- intersected with them.
  withTemp fun root => do
    let r1 ← deepen { cfg root with to := some 36, code := "old" }
    let r2 ← deepen { cfg root with code := "new" }
    unless r1.done && r2.done && r2.value == single.value &&
        r2.costs.map (·.1) == [40] &&
        r2.computed == ((single.costs.lookup 40).map (·.cells)).getD 0 do
      throw (IO.userError s!"the run of the new code computed {r2.computed} cells at {r2.costs.map (·.1)}")
    let (s, _, _) ← openExisting root fast
    let v ← View.refresh {} s false
    let some c := P.cells.find? fun c => !v.exact c | throw (IO.userError "every cell is exact")
    let f := factOf c ⟨44, 44, 0, 1000⟩ (c.val ⟨44, 44, 0, 1000⟩) "other"
    s.withLog fun l => l.append [f]
    let v ← v.refresh s false
    let want := (((c.val at32).inter (c.val at36)).inter (c.val at40)).inter (c.val ⟨44, 44, 0, 1000⟩)
    unless same (v.val c) want && v.depth? c == some 44 &&
        (v.byCode.toList.map (·.1)).length == 3 do
      throw (IO.userError s!"the fact of the third code gives {repr (v.val c)}")
    let some w := P.value v.val | throw (IO.userError "no bounds")
    unless within w all do throw (IO.userError "the third code's fact loosened the bounds")
  -- Two processes on one store: the cells claimed by the other one are left to it. Here the other
  -- process holds the claims of the first 100 cells at 32 and stores their facts.
  withTemp fun root => do
    let (s, _, _) ← openDeepen root 1000 32 Run.autoShare fast
    let held := P.cells.take 100
    for c in held do
      unless ← s.tryClaim (claimKey 32 c) do throw (IO.userError "cannot claim")
    let t ← IO.asTask (deepen { cfg root with to := some 32 })
    IO.sleep 200
    s.withLog fun l => l.append (held.map fun c => factOf c at32 (c.val at32) cellCode)
    for c in held do s.release (claimKey 32 c)
    let r ← IO.ofExcept (← IO.wait t)
    let v ← View.refresh {} s false
    unless r.done && r.computed == 332 && v.facts == 432 do
      throw (IO.userError s!"the process computed {r.computed} cells; the store has {v.facts} facts")
  -- Two processes at once: together they compute each cell at each depth once.
  withTemp fun root => do
    let a ← IO.asTask (deepen { cfg root with threads := 1 })
    let b ← IO.asTask (deepen { cfg root with threads := 1 })
    let ra ← IO.ofExcept (← IO.wait a)
    let rb ← IO.ofExcept (← IO.wait b)
    let (s, _, _) ← openExisting root fast
    let v ← View.refresh {} s false
    unless ra.done && rb.done && ra.computed + rb.computed == single.computed &&
        v.facts == single.computed && ra.value == single.value && rb.value == single.value do
      throw (IO.userError s!"the processes computed {ra.computed} and {rb.computed} cells of {single.computed}")
    let claims ← (s.dir / "claims").readDir
    unless claims.isEmpty do throw (IO.userError "claims left behind")

/-! ### The lines of `u2-deepen` -/

#guard (clock 0, clock 59999, clock 2372000, clock 3723000) == ("[0:00]", "[0:59]", "[39:32]", "[1:02:03]")
#guard (precisionText (some 64.94121), precisionText (some (-8.75)), precisionText none) ==
  ("64.9412", "-8.7500", "∞")
#guard (changeText (some 56.13) (some 64.9412), changeText (some 3) (some 1), changeText none (some 1)) ==
  ("+8.8112", "-2.0000", "")
#guard precisionOf ⟨40, 0, potD⟩ == some 40 && precisionOf ⟨40, potD, potD⟩ == none
#guard gapOf ⟨2, 0, potD⟩ == 0.25
#guard batchLine 2372000 395 (some 56.13) (some 64.9412)
    { target := some 92, openCells := 3484, reached := 708, below := 0.81 } (some (0.73, 0.41))
    7 [88, 92] 12300 65000000000 19870000000 ==
  "[39:32] batch 395 · precision 64.9412 (+8.8112) · round →92: 708/3484 open cells (20%), 81% of gap left in cells below 92 · text 73.0% of gap (over cells holding 41% of it) · 7 units at 88,92 in 12.3 s, 65.0 s CPU, the largest 19.87 s"
#guard batchLine 0 1 none (some 31) { target := none, openCells := 3, reached := 3, below := 0 } none
    2 [40] 0 0 0 ==
  "[0:00] batch 1 · precision 31.0000 · no round left: 3 open cells, all at --to · 2 units at 40 in 0.0 s, 0.0 s CPU, the largest 0.00 s"

/-! ### A log followed as it grows -/

open Lean Elab Command in
run_cmd withTemp fun root => do
  let (s, _, _) ← openDeepen root 1000 32 Run.autoShare fast
  let c := P.cells[0]!
  let f := factOf c at32 (c.val at32) "x"
  let l ← s.openLog
  l.append [f]
  let v ← View.refresh {} s false
  unless v.facts == 1 && v.torn == 0 do throw (IO.userError "the first fact was not read")
  -- A line cut short is left, and read once it is whole.
  let line := (factOf c at36 (c.val at36) "x").line
  l.handle.putStr (String.ofList (line.toList.take 20))
  l.handle.flush
  let v ← v.refresh s false
  unless v.facts == 1 && v.torn == 1 && v.depth? c == some 32 do
    throw (IO.userError "the torn line was read")
  l.handle.putStr (String.ofList (line.toList.drop 20) ++ "\n")
  l.handle.flush
  let v ← v.refresh s false
  unless v.facts == 2 && v.torn == 0 && v.depth? c == some 36 && v.damaged == 0 do
    throw (IO.userError "the whole line was not read")
  l.close
  -- A purge reads the store again, without the purged code.
  discard <| s.purge "x" false
  let v ← v.refresh s false
  unless v.facts == 0 && v.depth? c == none do throw (IO.userError "the purged facts are used")

/-! ### The commands -/

def cmd (name : String) : Command :=
  (Deepen.commands.find? (·.names.contains name)).getD
    { names := [], params := [], help := "", run := fun _ => pure 1 }

def parsed (name : String) (args : List String) : Option (List String) :=
  (parseArgs (cmd name) args).toOption.map (·.vals.toList)

#guard parsed "u2-deepen" [] ==
  some ["60", "none", "4", "none", "none", ".lake/omega-store", "0", "1000", "0.5", "20"]
#guard parsed "u2-deepen" ["--from", "64", "--to=80", "--threads", "8", "--sample-rate", "none",
    "--unit-seconds", "0.2"] ==
  some ["64", "80", "4", "none", "none", ".lake/omega-store", "8", "1000", "none", "0.2"]
#guard ((optUnit "none").toOption, (optUnit "0.25").toOption, (optUnit "20").toOption) ==
  (some none, some (some 0.25e9), some (some 20e9))
#guard [optUnit "0", optUnit "x", optUnit "-1"].all (·.toOption.isNone)
#guard parsed "u2-deepen" ["60"] == none
#guard parsed "u2-deepen" ["--from", "x"] == none
#guard parsed "u2-seal" ["--store", "d"] == some ["d", "0"]
#guard parsed "u2-store-purge" ["abc"] == some ["abc", ".lake/omega-store"]
#guard parsed "u2-store-purge" [] == none
#guard parsed "u2-store-status" [] == some [".lake/omega-store"]

/- The exit codes: 2 for bad options, 3 when stopped by `--batches` or `--seconds`, 0 at `--to`;
`u2-store-status` gives 0 on a store whose facts intersect, and an error with no store. -/
open Lean Elab Command in
run_cmd withTemp fun root => do
  let run (args : List String) : IO UInt32 := dispatch "omega" Deepen.commands args
  let base := ["u2-deepen", "--from", "32", "--threads", "2", s!"--store={root}"]
  for bad in [["--to", "x"], ["--seconds", "-1"], ["--step", "0"], ["--batches", "y"],
      ["--sample-rate", "z"], ["--sample-rate", "0.5.1"], ["--unit-seconds", "0"]] do
    unless (← run (base ++ bad)) == 2 do throw (IO.userError s!"{bad} does not exit with 2")
  unless (← (run ["u2-store-status", s!"--store={root}"]).toBaseIO) matches .error _ do
    throw (IO.userError "the status of no store did not fail")
  unless (← run (base ++ ["--to", "36", "--batches", "1"])) == 3 do
    throw (IO.userError "--batches 1 does not exit with 3")
  unless (← run (base ++ ["--to", "36", "--seconds", "0"])) == 3 do
    throw (IO.userError "--seconds 0 does not exit with 3")
  unless (← run (base ++ ["--to", "36"])) == 0 do throw (IO.userError "the rerun does not exit with 0")
  unless (← run ["u2-store-status", s!"--store={root}"]) == 0 do
    throw (IO.userError "u2-store-status does not exit with 0")
  unless (← run ["u2-store-compact", s!"--store={root}"]) == 0 do
    throw (IO.userError "u2-store-compact does not exit with 0")
  unless (← run ["u2-seal", s!"--store={root}", "--threads", "2"]) == 0 do
    throw (IO.userError "u2-seal does not exit with 0")

end Chaitin.U2.DeepenTests
