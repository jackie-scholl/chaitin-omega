import Chaitin.U2.Deepen

/-!
Tests of `u2-deepen`, `u2-seal` and `u2-store-status` (`Chaitin.U2.Deepen`) on stores whose cells
are not the frontier of their splits, in temporary directories, with the 432 cells of
`u2Partition 1000 32 32 0 32`.
-/

namespace Chaitin.U2.DeepenCoverTests

open Chaitin.U2 Chaitin.U2.Deepen Chaitin.Cli

def at32 : Settings := ⟨32, 32, 0, 1000⟩
def at36 : Settings := ⟨36, 36, 0, 1000⟩

def P : Partition := u2Partition 1000 32 32 0 Run.autoShare

#guard P.cells.length == 432

def fast : Run.Claims := { pollMs := 10, beatMs := 10, staleMs := 600000 }

def cfg (root : System.FilePath) : Deepen.Config :=
  { root, R0 := 32, to := some 32, threads := 2, batchMs := 5, cl := fast, verbose := false }

/-- `act` with a new temporary directory, removed afterwards. -/
def withTemp {α : Type} (act : System.FilePath → IO α) : IO α := do
  let d ← IO.FS.createTempDir
  try act d finally IO.FS.removeDirAll d

/-! ### A frontier that changed

A store's cells are read from its keys and need only cover the frontier of its splits with this
code (`Partition.Covers`). These stores are made with other cells than that frontier: with a cell
that the text check kills, as if a weaker one had made them, and against more splits, as if the
frontier had been refined. Both are used, with a note; the killed cell is left out and not
deepened. Cells that miss a cell of the frontier, or of which one extends another, are refused,
naming them. -/

/-- A child of a split path of `P` that the text check kills. -/
def killed : Cell :=
  ((P.splits.flatMap fun q => (List.range 16).map fun n => (⟨q ++ [n]⟩ : Cell)).find? fun c =>
    match c.state with
    | some s => s.finish.isNone && textCheck s
    | none => false).getD ⟨[]⟩

#guard killed.path != [] && !(P.cells.contains killed)

/-- Paths of 40 cells of `P` with text left to split. -/
def extra : List (List Nat) :=
  (((u2Jobs P.splits 32).filter fun j => j.bits ≥ 4 && j.state.finish.isNone).map (·.path)).take 40

/-- Makes a store under `root` whose partition has the splits `splits` and the cells `cells`, with
the note of `u2Partition 1000 32 32 0 autoShare`. -/
def storeWith (root : System.FilePath) (splits : List (List Nat)) (cells : List Cell) : IO Unit :=
  discard <| Store.openStore root (some (storePartition 1000 32 Run.autoShare ⟨32, splits, cells⟩))
    fast storeKey

/-- The message of the error that `act` throws, or `""`. -/
def errorOf {α : Type} (act : IO α) : IO String := do
  match ← act.toBaseIO with
  | .ok _ => return ""
  | .error e => return toString e

/-- Whether `s` contains `t`. -/
def has (s t : String) : Bool := (s.splitOn t).length > 1

open Lean Elab Command in
run_cmd do
  -- With a killed cell: the store is used, with a note; the killed cell gets no fact, and the
  -- bounds and the seal are those of `P`'s cells.
  withTemp fun root => do
    storeWith root P.splits (P.cells ++ [killed])
    let (s, _, Q, note) ← openExisting root fast
    unless note.any (has · "the other 1 carry no mass") && Q.cells.length == 433 &&
        Q.live == P.cells do
      throw (IO.userError s!"the store with a killed cell opens with the note {note}")
    let r ← deepen { cfg root with to := some 36 }
    let want := P.value fun c => (c.val at32).inter (c.val at36)
    unless r.done && r.value == want do
      throw (IO.userError s!"the store with a killed cell ends at {repr r.value}")
    let v ← View.refresh {} s false
    unless v.depth? killed == none && v.facts == r.computed do
      throw (IO.userError "the killed cell was deepened")
    let sd ← sealStore root 2 false fast
    let some (dflt, m) := (match Run.parseKeyed (assignmentKey s.part.id)
          (← IO.FS.readFile sd.file) with
        | .ok b => parseAssignment b
        | _ => none)
      | throw (IO.userError "the assignment does not read back")
    let A := assignmentOf m dflt
    unless sd.value == Q.coverValueAt A && sd.value == P.valueAt A && sd.stored == r.value &&
        sd.settings.length == 432 && sd.partition.startsWith "⟨32, S, C⟩" do
      throw (IO.userError s!"the seal of the store with a killed cell gives {repr sd.value}, on {sd.partition}")
  -- Against more splits: the store is used, with a note, and every cell is live.
  withTemp fun root => do
    storeWith root (P.splits ++ extra) P.cells
    let (_, _, Q, note) ← openExisting root fast
    unless note.any (has · "the other 0 carry no mass") && !Q.Tiles && Q.live == P.cells do
      throw (IO.userError s!"the store against more splits opens with the note {note}")
    let r ← deepen { cfg root with to := some 32 }
    unless r.done && r.computed == 432 && r.value == P.valueAt (.uniform at32) do
      throw (IO.userError s!"the store against more splits ends at {repr r.value}")
  -- Cells that miss a cell of the frontier, or of which one extends another: refused by every
  -- command, naming the cells.
  let c := P.cells[0]!
  let parent : Cell := ⟨c.path.dropLast⟩
  for (cells, why) in [
      (P.cells.drop 1, s!"the cell {c.key} of the frontier extends no cell of the store"),
      (P.cells ++ [parent], s!"the cell {c.key} extends the cell {parent.key}")] do
    withTemp fun root => do
      storeWith root P.splits cells
      for e in [← errorOf (deepen (cfg root)), ← errorOf (openExisting root fast),
          ← errorOf (sealStore root 2 false fast)] do
        unless has e "do not cover the frontier of its splits" && has e why do
          throw (IO.userError s!"the refusal says {e}, not {why}")

end Chaitin.U2.DeepenCoverTests
