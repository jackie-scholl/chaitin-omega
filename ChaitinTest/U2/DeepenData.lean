import Chaitin.U2.Deepen

/-!
Tests of the splits of the data of a finished program (`Chaitin.U2.dataCells`, `refineData`): a
cell's path past a finished program reads as 4 data bits a symbol (`Cell.state`); `dataSplits`
accepts a program only where no word of fewer than 4 more data bits halts; the 16 data children of
a cell sum to its value at the same settings, for programs of `u2Partition 1000 32 32 0 32` and
for four programs whose data walks are among the widest data leaves of a deepening to 100; the
refined partition with data splits, nested too, is the frontier of all the splits; and on a store
in a temporary directory, `u2-store-split` splits a finished program's data and refuses one that
`dataSplits` does not accept, `u2-deepen` values the data cells, and the seal is
`Partition.coverValueAt` of the refined partition and contains the store's bounds.
-/

namespace Chaitin.U2.DeepenDataTests

open Chaitin.U2 Chaitin.U2.Deepen Chaitin.Cli

def at32 : Settings := ⟨32, 32, 32, 1000⟩
def at36 : Settings := ⟨36, 36, 36, 1000⟩
def at40 : Settings := ⟨40, 40, 40, 1000⟩

def P : Partition := u2Partition 1000 32 32 0 Run.autoShare

/-- The program and data of a cell past a finished program. -/
def finished (c : Cell) : Option (Program × List Bool) := c.state.bind (·.finish)

/-- Whether `dataSplits` accepts the cell's program and data. -/
def dataOk (c : Cell) : Bool := match finished c with
  | some (Q, d) => dataSplits Q d
  | none => false

/-- The cells of `P` at a finished program whose data can be split. -/
def dcand : List Cell := P.cells.filter dataOk

/-- The 16 data children of a cell. -/
def kids (c : Cell) : List Cell := (List.range 16).map fun i => ⟨c.path ++ [i]⟩

/-- `a ⊆ b`, as intervals of reals: exactly, at a common exponent. -/
def within (a b : CellVal) : Bool :=
  let E := max a.exp b.exp
  b.loAt E ≤ a.loAt E && a.hiAt E ≤ b.hiAt E

/-- `a` and `b` are the same interval. -/
def same (a b : CellVal) : Bool := within a b && within b a

/-- Whether the 16 data children of `c` sum to its value at `st`. -/
def kidsSum (st : Settings) (c : Cell) : Bool :=
  same (CellVal.sum ((kids c).map (·.val st))) (c.val st)

/-! ### Paths past a finished program -/

-- `!a!a!a!a%` (reads 4 bits, then halts): each symbol after `%` is 4 data bits, high bit first.
#guard (finished ⟨[12, 0, 12, 0, 12, 0, 12, 0, 13, 5, 12]⟩).map (·.2) ==
  some [false, true, false, true, true, true, false, false]
-- A text symbol after `%` is data too; a path that does not reach `%` has no data.
#guard (finished ⟨[13, 13]⟩).map (·.2) == some [true, true, false, true]
#guard (finished ⟨[12, 0]⟩).isNone

-- `%` halts on no data, and `!a%` after one bit: neither can be split. `!a!a!a!a%` reads 4
-- bits first, `=a,a,a%` loops and `!a=a,a,a%` reads forever.
#guard !dataOk ⟨[13]⟩ && !dataOk ⟨[12, 0, 13]⟩ && dataOk ⟨[12, 0, 12, 0, 12, 0, 12, 0, 13]⟩ &&
  dataOk ⟨[10, 0, 9, 0, 9, 0, 13]⟩ && dataOk ⟨[12, 0, 10, 0, 9, 0, 9, 0, 13]⟩
-- After 4 bits `!a!a!a!a%` halts: its children cannot be split.
#guard (kids ⟨[12, 0, 12, 0, 12, 0, 12, 0, 13]⟩).all (!dataOk ·)

/-! ### The children's sum -/

#guard dcand.length ≥ 4 && dcand.all fun c => [at32, at36, at40].all (kidsSum · c)
#guard [at36, at40].all (kidsSum · ⟨[12, 0, 12, 0, 12, 0, 12, 0, 13]⟩)

/-- Programs of 21 symbols with wide data leaves at depth 100 (`!a+b,c+a,c&c,a=c,a,d%`,
`!a!b+c,1!d&a,c=c,a,b%`, `!a!b+c,a!d+e,a=e,c,d%`, `+a,b!c!b!d+e,c=e,e,f%`): their data walks
start to branch at 88. -/
def heavy : List Cell := ["c081928092b290a29093d","c0c1829fc3b092a29091d","c0c18290c38490a49293d","8091c2c1c38492a49495d"].filterMap Cell.ofKey?

#guard heavy.length == 4 && heavy.all dataOk
#guard heavy.all fun c => [⟨88, 88, 88, 1000⟩, ⟨90, 90, 90, 1000⟩].all (kidsSum · c)
-- The value of the first is not trivial: its upper end is below the weight of its text.
#guard (heavy[0]!.val ⟨90, 90, 90, 1000⟩).hi < potD * 2 ^ 6

/-! ### The refined partition -/

/-- The refined partition of `P` by the keys `ks`, or `none` if it is refused. -/
def refined (ks : List String) : Option Refined := (Refined.build P ks.toArray).toOption

/-- A data child of the first candidate, split too. -/
def nested : Cell := ⟨dcand[0]!.path ++ [3]⟩

def keys : List String := (dcand.take 4 ++ [nested]).map Cell.key

#guard match refined keys with
  | some r =>
    let splits := P.splits ++ keys.filterMap (Cell.ofKey? · |>.map (·.path))
    r.part.Tiles && r.part.Covers && r.live == r.part.cells &&
      r.part.cells == frontierCells r.part.R0 splits &&
      r.part.cells.length == P.cells.length + 4 * 15 + 15 &&
      (dcand.take 4).all (fun c => r.children[c.path]? == some (kids c)) &&
      r.children[nested.path]? == some (kids nested) && !r.live.contains nested &&
      (kids nested).all (r.parent[·.path]? == some nested.path)
  | none => false

-- A split at a program that `dataSplits` does not accept leaves the frontier as it is.
#guard match P.cells.find? fun c => (finished c).isSome && !dataOk c with
  | some c => frontierCells P.R0 (P.splits ++ [c.path]) == P.cells
  | none => false

/-! ### A store -/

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

open Lean Elab Command in
run_cmd withTemp fun root => do
  let r1 ← deepen (cfg root)
  let some v1 := r1.value | throw (IO.userError "no bounds")
  -- A whole program that `dataSplits` does not accept is refused.
  let some whole := P.cells.find? fun c => (finished c).isSome && !dataOk c
    | throw (IO.userError "no whole program to refuse")
  let e ← errorOf (splitStore root [dcand[0]!.key, whole.key] fast)
  unless has e "do not all read past" && has e "nothing was split" do
    throw (IO.userError s!"the split of {whole.key} says {e}")
  let (s, _, _, _) ← openExisting root fast
  unless (← s.splitFiles).isEmpty do throw (IO.userError "a refused split wrote a file")
  -- The data of 4 programs, then a data child of one of them.
  let d ← splitStore root ((dcand.take 4).map Cell.key) fast
  unless d.after.live.length == P.cells.length + 4 * 15 do
    throw (IO.userError s!"the split gives {d.after.live.length} cells")
  discard <| splitStore root [nested.key] fast
  let r2 ← deepen { cfg root with to := some 40 }
  let ref ← refineStore s (← openExisting root fast).2.2.1
  let v ← View.refresh {} s false
  let some w := ref.value v | throw (IO.userError "no bounds with splits")
  unless r2.done && ref.keys.size == 5 && within w v1 &&
      (kids nested).all (fun c => ref.live.contains c && (v.exact c || v.depth? c == some 40)) do
    throw (IO.userError s!"the run with data splits gives {repr w}")
  -- The seal is `Partition.coverValueAt` of the refined partition at its assignment, and
  -- contains the store's bounds.
  let sd ← sealStore root 2 false fast
  let body ← match Run.parseKeyed (assignmentKey s.part.id) (← IO.FS.readFile sd.file) with
    | .ok b => pure b
    | _ => throw (IO.userError "the assignment does not read back")
  let some (dflt, m) := parseAssignment body | throw (IO.userError "the assignment does not parse")
  let A := assignmentOf m dflt
  unless sd.part.cells == ref.part.cells && sd.value == sd.part.coverValueAt A &&
      sd.stored == some w && sd.value.all (within w ·) && sd.part.Covers do
    throw (IO.userError s!"the seal gives {repr sd.value}, the store {repr w}")

end Chaitin.U2.DeepenDataTests
