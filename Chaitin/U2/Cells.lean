module

public import Chaitin.U2.Frontier
public import Chaitin.U2.Observe

/-!
# Cells: a fixed partition of the text tree, each part valued at settings of its own

A `Cell` is a text prefix of a frontier (`Chaitin.U2.Jobs`), by its path of symbols; its parser
state comes from the path (`Cell.state`, `feedPath`), and `Cell.key` is its text for a store
(`Cell.ofKey?` reads it back). Its value at `Settings` (depth `R`, thresholds `t` and `td`,
fuel) is a `CellVal`: `u2JobVal` of the job with the cell's path, `R − 4 · |path|` text bits left
and its parser state, at the thresholds `u2Thresh R t` and `u2Thresh R td`, as exact numerators
`lo` and `hi` in units of `2^{-exp} / potD`, where `exp` is the depth of the job. A value states
that the halting mass of the programs extending the cell's prefix lies in `[lo, hi]` in those
units (`Chaitin.U2.CellVal.Holds`, true of every `Cell.val`: `Chaitin.U2.Cell.val_holds`).
`Cell.valWith` computes the same value (`Cell.valWith_fst`) by the observer walk `u2JobO`, which
hands every node and leaf of the walk to a second observer too, as `u2-deepen` does to sample the
cell's leaves.

A `Partition` is a list of cells that is the frontier of its splits at depth `R0`
(`Partition.Tiles`); `u2Partition` is the frontier that `u2-run` values at depth `R0`. The
frontier settles nothing outside its jobs: a finished program is a job of its own, and the only
children it drops are those that `feed` rejects or the sound text check kills, below which no
program halts. A job is one cell, or, at a finished program whose path is split, the cells of its
data (`jobCells`, `dataCells`): its 16 extensions by 4 data bits, one hexadecimal symbol of the
path each (`Cell.state` reads them as data, `feedCellPath`), split further where their paths are
split. That is done only when the runs show that no word of fewer than 4 more data bits halts
(`dataSplits`), so that the extensions carry the whole mass. So the cells alone carry the whole
mass (there is no "top" part), and
`Partition.value` sums their values, each at its own exponent, rescaled to the largest
(`CellVal.sum`). For any values that hold, in particular for any `Assignment` of settings to the
cells (`Partition.valueAt`), the sum bounds `Ω_U2` (`Chaitin.U2.Ω_U2_bounds_facts`,
`Chaitin.U2.Ω_U2_bounds_cells`). With the same settings for every cell at depth `R0`, it gives
the bounds of `u2JobsFrom … R0 splits 0`.

The cells need not be the frontier itself. Cells that are disjoint (no cell's word is a prefix of
another's) bound `Ω_U2` from below, and cells that every halting program extends bound it from
above (`Chaitin.U2.CellVal.brackets_Ω_U2`). `Partition.Covers` checks both: the cells are disjoint
and every cell of the frontier of the splits extends one of them, by hash sets of words. The cells
that no cell of the frontier extends (`Partition.live` leaves them out) then carry no mass, and the
sum of the values of the others bounds `Ω_U2` (`Partition.coverValueAt`,
`Chaitin.U2.Ω_U2_bounds_cover`). So a store's cells stay usable when a stronger text check drops
cells from the frontier of its splits.
-/

@[expose] public section

namespace Chaitin.U2

/-- A cell: a text prefix, by its path of symbols from the empty text. -/
structure Cell where
  /-- The path of symbols. -/
  path : List Nat
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- One symbol of a cell's path from the parser state `s`: `feed` in program text, and after `%`
its 4 bits (`Code.toBits`) appended to the data, as the bit parser reads them. -/
def feedCell (s : PState) (c : Code) : Option PState :=
  match s.mode with
  | .data bits => some { s with mode := .data (bits ++ c.toBits) }
  | _ => feed s c

/-- The parser state after the symbols `p` from `s`, each read by `feedCell`: `feedPath` up to the
end of a program, and 4 data bits for each symbol after it. -/
def feedCellPath : PState → List Nat → Option PState
  | s, [] => some s
  | s, c :: p => (feedCell s ⟨c % 16, Nat.mod_lt _ (by decide)⟩).bind (feedCellPath · p)

/-- The parser state after the cell's path, if `feedCellPath` accepts it: past the end of a
program, its state holds the program and the data bits of the rest of the path. -/
def Cell.state (c : Cell) : Option PState := feedCellPath PState.init c.path

/-- The symbols of the cell's path, each mod 16 as `feedPath` reads them. -/
def Cell.text (c : Cell) : Text := c.path.map fun n => ⟨n % 16, Nat.mod_lt _ (by decide)⟩

/-- The bits of the cell's text prefix. -/
def Cell.word (c : Cell) : Word := c.text.toBits

/-! ## Keys -/

/-- The lowercase hexadecimal digit of `n` (below 16). -/
def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (n + '0'.toNat) else Char.ofNat (n - 10 + 'a'.toNat)

/-- The value of a lowercase hexadecimal digit. -/
def hexVal (ch : Char) : Option Nat :=
  if '0' ≤ ch ∧ ch ≤ '9' then some (ch.toNat - '0'.toNat)
  else if 'a' ≤ ch ∧ ch ≤ 'f' then some (ch.toNat - 'a'.toNat + 10)
  else none

/-- The format of a stored cell value: what `Cell.key`'s text and a `CellVal`'s numbers mean. A
store of cell values names it in its directory (`Chaitin.U2.Deepen.storeKey`), so a store of
another format is not read. Bump it on any change to `Cell.key` or `Cell.ofKey?`, to `CellVal`'s
fields or units (`2^{-exp} / potD`, and `potD` itself), or to the meaning of `Settings`' fields;
`ChaitinTest/U2/Deepen.lean` pins these and fails until it is bumped. -/
def cellsFormat : Nat := 1

/-- The text of a cell for a store: its symbols in lowercase hexadecimal, one digit each, or `-`
for the empty path. A change to it bumps `cellsFormat`. -/
def Cell.key (c : Cell) : String :=
  if c.path.isEmpty then "-" else String.ofList (c.path.map hexDigit)

/-- The cell of a key (`Cell.key`), if it is one. -/
def Cell.ofKey? (s : String) : Option Cell :=
  if s = "-" then some ⟨[]⟩
  else
    match s.toList.mapM hexVal with
    | some [] => none
    | some l => some ⟨l⟩
    | none => none

theorem hexVal_hexDigit : ∀ n : Fin 16, hexVal (hexDigit n) = some n := by decide

theorem hexDigit_ne_minus : ∀ n : Fin 16, hexDigit n ≠ '-' := by decide

theorem mapM_hexVal {l : List Nat} (h : ∀ n ∈ l, n < 16) :
    (l.map hexDigit).mapM hexVal = some l := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    rw [List.map_cons, List.mapM_cons, hexVal_hexDigit ⟨n, h n (by simp)⟩,
      ih fun m hm => h m (by simp [hm])]
    rfl

/-- A key reads back as its cell, when every symbol of the path is one (below 16). -/
theorem Cell.ofKey?_key {c : Cell} (h : ∀ n ∈ c.path, n < 16) : Cell.ofKey? c.key = some c := by
  obtain ⟨path⟩ := c
  cases path with
  | nil => rfl
  | cons n l =>
    have hne : String.ofList ((n :: l).map hexDigit) ≠ "-" := by
      intro he
      have := congrArg String.toList he
      rw [String.toList_ofList] at this
      have hl : l = [] := by
        cases l with
        | nil => rfl
        | cons _ _ => simp at this
      subst hl
      exact hexDigit_ne_minus ⟨n, h n (by simp)⟩ (by simp at this; exact this)
    simp only [Cell.key, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Cell.ofKey?, hne,
      String.toList_ofList, mapM_hexVal h]

/-! ## Values -/

/-- The settings of a cell's value: the depth `R`, the thresholds `t` and `td` (as for
`u2-run R t td`) and the fuel. -/
structure Settings where
  /-- The depth. -/
  R : Nat
  /-- The threshold of the text, as `u2Thresh R t`. -/
  t : Nat
  /-- The threshold of the data, as `u2Thresh R td`. -/
  td : Nat
  /-- The fuel. -/
  fuel : Nat
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Bounds on the halting mass below a cell: `lo ≤ potD · 2^exp · m ≤ hi` for the mass `m` of the
programs extending its prefix (`Chaitin.U2.CellVal.Holds`). A change to its fields or units bumps
`cellsFormat`. -/
structure CellVal where
  /-- The exponent: the units are `2^{-exp} / potD`. -/
  exp : Nat
  /-- The lower end. -/
  lo : Nat
  /-- The upper end. -/
  hi : Nat
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- The job of a cell at settings `st`: its path, `st.R − 4 · |path|` text bits left and its
parser state, if it has one. -/
def Cell.job (c : Cell) (st : Settings) : Option Job :=
  c.state.map fun s => ⟨c.path, st.R - 4 * c.path.length, s⟩

/-- The combined tally of a job at the thresholds of `st`. -/
def Settings.jobVal (st : Settings) (j : Job) : Tally :=
  u2JobVal st.fuel (u2Thresh st.R st.t) (u2Thresh st.R st.td) j

/-- The value of a tally of a job of depth `exp`. -/
def CellVal.ofTally (exp : Nat) (x : Tally) : CellVal := ⟨exp, x.loS potD, x.hiS potD⟩

/-- The value that holds of every prefix: its mass is at most `1`. -/
def CellVal.trivial : CellVal := ⟨0, 0, potD⟩

/-- The value of a cell at settings `st`: `Settings.jobVal` of its job, or `CellVal.trivial`
where its path does not parse. -/
def Cell.val (c : Cell) (st : Settings) : CellVal :=
  match c.job st with
  | some j => .ofTally j.depth (st.jobVal j)
  | none => .trivial

/-- The observer that sums the tally in the first part of its state, as `tallyObs`, and hands
every event to `obs` in the second. -/
def pairObs {β : Type} (obs : β → Ev → β) (a : Tally × β) (e : Ev) : Tally × β :=
  (a.1 + e.tally, obs a.2 e)

/-- The value of a cell at settings `st` from one observer walk (`u2JobO`) of its job `j` that
also hands every event to `obs`, from the state `init j`: the value, which is `Cell.val`
(`Cell.valWith_fst`), and the state `obs` ends in, `none` where the path does not parse. -/
def Cell.valWith {β : Type} (obs : β → Ev → β) (init : Job → β) (c : Cell) (st : Settings) :
    CellVal × Option β :=
  match c.job st with
  | some j =>
    let r := u2JobO (pairObs obs) st.fuel (u2Thresh st.R st.t) (u2Thresh st.R st.td) j
      (0, init j)
    (.ofTally j.depth r.1, some r.2)
  | none => (.trivial, none)

/-- The value of `Cell.valWith` is `Cell.val`, whatever the other observer does. -/
theorem Cell.valWith_fst {β : Type} (obs : β → Ev → β) (init : Job → β) (c : Cell)
    (st : Settings) : (c.valWith obs init st).1 = c.val st := by
  unfold Cell.valWith Cell.val
  cases c.job st with
  | none => rfl
  | some j =>
    show CellVal.ofTally _ (u2JobO (pairObs obs) _ _ _ j (0, init j)).1 = _
    rw [u2JobO_map (pairObs obs) tallyObs Prod.fst (fun _ _ => rfl)]
    exact congrArg _ (u2JobO_tally ..)

/-- The lower end at the exponent `E` (at least `exp`). -/
def CellVal.loAt (E : Nat) (v : CellVal) : Nat := v.lo * 2 ^ (E - v.exp)

/-- The upper end at the exponent `E` (at least `exp`). -/
def CellVal.hiAt (E : Nat) (v : CellVal) : Nat := v.hi * 2 ^ (E - v.exp)

/-- Two values of one cell intersected, at the larger exponent. -/
def CellVal.inter (a b : CellVal) : CellVal :=
  let E := max a.exp b.exp
  ⟨E, max (a.loAt E) (b.loAt E), min (a.hiAt E) (b.hiAt E)⟩

/-- The largest exponent of the values, or `0`. -/
def maxExp (vs : List CellVal) : Nat := vs.foldr (fun v e => max v.exp e) 0

/-- The sum of values at the exponent `E` (at least all of theirs). -/
def CellVal.sumAt (E : Nat) (vs : List CellVal) : CellVal :=
  ⟨E, (vs.map (CellVal.loAt E)).sum, (vs.map (CellVal.hiAt E)).sum⟩

/-- The sum of values at the largest exponent. -/
def CellVal.sum (vs : List CellVal) : CellVal := CellVal.sumAt (maxExp vs) vs

/-- The bounds `(lo, hi)` of a value in units of `2^{-exp}`, rounding outwards. -/
def CellVal.bounds (v : CellVal) : Nat × Nat := (v.lo / potD, (v.hi + potD - 1) / potD)

/-! ## Partitions -/

/-- A fixed partition of the text tree: cells that should be the frontier of `splits` at depth
`R0` (`Partition.Tiles`), or cover it (`Partition.Covers`). -/
structure Partition where
  /-- The depth of the frontier. -/
  R0 : Nat
  /-- The splits of the frontier. -/
  splits : List (List Nat)
  /-- The cells: for `Partition.Tiles`, in the frontier's order. -/
  cells : List Cell
  deriving Repr, Inhabited

/-- The words of fewer than `n` bits. -/
def wordsBelow : Nat → List (List Bool)
  | 0 => []
  | n + 1 => [] :: (wordsBelow n).flatMap fun v => [false :: v, true :: v]

/-- The steps of each run of `dataSplits`. -/
def dataSplitFuel : Nat := 10000

/-- Whether no word of fewer than 4 data bits past the data `d` of `P` halts, by runs of
`dataSplitFuel` steps: for each `v` of at most 3 bits, the run on `d ++ v` reads past its data,
fails or loops (`outcome` is `.eof`, `.fatal` or `.loops`). Then the halting mass below `d` is
that of its 16 extensions by 4 bits, so a cell at `d` can be split into them. -/
def dataSplits (P : Program) (d : List Bool) : Bool :=
  (wordsBelow 4).all fun v =>
    match outcome P dataSplitFuel (d ++ v) with
    | .eof _ | .fatal | .loops => true
    | .halt | .undecided _ => false

/-- The cells below a cell of the program `P` with the data `d` and `b` bits left, at the path
`path`, split where its path is in `H`: the cell itself, or, if `H` holds its path, it has 4 bits
left and `dataSplits P d` holds, the cells below its 16 data extensions by 4 bits, one symbol of
the path each. -/
def dataCells (H : Std.HashSet (List Nat)) (P : Program) : List Nat → Nat → List Bool → List Cell
  | path, b + 4, d =>
    if H.contains path && dataSplits P d then
      (List.finRange 16).flatMap fun c => dataCells H P (path ++ [c.val]) b (d ++ Code.toBits c)
    else [⟨path⟩]
  | path, _, _ => [⟨path⟩]

/-- The cells of a job of a frontier split where the paths are in `H`: the job's own, or, below a
finished program, `dataCells`. -/
def jobCells (H : Std.HashSet (List Nat)) (j : Job) : List Cell :=
  match j.state.finish with
  | some (P, d) => dataCells H P j.path j.bits d
  | none => [⟨j.path⟩]

/-- The cells of the frontier of `splits` at depth `R0`: the cells of its jobs (`jobCells`), so a
split at a finished program splits its data. -/
def frontierCells (R0 : Nat) (splits : List (List Nat)) : List Cell :=
  (u2Jobs splits R0).flatMap (jobCells (Std.HashSet.ofList splits))

/-- The partition of the frontier of `splits` at depth `R0`. -/
def Partition.ofSplits (R0 : Nat) (splits : List (List Nat)) : Partition :=
  ⟨R0, splits, frontierCells R0 splits⟩

/-- Whether the cells are the frontier of the splits at depth `R0`. -/
def Partition.Tiles (P : Partition) : Bool := P.cells == frontierCells P.R0 P.splits

/-- The partition of the frontier that `u2-run` values at depth `R0` with the thresholds `t`, `td`
and the fuel `fuel`: `u2ChunkSplits` for `share` (`u2-run` with `--slices 0` takes
`Chaitin.U2.Run.autoShare`). -/
def u2Partition (fuel R0 t td share : Nat) : Partition :=
  .ofSplits R0 (u2ChunkSplits fuel R0 t td share)

/-- The sum of the values `F` of the cells, if they tile (`Partition.Tiles`). -/
def Partition.value (P : Partition) (F : Cell → CellVal) : Option CellVal :=
  if P.Tiles then some (CellVal.sum (P.cells.map F)) else none

/-- Settings for each cell. -/
abbrev Assignment := Cell → Settings

/-- The same settings for every cell. -/
def Assignment.uniform (st : Settings) : Assignment := fun _ => st

/-- The sum of the values of the cells, each at its settings, if they tile. -/
def Partition.valueAt (P : Partition) (A : Assignment) : Option CellVal :=
  P.value fun c => c.val (A c)

/-! ## Cells that cover a frontier -/

/-- The words of the first `k` symbols of the cell's path, for each `k` up to its length: its own
word last. -/
def Cell.prefixWords (c : Cell) : List Word :=
  (List.range (c.path.length + 1)).map fun k => c.word.take (4 * k)

/-- Whether the words are distinct and none is in `H`. -/
def wordsDistinct : List Word → Std.HashSet Word → Bool
  | [], _ => true
  | w :: ws, H => !H.contains w && wordsDistinct ws (H.insert w)

/-- Whether the cells are disjoint: their words are distinct and none is a prefix of another
(`Chaitin.U2.CellsDisjoint`), by the words of the shorter prefixes of each cell's path, looked up
in a hash set. -/
def cellsDisjoint (cs : List Cell) : Bool :=
  let H := Std.HashSet.ofList (cs.map Cell.word)
  wordsDistinct (cs.map Cell.word) {} &&
    cs.all fun c => (List.range c.path.length).all fun k => !H.contains (c.word.take (4 * k))

/-- Whether every cell of `ds` extends a cell of `cs` (or is one), looked up in a hash set. -/
def cellsCover (cs ds : List Cell) : Bool :=
  let H := Std.HashSet.ofList (cs.map Cell.word)
  ds.all fun d => d.prefixWords.any H.contains

/-- The cells of the frontier of the partition's splits at depth `R0`, with this code. -/
def Partition.frontier (P : Partition) : List Cell := frontierCells P.R0 P.splits

/-- Whether the cells are disjoint and cover the frontier of the splits: every cell of
`Partition.frontier` extends one of them. Then they cover every halting program
(`Chaitin.U2.Partition.Covers.halting`), as the frontier does. It holds of the frontier itself, and
still holds when a stronger text check drops cells from the frontier, or when more splits refine
them, so a store's cells stay usable. -/
def Partition.Covers (P : Partition) : Bool :=
  cellsDisjoint P.cells && cellsCover P.cells P.frontier

/-- The cells that some cell of `Partition.frontier` extends (or is): the others, which the
frontier no longer reaches, carry no halting mass when the cells cover it. -/
def Partition.live (P : Partition) : List Cell :=
  let L := Std.HashSet.ofList (P.frontier.flatMap Cell.prefixWords)
  P.cells.filter fun c => L.contains c.word

/-- The sum of the values `F` of the live cells (`Partition.live`), if the cells cover the
frontier (`Partition.Covers`). -/
def Partition.coverValue (P : Partition) (F : Cell → CellVal) : Option CellVal :=
  if P.Covers then some (CellVal.sum (P.live.map F)) else none

/-- The sum of the values of the live cells, each at its settings, if the cells cover the
frontier. -/
def Partition.coverValueAt (P : Partition) (A : Assignment) : Option CellVal :=
  P.coverValue fun c => c.val (A c)

end Chaitin.U2
