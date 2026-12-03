import Chaitin.U2.CellsSound
import ChaitinTest.Chunks.B32T32D0.Jobs

/-!
# Tests of the cells

The partition of the frontier of the chunked certificate `ChaitinTest.Chunks.B32T32D0`
(`u2Partition 1000 32 32 0 3`, `ChaitinTest/U2/Cli.lean`): with the same settings for every cell
it gives the bounds of `u2JobsFrom` on that frontier, which are those that `omega u2-run 32`
prints; with some cells deeper, bounds that contain those of all of them deeper. The keys of its
cells read back.
-/

namespace Chaitin.U2.CellsTests

open Chaitin.U2

def P32 : Partition := .ofSplits 32 ChaitinTest.Chunks.B32T32D0.splits

def at32 : Settings := ⟨32, 32, 0, 1000⟩

def at36 : Settings := ⟨36, 36, 0, 1000⟩

/-- The cells whose symbols sum to a multiple of 3 at depth 36, the others at 32. -/
def mixed : Assignment := fun c =>
  if c.path.sum % 3 == 0 then at36 else at32

#guard P32.Tiles
#guard P32.cells.length == (u2Jobs P32.splits 32).length

/- The same settings for every cell: the bounds of `u2JobsFrom` on the frontier, at exponent 32,
which are those that `omega u2-run 32` prints. -/
#guard
  let w := u2JobsFrom 1000 (u2Thresh 32 32) (u2Thresh 32 0) 32 P32.splits 0
  (P32.valueAt (.uniform at32)).map (fun v => (v.exp, v.bounds)) ==
    some (32, (w.lo potD, w.hi potD))

#guard (P32.valueAt (.uniform at32)).map CellVal.bounds == some (269526896, 269526898)

/- Some cells at depth 36: the sum is at exponent 36, and its bounds contain those with every
cell at 36 and lie inside those with every cell at 32. -/
#guard
  match P32.valueAt mixed, P32.valueAt (.uniform at36), P32.valueAt (.uniform at32) with
  | some m, some d, some s =>
    m.exp == 36 && d.exp == 36 && m.bounds.1 ≤ d.bounds.1 && d.bounds.2 ≤ m.bounds.2 &&
      s.bounds.1 * 16 ≤ m.bounds.1 && m.bounds.2 ≤ s.bounds.2 * 16
  | _, _, _ => false

/- A list of cells that is not the frontier of the splits gives no value. -/
#guard (({ P32 with cells := P32.cells.drop 1 } : Partition).valueAt (.uniform at32)).isNone
#guard (({ P32 with cells := P32.cells.reverse } : Partition).valueAt (.uniform at32)).isNone

/- The values of one cell at two depths intersect to one inside both. -/
#guard
  let c := P32.cells[5]!
  let a := c.val at32
  let b := c.val at36
  let i := a.inter b
  i.exp == 36 && a.loAt 36 ≤ i.lo && b.loAt 36 ≤ i.lo && i.hi ≤ a.hiAt 36 && i.hi ≤ b.hiAt 36

/- A cell whose path does not parse gets the trivial value. -/
#guard (Cell.val ⟨[16]⟩ at32) == CellVal.trivial

/-! ## Keys -/

#guard (Cell.key ⟨[]⟩, Cell.key ⟨[0, 10, 15, 3]⟩) == ("-", "0af3")
#guard Cell.ofKey? "0af3" == some ⟨[0, 10, 15, 3]⟩ && Cell.ofKey? "-" == some ⟨[]⟩
#guard (["", "0aF", "g", "0-", " 1", "--"].map Cell.ofKey?).all (·.isNone)
#guard P32.cells.all fun c => Cell.ofKey? c.key == some c

/-! ## Axioms -/

/--
info: 'Chaitin.U2.Ω_U2_bounds_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_cells

/--
info: 'Chaitin.U2.Cell.val_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cell.val_holds

end Chaitin.U2.CellsTests
