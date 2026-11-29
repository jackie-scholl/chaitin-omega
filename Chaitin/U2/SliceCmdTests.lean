import Chaitin.U2.SliceCmd
import Chaitin.U2.BestSound

/-!
Tests of `u2_slice%` and `u2_total%` (`Chaitin.U2.SliceCmd`): their statements agree with
`native_decide` on the same equations, their axioms are those of `native_decide`, a value
cannot be supplied, `u2_slice%` takes only `u2ChunkSum` slices, and `u2_total%` rejects slices
that are not contiguous.
-/

open scoped ENNReal

namespace Chaitin.U2.SliceCmdTests

open Chaitin.U2

-- Only slices of `u2ChunkSum` with literal bounds: any other `Tally` is rejected.
/--
error: `u2_slice%` needs `u2ChunkSum fuel E Ed R splits a n` with literals `a`, `n`:
  { halt := 1, undec := 2, text := 3, dlo := 4, dhi := 5, tnodes := 6, dnodes := 7 } +
    { halt := 10, undec := 20, text := 30, dlo := 40, dhi := 50, tnodes := 60, dnodes := 70 }
-/
#guard_msgs in
u2_slice% tiny : (⟨1, 2, 3, 4, 5, 6, 7⟩ : Tally) + ⟨10, 20, 30, 40, 50, 60, 70⟩

/--
error: `u2_slice%` needs `u2ChunkSum fuel E Ed R splits a n` with literals `a`, `n`:
  u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 [[]] (2 * 0) 4
-/
#guard_msgs in
u2_slice% notLit : u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 [[]] (2 * 0) 4

u2_slice% small : u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 [[]] 0 4

example : u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 [[]] 0 4 =
    ⟨132, 0, 16696606284, 17743770890824, 17729624997888, 91, 15⟩ := small

example : u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 [[]] 0 4 =
    ⟨132, 0, 16696606284, 17743770890824, 17729624997888, 91, 15⟩ := by native_decide

/--
info: 'Chaitin.U2.SliceCmdTests.small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Chaitin.U2.SliceCmdTests.small._native.u2_slice.ax_1]
-/
#guard_msgs in
open Lean in
run_cmd do
  let axs ← collectAxioms ``small
  logInfo m!"'{``small}' depends on axioms: {(axs.qsort Name.lt).toList}"

-- The command takes no value: an equation is not a term of type `Tally`.
/--
error: Type mismatch
  u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 [[]] 0 4 = 0
has type
  Prop
but is expected to have type
  Tally
-/
#guard_msgs in
u2_slice% bad : u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 [[]] 0 4 = 0

def sp : List (List Nat) := [[], [8]]

theorem len : (u2Jobs sp 24).length = 5 := by native_decide

u2_slice% s0 : u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 sp 0 2
u2_slice% s1 : u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 sp 2 3

/--
info: Chaitin.U2.SliceCmdTests.bnd :
  ↑1052839 / 2 ^ 24 ≤ Ω_U2 ∧ Ω_U2 ≤ ↑1052840 / 2 ^ 24
-/
#guard_msgs in
u2_total% tot, bnd from len s0 s1

example : (1052839 : ℝ≥0∞) / 2 ^ 24 ≤ Ω_U2 ∧ Ω_U2 ≤ 1052840 / 2 ^ 24 := bnd

example : (1052839 : ℝ≥0∞) / 2 ^ 24 ≤ Ω_U2 ∧ Ω_U2 ≤ 1052840 / 2 ^ 24 :=
  omega2_bounds_jobs (t := u2JobsFrom 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 sp 0) rfl
    (by native_decide) (by native_decide)

/-- error: Chaitin.U2.SliceCmdTests.s1 starts at job 2, not 0 -/
#guard_msgs in
u2_total% tot2, bnd2 from len s1 s0

/-- error: Chaitin.U2.SliceCmdTests.len does not state `(u2Jobs splits R).length = 2`:
  (u2Jobs sp 24).length = 5 -/
#guard_msgs in
u2_total% tot3, bnd3 from len s0

end Chaitin.U2.SliceCmdTests
