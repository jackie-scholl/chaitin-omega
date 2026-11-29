import ChaitinTest.Chunks.B32T32D0.Total

/-!
Tests of `#u2_recheck` (`Chaitin.U2.SliceCmd`): it evaluates again the slices of the small
chunked certificate, and rejects hand-written axioms named like those of `u2_slice%` that state a
wrong value or another statement.
-/

/--
info: ChaitinTest.Chunks.omega2_bounds_B32T32D0: rechecked 3 axioms of `u2_slice%`: [ChaitinTest.Chunks.B32T32D0.C000.chunk._native.u2_slice.ax_1,
 ChaitinTest.Chunks.B32T32D0.C001.chunk._native.u2_slice.ax_1,
 ChaitinTest.Chunks.B32T32D0.C002.chunk._native.u2_slice.ax_1]
other axioms, not rechecked: [propext,
 Classical.choice,
 Quot.sound,
 ChaitinTest.Chunks.B32T32D0.length._native.native_decide.ax_1_1]
-/
#guard_msgs in
#u2_recheck ChaitinTest.Chunks.omega2_bounds_B32T32D0

namespace Chaitin.U2.RecheckTests

open Chaitin.U2

axiom right._native.u2_slice.ax_1 :
  u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 [[]] 0 4 =
    ⟨132, 0, 16696606284, 17743770890824, 17729624997888⟩

theorem right : u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 [[]] 0 4 =
    ⟨132, 0, 16696606284, 17743770890824, 17729624997888⟩ := right._native.u2_slice.ax_1

-- A hand-written axiom of the right value passes: the command checks statements, not origins.
/--
info: Chaitin.U2.RecheckTests.right: rechecked 1 axioms of `u2_slice%`: [Chaitin.U2.RecheckTests.right._native.u2_slice.ax_1]
other axioms, not rechecked: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#u2_recheck right

axiom wrong._native.u2_slice.ax_1 :
  u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 [[]] 0 4 =
    ⟨132, 0, 16696606284, 17743770890824, 17729624997887⟩

theorem wrong : u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 [[]] 0 4 =
    ⟨132, 0, 16696606284, 17743770890824, 17729624997887⟩ := wrong._native.u2_slice.ax_1

/--
error: Chaitin.U2.RecheckTests.wrong._native.u2_slice.ax_1 states the wrong value:
  u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 [[]] 0 4 =
    { halt := 132, undec := 0, text := 16696606284, dlo := 17743770890824, dhi := 17729624997887 }
The slice evaluates to
  { halt := 132, undec := 0, text := 16696606284, dlo := 17743770890824, dhi := 17729624997888 }
-/
#guard_msgs in
#u2_recheck wrong

axiom other._native.u2_slice.ax_1 : (2 : Nat) + 2 = 5

theorem other : (2 : Nat) + 2 = 5 := other._native.u2_slice.ax_1

/--
error: Chaitin.U2.RecheckTests.other._native.u2_slice.ax_1 does not state `u2ChunkSum … a n = ⟨…⟩` as `u2_slice%` does:
  2 + 2 = 5
-/
#guard_msgs in
#u2_recheck other

end Chaitin.U2.RecheckTests
