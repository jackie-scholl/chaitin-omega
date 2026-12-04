import Certificates.Examples
import Certificates.Paper
import Certificates.Run40
import Certificates.Run60
import ChaitinTest.Chunks.B32T32D0.Total

/-!
Tests of `#u2_recheck` (`Chaitin.U2.SliceCmd`): it evaluates again the slices of the small
chunked certificate and the terms of the `native_decide` axioms of `Ω_U2_bounds_28` and of every
one that `comparator.json` permits (those of `countU2_61`, `Ω_U2_bounds_44`, `Ω_U2_bounds_56`,
`Ω_U2_bounds_run_40` and `Ω_U2_bounds_run_60`), and rejects hand-written axioms named like those
of `u2_slice%` or `native_decide` that state a wrong value or another statement.
-/

/--
info: ChaitinTest.Chunks.Ω_U2_bounds_B32T32D0: rechecked 3 axioms of `u2_slice%`: [ChaitinTest.Chunks.B32T32D0.C000.chunk._native.u2_slice.ax_1,
 ChaitinTest.Chunks.B32T32D0.C001.chunk._native.u2_slice.ax_1,
 ChaitinTest.Chunks.B32T32D0.C002.chunk._native.u2_slice.ax_1]
rechecked 1 axioms of `native_decide`: [ChaitinTest.Chunks.B32T32D0.length._native.native_decide.ax_1_1]
other axioms, not rechecked: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#u2_recheck ChaitinTest.Chunks.Ω_U2_bounds_B32T32D0

/--
info: Chaitin.U2.Ω_U2_bounds_28: rechecked 0 axioms of `u2_slice%`: []
rechecked 1 axioms of `native_decide`: [Chaitin.U2.Ω_U2_bounds_28._native.native_decide.ax_1_1]
other axioms, not rechecked: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#u2_recheck Chaitin.U2.Ω_U2_bounds_28

-- The axiom behind Table 2 and the partial sums of §6, which `comparator.json` permits.
/--
info: Chaitin.U2.paper_partial_sums: rechecked 0 axioms of `u2_slice%`: []
rechecked 1 axioms of `native_decide`: [Chaitin.U2.countU2_61._native.native_decide.ax_1_1]
other axioms, not rechecked: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#u2_recheck Chaitin.U2.paper_partial_sums

-- The other `native_decide` axioms that `comparator.json` permits: those of `Ω_U2_bounds_44`
-- (behind `Ω_U2_pre_40`), `Ω_U2_bounds_48` (behind `paper_lower_bound`), `Ω_U2_bounds_56`,
-- `Ω_U2_bounds_run_40` and `Ω_U2_bounds_run_60`.
/--
info: Chaitin.U2.Ω_U2_pre_40: rechecked 0 axioms of `u2_slice%`: []
rechecked 1 axioms of `native_decide`: [Chaitin.U2.Ω_U2_bounds_44._native.native_decide.ax_1_1]
other axioms, not rechecked: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#u2_recheck Chaitin.U2.Ω_U2_pre_40

/--
info: Chaitin.U2.paper_lower_bound: rechecked 0 axioms of `u2_slice%`: []
rechecked 1 axioms of `native_decide`: [Chaitin.U2.Ω_U2_bounds_48._native.native_decide.ax_1_1]
other axioms, not rechecked: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#u2_recheck Chaitin.U2.paper_lower_bound

/--
info: Chaitin.U2.Ω_U2_bounds_56: rechecked 0 axioms of `u2_slice%`: []
rechecked 1 axioms of `native_decide`: [Chaitin.U2.Ω_U2_bounds_56._native.native_decide.ax_1_1]
other axioms, not rechecked: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#u2_recheck Chaitin.U2.Ω_U2_bounds_56

/--
info: Chaitin.U2.Ω_U2_bounds_run_40: rechecked 0 axioms of `u2_slice%`: []
rechecked 2 axioms of `native_decide`: [Chaitin.U2.Ω_U2_bounds_run_40._native.native_decide.ax_1_1,
 Chaitin.U2.Ω_U2_bounds_run_40._native.native_decide.ax_1_2]
other axioms, not rechecked: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#u2_recheck Chaitin.U2.Ω_U2_bounds_run_40

/--
info: Chaitin.U2.Ω_U2_bounds_run_60: rechecked 0 axioms of `u2_slice%`: []
rechecked 2 axioms of `native_decide`: [Chaitin.U2.Ω_U2_bounds_run_60._native.native_decide.ax_1_1,
 Chaitin.U2.Ω_U2_bounds_run_60._native.native_decide.ax_1_2]
other axioms, not rechecked: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#u2_recheck Chaitin.U2.Ω_U2_bounds_run_60

namespace Chaitin.U2.RecheckTests

open Chaitin.U2

axiom right._native.u2_slice.ax_1 :
  u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 [[]] 0 4 =
    ⟨0, 0, 18313259253760, 18310703874048, 0⟩

theorem right : u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 [[]] 0 4 =
    ⟨0, 0, 18313259253760, 18310703874048, 0⟩ := right._native.u2_slice.ax_1

-- A hand-written axiom of the right value passes: the command checks statements, not origins.
/--
info: Chaitin.U2.RecheckTests.right: rechecked 1 axioms of `u2_slice%`: [Chaitin.U2.RecheckTests.right._native.u2_slice.ax_1]
rechecked 0 axioms of `native_decide`: []
other axioms, not rechecked: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#u2_recheck right

axiom wrong._native.u2_slice.ax_1 :
  u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 [[]] 0 4 =
    ⟨0, 0, 18313259253760, 18310703874047, 0⟩

theorem wrong : u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 [[]] 0 4 =
    ⟨0, 0, 18313259253760, 18310703874047, 0⟩ := wrong._native.u2_slice.ax_1

/--
error: Chaitin.U2.RecheckTests.wrong._native.u2_slice.ax_1 states the wrong value:
  u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 [[]] 0 4 =
    { halt := 0, undec := 0, text := 18313259253760, dlo := 18310703874047, dhi := 0 }
The slice evaluates to
  { halt := 0, undec := 0, text := 18313259253760, dlo := 18310703874048, dhi := 0 }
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

axiom nright._native.native_decide.ax_1_1 : decide (u2Bounds 1000 20 0 0 = (65802, 65803)) = true

theorem nright : u2Bounds 1000 20 0 0 = (65802, 65803) :=
  of_decide_eq_true nright._native.native_decide.ax_1_1

-- A hand-written `native_decide` axiom of a true statement passes too.
/--
info: Chaitin.U2.RecheckTests.nright: rechecked 0 axioms of `u2_slice%`: []
rechecked 1 axioms of `native_decide`: [Chaitin.U2.RecheckTests.nright._native.native_decide.ax_1_1]
other axioms, not rechecked: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#u2_recheck nright

axiom nwrong._native.native_decide.ax_1_1 : decide (u2Bounds 1000 20 0 0 = (65802, 65804)) = true

theorem nwrong : u2Bounds 1000 20 0 0 = (65802, 65804) :=
  of_decide_eq_true nwrong._native.native_decide.ax_1_1

/--
error: Chaitin.U2.RecheckTests.nwrong._native.native_decide.ax_1_1 states `e = true`, but `e` evaluates to `false`:
  decide (u2Bounds 1000 20 0 0 = (65802, 65804))
-/
#guard_msgs in
#u2_recheck nwrong

axiom nother._native.native_decide.ax_1_1 : (2 : Nat) + 2 = 5

theorem nother : (2 : Nat) + 2 = 5 := nother._native.native_decide.ax_1_1

/--
error: Chaitin.U2.RecheckTests.nother._native.native_decide.ax_1_1 does not state `e = true` of a closed `e` as `native_decide` does:
  2 + 2 = 5
-/
#guard_msgs in
#u2_recheck nother

end Chaitin.U2.RecheckTests
