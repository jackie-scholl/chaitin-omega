import Chaitin.U2.BestSound
import Chaitin.U2.SliceCmd
import Chaitin.U2.ChunksTest.B32T32D0.C000
import Chaitin.U2.ChunksTest.B32T32D0.C001
import Chaitin.U2.ChunksTest.B32T32D0.C002

/-! The certificate for Ω_U2 from the combined explorer with depth at most 32, text stopping
below 2^-32 and no data bits walked (td = 0), from 3 slices of the 460 jobs of `B32T32D0.splits`,
written by `omega u2-chunks-best 32 32 0`. Build it with
`lake build Chaitin.U2.ChunksTest.B32T32D0`: `u2_total%` adds up the values of the slices and
states the bounds `omega2_bounds_B32T32D0`, which it prints. -/

namespace Chaitin.U2.ChunksTest

open Chaitin.U2

theorem B32T32D0.length : (u2Jobs B32T32D0.splits 32).length = 460 := by native_decide

u2_total% B32T32D0.total, omega2_bounds_B32T32D0 from B32T32D0.length B32T32D0.C000.chunk
  B32T32D0.C001.chunk B32T32D0.C002.chunk

end Chaitin.U2.ChunksTest

/--
info: 'Chaitin.U2.ChunksTest.omega2_bounds_B32T32D0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Chaitin.U2.ChunksTest.B32T32D0.length._native.native_decide.ax_1_1,
 Chaitin.U2.ChunksTest.B32T32D0.C000.chunk._native.u2_slice.ax_1,
 Chaitin.U2.ChunksTest.B32T32D0.C001.chunk._native.u2_slice.ax_1,
 Chaitin.U2.ChunksTest.B32T32D0.C002.chunk._native.u2_slice.ax_1]
-/
#guard_msgs in
#print axioms Chaitin.U2.ChunksTest.omega2_bounds_B32T32D0
