import Chaitin.U2.Chunks.D72K4.Jobs

/-! Slice 6 of 16 of `Chaitin.U2.Chunks.D72K4`, written by `omega u2-chunks`:
jobs 364 to 415. -/

namespace Chaitin.U2.Chunks.D72K4.C006

open Chaitin.U2

theorem chunk : u2ChunkSum 1000 4 72 splits 364 52 = ⟨2647392747497845, 22598153953900960, 857176, 0⟩ := by native_decide

end Chaitin.U2.Chunks.D72K4.C006
