import Chaitin.U2.Chunks.D72K4.Jobs

/-! Slice 8 of 16 of `Chaitin.U2.Chunks.D72K4`, written by `omega u2-chunks`:
jobs 432 to 444. -/

namespace Chaitin.U2.Chunks.D72K4.C008

open Chaitin.U2

theorem chunk : u2ChunkSum 1000 4 72 splits 432 13 = ⟨72359538327373552, 7147232204044112, 2735070, 0⟩ := by native_decide

end Chaitin.U2.Chunks.D72K4.C008
