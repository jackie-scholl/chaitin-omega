import Chaitin.U2.Chunks.D72K4.Jobs

/-! Slice 2 of 16 of `Chaitin.U2.Chunks.D72K4`, written by `omega u2-chunks`:
jobs 107 to 202. -/

namespace Chaitin.U2.Chunks.D72K4.C002

open Chaitin.U2

theorem chunk : u2ChunkSum 1000 4 72 splits 107 96 = ⟨78467565213946575, 37284472448969648, 189597, 1152⟩ := by native_decide

end Chaitin.U2.Chunks.D72K4.C002
