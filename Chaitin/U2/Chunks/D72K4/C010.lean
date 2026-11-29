import Chaitin.U2.Chunks.D72K4.Jobs

/-! Slice 10 of 16 of `Chaitin.U2.Chunks.D72K4`, written by `omega u2-chunks`:
jobs 456 to 468. -/

namespace Chaitin.U2.Chunks.D72K4.C010

open Chaitin.U2

theorem chunk : u2ChunkSum 1000 4 72 splits 456 13 = ⟨19575447138, 104378557882704, 9894272, 0⟩ := by native_decide

end Chaitin.U2.Chunks.D72K4.C010
