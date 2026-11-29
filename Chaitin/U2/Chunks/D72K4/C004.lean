import Chaitin.U2.Chunks.D72K4.Jobs

/-! Slice 4 of 16 of `Chaitin.U2.Chunks.D72K4`, written by `omega u2-chunks`:
jobs 252 to 334. -/

namespace Chaitin.U2.Chunks.D72K4.C004

open Chaitin.U2

theorem chunk : u2ChunkSum 1000 4 72 splits 252 83 = ⟨84464124318078051, 17562921184186048, 487991, 1276⟩ := by native_decide

end Chaitin.U2.Chunks.D72K4.C004
