import Chaitin.Chunked

/-! Slice 2 of 8 of `Chaitin.Chunks.D56`, written by `omega chunks`:
jobs 20 to 21 of `baseJobs 100 2 56`. -/

namespace Chaitin.Chunks.D56.C002

theorem chunk : Chaitin.chunkSum 100 2 56 20 2 = (285658236, 4334939577728) := by native_decide

end Chaitin.Chunks.D56.C002
