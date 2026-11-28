import Chaitin.Chunked

/-! Slice 4 of 8 of `Chaitin.Chunks.D56`, written by `omega chunks`:
jobs 23 to 24 of `baseJobs 100 2 56`. -/

namespace Chaitin.Chunks.D56.C004

theorem chunk : Chaitin.chunkSum 100 2 56 23 2 = (166, 4328988393216) := by native_decide

end Chaitin.Chunks.D56.C004
