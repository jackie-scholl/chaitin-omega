import Chaitin.U2.ChunksTest.B32T32D0.Jobs

/-! Slice 0 of 3 of `Chaitin.U2.ChunksTest.B32T32D0`, written by `omega u2-chunks-best 32 32 0`:
jobs 0 to 171. -/

namespace Chaitin.U2.ChunksTest.B32T32D0.C000

open Chaitin.U2

theorem chunk :
    u2ChunkSumBest 1000 E Ed 32 splits 0 172 =
      ⟨17002, 0, 41725375804, 676609912030, 635655159808, 188, 42⟩ := by
  native_decide

end Chaitin.U2.ChunksTest.B32T32D0.C000
