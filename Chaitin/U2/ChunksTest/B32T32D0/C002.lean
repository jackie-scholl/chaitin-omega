import Chaitin.U2.ChunksTest.B32T32D0.Jobs

/-! Slice 2 of 3 of `Chaitin.U2.ChunksTest.B32T32D0`, written by `omega u2-chunks-best 32 32 0`:
jobs 316 to 459. -/

namespace Chaitin.U2.ChunksTest.B32T32D0.C002

open Chaitin.U2

theorem chunk :
    u2ChunkSumBest 1000 E Ed 32 splits 316 144 =
      ⟨268435456, 0, 43418282736, 4540297795264808, 4540261468209152, 167, 33⟩ := by
  native_decide

end Chaitin.U2.ChunksTest.B32T32D0.C002
