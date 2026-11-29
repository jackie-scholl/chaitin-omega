import Chaitin.U2.ChunksTest.B32T32D0.Jobs

/-! Slice 1 of 3 of `Chaitin.U2.ChunksTest.B32T32D0`, written by `omega u2-chunks-best 32 32 0`:
jobs 172 to 315. -/

namespace Chaitin.U2.ChunksTest.B32T32D0.C001

open Chaitin.U2

theorem chunk :
    u2ChunkSumBest 1000 E Ed 32 splits 172 144 =
      ⟨16970, 0, 42974981084, 814058713550, 773094113280, 195, 35⟩ := by
  native_decide

end Chaitin.U2.ChunksTest.B32T32D0.C001
