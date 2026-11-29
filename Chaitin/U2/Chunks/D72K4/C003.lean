import Chaitin.U2.Chunks.D72K4.Jobs

/-! Slice 3 of 16 of `Chaitin.U2.Chunks.D72K4`, written by `omega u2-chunks`:
jobs 203 to 251. -/

namespace Chaitin.U2.Chunks.D72K4.C003

open Chaitin.U2

theorem chunk : u2ChunkSum 1000 4 72 splits 203 49 = ⟨145602094760270189, 31240321943344544, 629739, 0⟩ := by native_decide

end Chaitin.U2.Chunks.D72K4.C003
