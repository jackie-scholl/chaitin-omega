import Chaitin.U2.Chunks.D72K4.Jobs

/-! Slice 12 of 16 of `Chaitin.U2.Chunks.D72K4`, written by `omega u2-chunks`:
jobs 483 to 492. -/

namespace Chaitin.U2.Chunks.D72K4.C012

open Chaitin.U2

theorem chunk : u2ChunkSum 1000 4 72 splits 483 10 = ⟨18376903552645, 7880272876456832, 1410687, 0⟩ := by native_decide

end Chaitin.U2.Chunks.D72K4.C012
