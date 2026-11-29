import Chaitin.U2.Chunks.D72K4.Jobs

/-! Slice 7 of 16 of `Chaitin.U2.Chunks.D72K4`, written by `omega u2-chunks`:
jobs 416 to 431. -/

namespace Chaitin.U2.Chunks.D72K4.C007

open Chaitin.U2

theorem chunk : u2ChunkSum 1000 4 72 splits 416 16 = ⟨304561909421992, 5523386138466816, 3087758, 0⟩ := by native_decide

end Chaitin.U2.Chunks.D72K4.C007
