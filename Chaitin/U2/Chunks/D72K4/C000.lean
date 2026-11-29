import Chaitin.U2.Chunks.D72K4.Jobs

/-! Slice 0 of 16 of `Chaitin.U2.Chunks.D72K4`, written by `omega u2-chunks`:
jobs 0 to 39. -/

namespace Chaitin.U2.Chunks.D72K4.C000

open Chaitin.U2

theorem chunk : u2ChunkSum 1000 4 72 splits 0 40 = ⟨73258349972399548, 32746408823443408, 632668, 0⟩ := by native_decide

end Chaitin.U2.Chunks.D72K4.C000
