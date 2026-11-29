import Chaitin.U2.Chunks.D72K4.Jobs

/-! Slice 1 of 16 of `Chaitin.U2.Chunks.D72K4`, written by `omega u2-chunks`:
jobs 40 to 106. -/

namespace Chaitin.U2.Chunks.D72K4.C001

open Chaitin.U2

theorem chunk : u2ChunkSum 1000 4 72 splits 40 67 = ⟨222859040603607925, 18727380123816704, 346201, 285056⟩ := by native_decide

end Chaitin.U2.Chunks.D72K4.C001
