import Chaitin.U2.Chunks.B72T72D0
import Chaitin.U2.Digits

/-! The first 49 bits of Ω_U2, from the chunked certificate `omega2_bounds_B72T72D0`. In the
non-default target `ChaitinChunks`: `lake build Chaitin.U2.Chunks.B72T72D0Digits`. -/

namespace Chaitin.U2.Chunks

open Chaitin.U2 Chaitin.Random

/-- **The first 49 bits of Ω_U2**, fixed by `omega2_bounds_B72T72D0` (`Ω2pre_of_bounds`). -/
theorem omega2_pre_49 :
    Ω2pre 49 = numeral 49 0b0001000000010000101001110111000011111010010110111 :=
  Ω2pre_of_bounds (by decide) omega2_bounds_B72T72D0 (by decide) (by decide)

end Chaitin.U2.Chunks
