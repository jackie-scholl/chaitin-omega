import Chaitin.U2.Chunks.D72K4
import Chaitin.U2.Digits

/-! The first 48 bits of Ω_U2, from the chunked certificate `omega2_bounds_D72K4`. In the
non-default target `ChaitinChunks`: `lake build Chaitin.U2.Chunks.D72K4Digits`. -/

namespace Chaitin.U2.Chunks

open Chaitin.U2 Chaitin.Random

/-- **The first 48 bits of Ω_U2**, fixed by `omega2_bounds_D72K4` (`Ω2pre_of_bounds`). -/
theorem omega2_pre_48 :
    Ω2pre 48 = numeral 48 0b000100000001000010100111011100001111101001011011 :=
  Ω2pre_of_bounds (by decide) omega2_bounds_D72K4 (by decide) (by decide)

end Chaitin.U2.Chunks
