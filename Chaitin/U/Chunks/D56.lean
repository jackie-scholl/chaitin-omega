import Chaitin.U.CharStep
import Chaitin.U.Chunks.D56.C000
import Chaitin.U.Chunks.D56.C001
import Chaitin.U.Chunks.D56.C002
import Chaitin.U.Chunks.D56.C003
import Chaitin.U.Chunks.D56.C004
import Chaitin.U.Chunks.D56.C005
import Chaitin.U.Chunks.D56.C006
import Chaitin.U.Chunks.D56.C007

/-! The 56-bit certificate from 8 slices of the 30 jobs below 2 characters,
written by `omega u chunks 56 2 <root> 8 100`. Build it with
`LEAN_NUM_THREADS=N lake build Chaitin.U.Chunks.D56`; see `Chaitin.U.Chunked`.
Deprecated, like the rest of the machine `U`; not to be extended. -/

set_option maxRecDepth 100000

namespace Chaitin.U.Chunks

chunked_bounds omega_bounds_56 : 100 2 56 [
  D56.C000.chunk,
  D56.C001.chunk,
  D56.C002.chunk,
  D56.C003.chunk,
  D56.C004.chunk,
  D56.C005.chunk,
  D56.C006.chunk,
  D56.C007.chunk]

end Chaitin.U.Chunks
