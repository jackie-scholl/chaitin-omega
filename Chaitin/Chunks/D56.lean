import Chaitin.CharStep
import Chaitin.Chunks.D56.C000
import Chaitin.Chunks.D56.C001
import Chaitin.Chunks.D56.C002
import Chaitin.Chunks.D56.C003
import Chaitin.Chunks.D56.C004
import Chaitin.Chunks.D56.C005
import Chaitin.Chunks.D56.C006
import Chaitin.Chunks.D56.C007

/-! The 56-bit certificate from 8 slices of the 30 jobs below 2 characters,
written by `omega chunks 56 2 <root> 8 100`. Build it with
`LEAN_NUM_THREADS=N lake build Chaitin.Chunks.D56`; see `Chaitin.Chunked`. -/

set_option maxRecDepth 100000

namespace Chaitin.Chunks

chunked_bounds omega_bounds_56 : 100 2 56 [
  D56.C000.chunk,
  D56.C001.chunk,
  D56.C002.chunk,
  D56.C003.chunk,
  D56.C004.chunk,
  D56.C005.chunk,
  D56.C006.chunk,
  D56.C007.chunk]

end Chaitin.Chunks
