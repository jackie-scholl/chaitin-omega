import Chaitin.U2.Frontier

/-!
# Tests of `u2RunValue` and `u2SliceValue`

`u2RunValue_eq` proves the weights of the parallel run equal to `u2JobsFrom … 0`; here the
compiled code agrees too, at 24 bits with the uniform frontier `refineUniform 24 4096 []`, and
at 20 bits split by hand.
-/

namespace Chaitin.U2.ParRunTests

open Chaitin.U2

#guard
  let splits := refineUniform 24 4096 []
  (u2RunValue 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 splits).weights ==
    u2JobsFrom 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 splits 0

#guard (u2RunValue 1000 0 0 20 [[], [12], [12, 0]]).weights ==
  u2JobsFrom 1000 0 0 20 [[], [12], [12, 0]] 0

/- A slice values its jobs as `u2ChunkSum` does, and a cut adds up to `u2JobsFrom`. -/
#guard
  let splits := refineUniform 24 4096 []
  (u2SliceValue 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 splits 5 20).weights ==
    u2ChunkSum 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 splits 5 20

#guard Tiles [(0, 2), (2, 3)] 0 5 && !Tiles [(0, 2), (3, 2)] 0 5 && !Tiles [(0, 2)] 0 5
-- A cut must end at the last job: one that covers more jobs than there are does not cut them.
#guard !Tiles [(0, 2), (2, 4)] 0 5 && !Tiles [(0, 6)] 0 5 && Tiles [] 0 0

/- And both give the bounds of the whole tally. -/
#guard
  let w := u2JobsFrom 1000 (u2Thresh 24 24) (u2Thresh 24 0) 24 (refineUniform 24 4096 []) 0
  (w.lo potD, w.hi potD) == u2Bounds 1000 24 (u2Thresh 24 24) (u2Thresh 24 0)

end Chaitin.U2.ParRunTests
