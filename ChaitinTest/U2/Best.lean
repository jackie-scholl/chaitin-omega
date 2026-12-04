import Chaitin.U2.BestSound

/-!
# Tests of the combined explorer's tallies

`u2Bounds` with thresholds gives the bounds that `Ω_U2_bounds_48_jobs` (in
`Certificates.BestExamples`) proves from 5 jobs. The cached default gives the tally of
`exploreTextQ`, which keeps no graph and shares nothing among siblings; without the bound inside
`=` it gives that of `exploreText` with `potLo`.
-/

namespace Chaitin.U2.BestTests

open Chaitin.U2

example : u2Bounds 1000 48 (2 ^ 34) (2 ^ 28) = (17663714720250, 17663714720442) := by
  native_decide

example : u2Tally 1000 36 (2 ^ 30) (2 ^ 28) =
    exploreTextQ ((u2Parts 36).withX (dbAt 36)) 1000 slTable (dbAt 36) eqDefault (2 ^ 30)
      (2 ^ 28) 36 ([], qOf (dbAt 36) []) PState.init := by native_decide

example : exploreTextS (u2Parts 36) 1000 slTable (dbAt 36) { eqDefault with depth := 0 } (2 ^ 30)
      (2 ^ 28) 36 ([], qOf (dbAt 36) []) (xOf true (dbAt 36) [])
      (Thunk.mk fun _ => eqGraph (dbAt 36) []) PState.init =
    u2TallyWith ((u2Parts 36).withX (dbAt 36)) 1000 36 (2 ^ 30) (2 ^ 28) := by native_decide

end Chaitin.U2.BestTests
