import Chaitin.U2.LitTables
import Chaitin.U2.LitTablesData

/-!
# Tests of the literal tables

The packed tables of `Chaitin.U2.LitTablesData` are the tables that `u2Bounds` builds, pass their
checks, and are what `litTablesSource` writes (`lake env lean` on a file with
`#eval IO.FS.writeFile "Chaitin/U2/LitTablesData.lean" Chaitin.U2.litTablesSource` rewrites
it). With them, `u2BoundsLit` with the relational check gives the bounds of `u2Bounds` at depth
28, where the look-ahead inside `=` and `sureCheck` of `u2Bounds` change nothing, and
`u2BoundsKernel` the plain explorer's lower bound (`Ω_U2_bounds_plain_28`) with an upper bound
that is that of `u2Bounds`.
-/

namespace Chaitin.U2

#guard unpack potTablePacked == (mkPotTable potRounds).T
#guard unpack slTablePacked == slTable
#guard pack (unpack potTablePacked) == potTablePacked
#guard okPacked potTablePacked
#guard slOk (unpack slTablePacked)
#guard slOk slTable
#guard (litTablesSource.splitOn (hexLit potTablePacked)).length == 2
#guard (litTablesSource.splitOn (hexLit slTablePacked)).length == 2

#guard u2BoundsLit true potTablePacked slTablePacked 1000 28 0 0 == u2Bounds 1000 28 0 0
#guard u2BoundsKernel potTablePacked 1000 28 0 0 == (16845386, 16845432)

-- Not a super-solution: `0` everywhere, below the full weight after `%`.
#guard !okPacked 0
-- Not a sub-solution: `potD` everywhere, more than the children of the empty text sum to.
#guard !slOk (Array.replicate keyCount potD)

end Chaitin.U2
