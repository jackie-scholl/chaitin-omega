import Chaitin.U2.TableProfile

/-!
# Tests of `omega u2-table-profile`

That the wrapped parts of `profParts` give the value of `Cell.val`, and that they record the
tables the walk builds: on the cell `8091c2c3c` of the store of `u2Partition 1000 60 60 0 32` at
depth 60, its records (source, whether there is a table, nodes, whether the check passed, the
sweeps of each bound) are pinned, as the profiler gave them: they are measurements, not values a
proof states. Times are not pinned.
-/

namespace Chaitin.U2.TableProfileTests

open Chaitin.U2 Chaitin.U2.TableProfile

/-- The value check and the records of the cell `key` at depth `R`, without times. -/
def profileText (key : String) (R : Nat) : IO Unit := do
  let some c := Cell.ofKey? key | IO.println "not a key"
  let st : Settings := ⟨R, R, 0, 1000⟩
  let some (v, ts, _) ← profileCell c st | IO.println "no job"
  IO.println s!"{key} R {R}: the value of Cell.val {v == c.val st}, {ts.size} records"
  for s in ts do
    IO.println s!"  {s.src.name} table {s.table} nodes {s.nodes} ok {s.ok} lo {s.loSweeps} {s.loDone} hi {s.hiSweeps} {s.hiOk}"

/--
info: 8091c2c3c R 60: the value of Cell.val true, 3 records
  text table false nodes 0 ok false lo 0 false hi 0 false
  text table false nodes 0 ok false lo 0 false hi 0 false
  build table true nodes 15 ok true lo 2 true hi 1 true
-/
#guard_msgs in
#eval profileText "8091c2c3c" 60

end Chaitin.U2.TableProfileTests
