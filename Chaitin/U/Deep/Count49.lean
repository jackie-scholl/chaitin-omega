import Chaitin.U.Count

/-!
# Halting counts at 49 bits

In the non-default target `ChaitinUDeep`.

Frozen at 49 bits when the counter decider was added, not hand-checked: the halting count is
unchanged, and the 18 counters such as `(a,1?0%` that the exact-cycle classifier left unknown
are now `dead`.
-/

namespace Chaitin.U

#guard let c := countWords 49 100; c.halts[49]! == 978 && c.unknown.all (· == 0)

end Chaitin.U
