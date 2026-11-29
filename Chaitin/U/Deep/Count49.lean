import Chaitin.U.Count

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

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
