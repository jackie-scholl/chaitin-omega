import Chaitin.U2.HaltFrac

/-!
# Tests of `omega u2-hfrac`

A smoke test: the output of `u2-hfrac 7 4`, pinned.
-/

namespace Chaitin.U2.HaltFracTests

open Chaitin.U2.HaltFrac

/--
info: u2-hfrac L 7 extra 4: per text length n (symbols), complete texts, their mass 2^-4n·count, halting mass / text mass lo..hi
    1          1  1.000..1.000   cumulative text mass 0.062500, halting in [0.062500, 0.062500]
    2          0  -..-   cumulative text mass 0.062500, halting in [0.062500, 0.062500]
    3          1  1.000..1.000   cumulative text mass 0.062744, halting in [0.062744, 0.062744]
    4          0  -..-   cumulative text mass 0.062744, halting in [0.062744, 0.062744]
    5         10  1.000..1.000   cumulative text mass 0.062754, halting in [0.062754, 0.062754]
    6          4  1.000..1.000   cumulative text mass 0.062754, halting in [0.062754, 0.062754]
    7         58  0.879..0.879   cumulative text mass 0.062754, halting in [0.062754, 0.062754]
-/
#guard_msgs in
#eval u2HaltFrac 7 4

end Chaitin.U2.HaltFracTests
