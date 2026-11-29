import Chaitin.U2.Explore

/-! Helpers shared by the test modules. -/

namespace Chaitin.U2.Tests

open Chaitin.U2

/-- The parser state after the text `s`, or the initial state if `s` does not parse. -/
def stateOf (s : String) : PState := ((parse (Text.ofString s).toBits).map (·.ps)).getD PState.init

/-- The dead check that never proves anything dead. -/
def noDead : DeadCheck := fun _ _ _ => false

end Chaitin.U2.Tests
