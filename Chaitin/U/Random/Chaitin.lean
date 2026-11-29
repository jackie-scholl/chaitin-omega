import Chaitin.Computability.ChaitinBound
import Chaitin.U.Random.Computable

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# Chaitin's lower bound for `U`

`chaitin` is `UniversalMachine.chaitin` (`Chaitin.Computability.ChaitinBound`) for `U`.
-/

namespace Chaitin.U.Random

open Chaitin Chaitin.Universal Chaitin.Random Chaitin.U.Universal

/-- **Chaitin's theorem.** The first `n` bits of `Ω` have prefix complexity at least `n − c`:
`Ω` is incompressible. -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
theorem chaitin : ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K Uf (Encodable.encode (Ωpre n)) + c :=
  U_universal.chaitin

end Chaitin.U.Random
