import Chaitin.Computability.ChaitinBound
import Chaitin.U.Random.Computable

/-!
# Chaitin's lower bound for `U`

`chaitin` is `UniversalMachine.chaitin` (`Chaitin.Computability.ChaitinBound`) for `U`.
-/

namespace Chaitin.U.Random

open Chaitin Chaitin.Universal Chaitin.Random Chaitin.U.Universal

/-- **Chaitin's theorem.** The first `n` bits of `Ω` have prefix complexity at least `n − c`:
`Ω` is incompressible. -/
theorem chaitin : ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K Uf (Encodable.encode (Ωpre n)) + c :=
  U_universal.chaitin

end Chaitin.U.Random
