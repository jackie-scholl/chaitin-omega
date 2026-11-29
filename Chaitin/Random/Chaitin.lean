import Chaitin.Computability.ChaitinBound
import Chaitin.Random.Computable

/-!
# Chaitin's lower bound for `U`

`chaitin` is `UniversalMachine.chaitin` (`Chaitin.Computability.ChaitinBound`) for `U`.
-/

namespace Chaitin.Random

open Chaitin Chaitin.Universal

/-- **Chaitin's theorem.** The first `n` bits of `Ω` have prefix complexity at least `n − c`:
`Ω` is incompressible. -/
theorem chaitin : ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K Uf (Encodable.encode (Ωpre n)) + c :=
  U_universal.chaitin

end Chaitin.Random
