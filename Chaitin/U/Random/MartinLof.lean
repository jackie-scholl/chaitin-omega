import Chaitin.Computability.MartinLof
import Chaitin.U.Random.Chaitin
import Chaitin.U.Random.KraftChaitin

/-!
# `Ω` is Martin-Löf random

`mlRandom_of_K` is `UniversalMachine.mlRandom_of_K` (`Chaitin.Computability.MartinLof`) for
`U`, and with Chaitin's bound `chaitin` it gives `omega_mlRandom`.
-/

open scoped ENNReal

namespace Chaitin.U.Random

open Chaitin Chaitin.Universal Chaitin.Random Chaitin.U.Universal

/-- **Schnorr's direction of Levin–Schnorr.** A sequence whose prefixes are incompressible is
Martin-Löf random. -/
theorem mlRandom_of_K {x : ℕ → Bool}
    (hx : ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K Uf (Encodable.encode (prefixOf x n)) + c) :
    MLRandom x :=
  U_universal.mlRandom_of_K hx

/-- **`Ω` is Martin-Löf random.** -/
theorem omega_mlRandom : MLRandom Ωbit := mlRandom_of_K chaitin

end Chaitin.U.Random
