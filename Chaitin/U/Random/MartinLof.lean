import Chaitin.Computability.MartinLof
import Chaitin.U.Random.Chaitin
import Chaitin.U.Random.KraftChaitin

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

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
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
theorem omega_mlRandom : MLRandom Ωbit := mlRandom_of_K chaitin

end Chaitin.U.Random
