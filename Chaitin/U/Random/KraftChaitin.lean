import Chaitin.Computability.KraftChaitin
import Chaitin.U.Random.Computable

/-!
# Kraft–Chaitin for `U`

`kraft_chaitin` is `UniversalMachine.kraft_chaitin` (`Chaitin.Computability.KraftChaitin`) for
`U`.
-/

open scoped ENNReal

namespace Chaitin.U.Random

open Chaitin Chaitin.Universal Chaitin.Random Chaitin.U.Universal

/-- **Kraft–Chaitin**: primitive recursive requests of total weight at most `1` are met by `U`
up to a constant. -/
theorem kraft_chaitin {req : ℕ → Option (ℕ × ℕ)} (hreq : Primrec req)
    (hW : ∑' i, (req i).elim 0 (fun p => (2⁻¹ : ℝ≥0∞) ^ p.1) ≤ 1) :
    ∃ c : ℕ, ∀ i d y, req i = some (d, y) → K Uf y ≤ (d + c : ℕ) :=
  U_universal.kraft_chaitin hreq hW

end Chaitin.U.Random
