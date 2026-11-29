import Mathlib.Data.ENat.Lattice
import Mathlib.Data.PFun

/-!
# Outputs and prefix complexity

A machine's output is read from a register with `outDec`, which decodes the stack `outVal m`
(`Chaitin.Computability.PartrecTM2`) back to `m`. `K V y` is the prefix complexity of `y` for a
machine `V : List Bool →. ℕ`.
-/

namespace Chaitin.Universal

/-! ## Reading the output -/

/-- The value `outVal` encodes: read base-128 digits, lowest first, as binary digits (`4` is
`1`, `3` is `0`) up to the first other digit. Every number decodes to something. -/
def outDec (y : ℕ) : ℕ :=
  if y % 128 = 3 ∨ y % 128 = 4 then 2 * outDec (y / 128) + (y % 128 - 3) else 0
decreasing_by omega

theorem outDec_eq (y : ℕ) :
    outDec y = if y % 128 = 3 ∨ y % 128 = 4 then 2 * outDec (y / 128) + (y % 128 - 3) else 0 := by
  rw [outDec]

theorem outDec_le (y : ℕ) : outDec y ≤ y := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rw [outDec_eq]
    split
    · have := ih (y / 128) (by omega)
      omega
    · omega

/-! ## Complexity -/

/-- The prefix complexity of `y` for the machine `V`: the length of a shortest `w` with
`V w = y`, and `⊤` when there is none. -/
noncomputable def K (V : List Bool →. ℕ) (y : ℕ) : ℕ∞ :=
  ⨅ (w : List Bool) (_ : y ∈ V w), (w.length : ℕ∞)

end Chaitin.Universal
