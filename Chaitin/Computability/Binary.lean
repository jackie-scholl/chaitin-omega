module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Basic.ENNReal.Real
public import Chaitin.Computability.Words

/-!
# Binary expansions

The binary expansion of `x ∈ [0, 1)` in `ℝ≥0∞`, read off with floors: `binPrefix x n` is the
`n`-bit word whose value is `binFloor x n = ⌊2ⁿ x⌋`, and `binBit x n` is its last bit. This is
the expansion that ends in zeros when `x` is dyadic, so no case split on dyadic numbers is
needed: `bitsVal (binPrefix x n) ≤ 2ⁿ x < bitsVal (binPrefix x n) + 1` holds for every `n`
(`bitsVal_binPrefix`, `binFloor_le`, `lt_binFloor`).
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin

variable (x : ℝ≥0∞)

/-- `⌊2ⁿ x⌋` (`0` at `x = ⊤`). It is the value of the first `n` bits of the binary expansion
of `x` only when `x < 1` (`bitsVal_binPrefix`). -/
noncomputable def binFloor (n : ℕ) : ℕ := ⌊x.toReal * 2 ^ n⌋₊

/-- Bit `n` of `x` (bit `0` is the coefficient of `1/2`). This is the binary expansion of `x`
only when `x < 1`; for `x ≥ 1` the bits are junk values. -/
noncomputable def binBit (n : ℕ) : Bool := decide (binFloor x (n + 1) % 2 = 1)

/-- The first `n` bits of `x`. -/
noncomputable def binPrefix (n : ℕ) : List Bool := prefixOf (binBit x) n

@[simp] theorem length_binPrefix (n : ℕ) : (binPrefix x n).length = n := length_prefixOf _ _

theorem binFloor_succ (n : ℕ) : binFloor x (n + 1) = 2 * binFloor x n + (binBit x n).toNat := by
  have hdiv : binFloor x n = binFloor x (n + 1) / 2 := by
    rw [binFloor, binFloor, ← Nat.floor_div_natCast]
    congr 1
    push_cast; ring
  have hb : (binBit x n).toNat = binFloor x (n + 1) % 2 := by
    unfold binBit
    rcases Nat.mod_two_eq_zero_or_one (binFloor x (n + 1)) with h | h <;> simp [h]
  rw [hb, hdiv]; omega

variable {x}

theorem bitsVal_binPrefix (hx : x < 1) (n : ℕ) : bitsVal (binPrefix x n) = binFloor x n := by
  have hR : x.toReal < 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hx
  induction n with
  | zero => simpa [bitsVal,binPrefix, prefixOf, binFloor] using (Nat.floor_eq_zero.2 hR).symm
  | succ n ih =>
    rw [binPrefix, prefixOf_succ, bitsVal_append_singleton, ← binPrefix, ih, binFloor_succ]

/-- `⌊2ⁿ x⌋ ≤ 2ⁿ x`. -/
theorem binFloor_le (hx : x ≠ ⊤) (n : ℕ) : (binFloor x n : ℝ≥0∞) ≤ x * 2 ^ n := by
  lift x to NNReal using hx
  have : (binFloor x n : ℝ) ≤ x * 2 ^ n := Nat.floor_le (by positivity)
  exact_mod_cast this

/-- `2ⁿ x < ⌊2ⁿ x⌋ + 1`. -/
theorem lt_binFloor (hx : x ≠ ⊤) (n : ℕ) : x * 2 ^ n < binFloor x n + 1 := by
  lift x to NNReal using hx
  have : (x : ℝ) * 2 ^ n < binFloor x n + 1 := Nat.lt_floor_add_one _
  exact_mod_cast this

theorem binFloor_one (n : ℕ) : binFloor 1 n = 2 ^ n := by
  rw [binFloor, ENNReal.toReal_one, one_mul]
  exact_mod_cast Nat.floor_natCast (2 ^ n)

end Chaitin
