import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Basic.ENNReal.Real
import Chaitin.Computability.Words

/-!
# Binary expansions

The binary expansion of `x ∈ [0, 1)` in `ℝ≥0∞`, read off with floors: `binPre x n` is the
`n`-bit word whose value is `binA x n = ⌊2ⁿ x⌋`, and `binBit x n` is its last bit. This is the
expansion that ends in zeros when `x` is dyadic, so no case split on dyadic numbers is needed:
`val (binPre x n) ≤ 2ⁿ x < val (binPre x n) + 1` holds for every `n` (`val_binPre`, `binA_le`,
`lt_binA`).
-/

open scoped ENNReal

namespace Chaitin

variable (x : ℝ≥0∞)

/-- `⌊2ⁿ x⌋`. -/
noncomputable def binA (n : ℕ) : ℕ := ⌊x.toReal * 2 ^ n⌋₊

/-- Bit `n` of `x` (bit `0` is the coefficient of `1/2`). -/
noncomputable def binBit (n : ℕ) : Bool := decide (binA x (n + 1) % 2 = 1)

/-- The first `n` bits of `x`. -/
noncomputable def binPre (n : ℕ) : List Bool := prefixOf (binBit x) n

@[simp] theorem length_binPre (n : ℕ) : (binPre x n).length = n := length_prefixOf _ _

theorem binA_succ (n : ℕ) : binA x (n + 1) = 2 * binA x n + (binBit x n).toNat := by
  have hdiv : binA x n = binA x (n + 1) / 2 := by
    rw [binA, binA, ← Nat.floor_div_natCast]
    congr 1
    push_cast; ring
  have hb : (binBit x n).toNat = binA x (n + 1) % 2 := by
    unfold binBit
    rcases Nat.mod_two_eq_zero_or_one (binA x (n + 1)) with h | h <;> simp [h]
  rw [hb, hdiv]; omega

variable {x}

theorem val_binPre (hx : x < 1) (n : ℕ) : val (binPre x n) = binA x n := by
  have hR : x.toReal < 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hx
  induction n with
  | zero => simpa [val, binPre, prefixOf, binA] using (Nat.floor_eq_zero.2 hR).symm
  | succ n ih =>
    rw [binPre, prefixOf_succ, val_append_singleton, ← binPre, ih, binA_succ]

theorem ofReal_toReal_mul (hx : x ≠ ⊤) (n : ℕ) :
    ENNReal.ofReal (x.toReal * 2 ^ n) = x * 2 ^ n := by
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
  norm_num

/-- `⌊2ⁿ x⌋ ≤ 2ⁿ x`. -/
theorem binA_le (hx : x ≠ ⊤) (n : ℕ) : (binA x n : ℝ≥0∞) ≤ x * 2 ^ n := by
  rw [← ofReal_toReal_mul hx, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity [ENNReal.toReal_nonneg (a := x)]))

/-- `2ⁿ x < ⌊2ⁿ x⌋ + 1`. -/
theorem lt_binA (hx : x ≠ ⊤) (n : ℕ) : x * 2 ^ n < binA x n + 1 := by
  rw [← ofReal_toReal_mul hx]
  have := Nat.lt_floor_add_one (x.toReal * 2 ^ n)
  have h1 : ((binA x n : ℝ≥0∞) + 1) = ENNReal.ofReal ((binA x n : ℝ) + 1) := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one]; simp
  rw [h1]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 this

theorem binA_one (n : ℕ) : binA 1 n = 2 ^ n := by
  rw [binA, ENNReal.toReal_one, one_mul]
  exact_mod_cast Nat.floor_natCast (2 ^ n)

end Chaitin
