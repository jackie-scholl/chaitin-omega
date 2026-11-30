module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.ENNReal.Real
public import Chaitin.Computability.Words

/-!
# Binary expansions

The binary expansion of `x ∈ [0, 1)` in `ℝ≥0∞`, read off with floors: `binPrefix x n` is the
`n`-bit word whose value is `binFloor x n = ⌊2ⁿ x⌋`, and `binBit x n` is its last bit. This is
the expansion that ends in zeros when `x` is dyadic, so no case split on dyadic numbers is
needed: `bitsVal (binPrefix x n) ≤ 2ⁿ x < bitsVal (binPrefix x n) + 1` holds for every `n`
(`bitsVal_binPrefix`, `binFloor_le`, `lt_binFloor`). Bounds on `x` whose endpoints agree on
their first `k` bits fix the first `k` bits of `x` (`binPrefix_of_bounds`).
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

/-! ## Fixed bits from bounds

If `lo / 2^r ≤ x ≤ hi / 2^r` and the first `k` of the `r` bits of `lo` and of `hi` agree
(`lo / 2^(r-k) = hi / 2^(r-k) = N`), then the first `k` bits of `x` are the `k`-bit numeral of
`N`. The upper endpoint is safe: `hi / 2^(r-k) = N` gives `hi < (N + 1) · 2^(r-k)`, so
`2^k x < N + 1` even when `x = hi / 2^r`. -/

theorem bitsVal_binPrefix_le (hx : x < 1) (n : ℕ) :
    (bitsVal (binPrefix x n) : ℝ≥0∞) ≤ x * 2 ^ n :=
  bitsVal_binPrefix hx n ▸ binFloor_le (ne_top_of_lt hx) n

theorem lt_bitsVal_binPrefix (hx : x < 1) (n : ℕ) : x * 2 ^ n < bitsVal (binPrefix x n) + 1 :=
  bitsVal_binPrefix hx n ▸ lt_binFloor (ne_top_of_lt hx) n

theorem bitsVal_binPrefix_of_bounds (hx : x < 1) {r k lo hi N : ℕ} (hk : k ≤ r)
    (h : (lo : ℝ≥0∞) / 2 ^ r ≤ x ∧ x ≤ hi / 2 ^ r)
    (hlo : lo / 2 ^ (r - k) = N) (hhi : hi / 2 ^ (r - k) = N) : bitsVal (binPrefix x k) = N := by
  have hD : 0 < 2 ^ (r - k) := Nat.pow_pos (by decide)
  have hNlo : N * 2 ^ (r - k) ≤ lo := hlo ▸ Nat.div_mul_le_self lo _
  have hhiN : hi < (N + 1) * 2 ^ (r - k) := by
    rw [← hhi, Nat.mul_comm]; exact Nat.lt_mul_div_succ hi hD
  have h2r : (2 : ℝ≥0∞) ^ r ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2r' : (2 : ℝ≥0∞) ^ r ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hA : (lo : ℝ≥0∞) ≤ x * 2 ^ r := (ENNReal.div_le_iff h2r h2r').1 h.1
  have hB : x * 2 ^ r ≤ hi := (ENNReal.le_div_iff_mul_le (Or.inl h2r) (Or.inl h2r')).1 h.2
  have hsplit : x * 2 ^ r = x * 2 ^ k * (2 ^ (r - k) : ℕ) := by
    rw [mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.add_sub_cancel' hk]
  have hDne : ((2 ^ (r - k) : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hD.ne'
  have hDtop : ((2 ^ (r - k) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h1 : N < bitsVal (binPrefix x k) + 1 := by
    have : ((N * 2 ^ (r - k) : ℕ) : ℝ≥0∞) <
        ((bitsVal (binPrefix x k) + 1) * 2 ^ (r - k) : ℕ) := by
      calc ((N * 2 ^ (r - k) : ℕ) : ℝ≥0∞) ≤ lo := by exact_mod_cast hNlo
        _ ≤ x * 2 ^ k * (2 ^ (r - k) : ℕ) := hsplit ▸ hA
        _ < ((bitsVal (binPrefix x k) : ℝ≥0∞) + 1) * (2 ^ (r - k) : ℕ) :=
          (ENNReal.mul_lt_mul_iff_left hDne hDtop).2 (lt_bitsVal_binPrefix hx k)
        _ = _ := by push_cast; rfl
    exact Nat.lt_of_mul_lt_mul_right (Nat.cast_lt.1 this)
  have h2 : bitsVal (binPrefix x k) < N + 1 := by
    have : ((bitsVal (binPrefix x k) * 2 ^ (r - k) : ℕ) : ℝ≥0∞) <
        ((N + 1) * 2 ^ (r - k) : ℕ) := by
      calc ((bitsVal (binPrefix x k) * 2 ^ (r - k) : ℕ) : ℝ≥0∞)
          = (bitsVal (binPrefix x k) : ℝ≥0∞) * (2 ^ (r - k) : ℕ) := by push_cast; rfl
        _ ≤ x * 2 ^ k * (2 ^ (r - k) : ℕ) := by gcongr; exact bitsVal_binPrefix_le hx k
        _ ≤ hi := hsplit ▸ hB
        _ < _ := by exact_mod_cast hhiN
    exact Nat.lt_of_mul_lt_mul_right (Nat.cast_lt.1 this)
  omega

/-- The first `k` bits of `x` from bounds whose endpoints agree on their first `k` bits. -/
theorem binPrefix_of_bounds (hx : x < 1) {r k lo hi N : ℕ} (hk : k ≤ r)
    (h : (lo : ℝ≥0∞) / 2 ^ r ≤ x ∧ x ≤ hi / 2 ^ r)
    (hlo : lo / 2 ^ (r - k) = N) (hhi : hi / 2 ^ (r - k) = N) : binPrefix x k = numeral k N := by
  have hv := bitsVal_binPrefix_of_bounds hx hk h hlo hhi
  have hlen : (binPrefix x k).length = k := length_binPrefix _ _
  refine bitsVal_inj (by rw [hlen, length_numeral]) ?_
  have hlt := bitsVal_lt (binPrefix x k)
  rw [hlen, hv] at hlt
  rw [bitsVal_numeral, hv, Nat.mod_eq_of_lt hlt]

end Chaitin
