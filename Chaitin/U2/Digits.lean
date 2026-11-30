module

public import Chaitin.U2.Omega
public import Chaitin.Computability.KraftChaitin
public import Chaitin.Computability.Binary

/-!
# Fixed bits of Ω_U2

`binBit Ω_U2` is the binary expansion of `Ω_U2` and `binPrefix Ω_U2 n` its first `n` bits.
`binPrefix_Ω_U2_of_bounds`: if `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r` and the first `k` of the `r` bits
of `lo` and of `hi` agree (`lo / 2^(r-k) = hi / 2^(r-k) = N`), then the first `k` bits of Ω_U2
are the `k`-bit numeral of `N`; this is `binPrefix_of_bounds` for `x = Ω_U2 < 1`.
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

/-! ## The binary expansion of `Ω_U2` -/

theorem bitsVal_binPrefix_Ω_U2_le (n : ℕ) : (bitsVal (binPrefix Ω_U2 n) : ℝ≥0∞) ≤ Ω_U2 * 2 ^ n :=
  bitsVal_binPrefix_le Ω_U2_lt_one n

theorem lt_bitsVal_binPrefix_Ω_U2 (n : ℕ) : Ω_U2 * 2 ^ n < bitsVal (binPrefix Ω_U2 n) + 1 :=
  lt_bitsVal_binPrefix Ω_U2_lt_one n

theorem bitsVal_binPrefix_Ω_U2_of_bounds {r k lo hi N : ℕ} (hk : k ≤ r)
    (h : (lo : ℝ≥0∞) / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ hi / 2 ^ r)
    (hlo : lo / 2 ^ (r - k) = N) (hhi : hi / 2 ^ (r - k) = N) : bitsVal (binPrefix Ω_U2 k) = N :=
  bitsVal_binPrefix_of_bounds Ω_U2_lt_one hk h hlo hhi

/-- The first `k` bits of Ω_U2 from bounds whose endpoints agree on their first `k` bits. -/
theorem binPrefix_Ω_U2_of_bounds {r k lo hi N : ℕ} (hk : k ≤ r)
    (h : (lo : ℝ≥0∞) / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ hi / 2 ^ r)
    (hlo : lo / 2 ^ (r - k) = N) (hhi : hi / 2 ^ (r - k) = N) : binPrefix Ω_U2 k = numeral k N :=
  binPrefix_of_bounds Ω_U2_lt_one hk h hlo hhi

end Chaitin.U2
