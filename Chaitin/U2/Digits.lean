import Chaitin.U2.Omega
import Chaitin.Computability.KraftChaitin
import Chaitin.Computability.Binary

/-!
# Fixed bits of Ω_U2

`Ω2bit` is the binary expansion of `Ω_U2` and `Ω2pre n` its first `n` bits.
`Ω2pre_of_bounds`: if `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r` and the first `k` of the `r` bits of `lo`
and of `hi` agree (`lo / 2^(r-k) = hi / 2^(r-k) = N`), then the first `k` bits of Ω_U2 are the
`k`-bit numeral of `N`. The upper endpoint is safe: `hi / 2^(r-k) = N` gives
`hi < (N + 1) · 2^(r-k)`, so `2^k Ω_U2 < N + 1` even when `Ω_U2 = hi / 2^r`.
-/

open scoped ENNReal

namespace Chaitin.U2

open Chaitin.Random

/-! ## The binary expansion of `Ω_U2` -/

/-- Bit `n` of `Ω_U2` (bit `0` is the coefficient of `1/2`). -/
noncomputable def Ω2bit (n : ℕ) : Bool := binBit Ω_U2 n

/-- The first `n` bits of `Ω_U2`. -/
noncomputable def Ω2pre (n : ℕ) : Word := binPre Ω_U2 n

theorem bitsVal_Ω2pre_le (n : ℕ) : (bitsVal (Ω2pre n) : ℝ≥0∞) ≤ Ω_U2 * 2 ^ n :=
  bitsVal_binPre omega2_lt_one n ▸ binFloor_le (ne_top_of_lt omega2_lt_one) n

theorem lt_bitsVal_Ω2pre (n : ℕ) : Ω_U2 * 2 ^ n < bitsVal (Ω2pre n) + 1 :=
  bitsVal_binPre omega2_lt_one n ▸ lt_binFloor (ne_top_of_lt omega2_lt_one) n

theorem bitsVal_Ω2pre_of_bounds {r k lo hi N : ℕ} (hk : k ≤ r)
    (h : (lo : ℝ≥0∞) / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ hi / 2 ^ r)
    (hlo : lo / 2 ^ (r - k) = N) (hhi : hi / 2 ^ (r - k) = N) : bitsVal (Ω2pre k) = N := by
  have hD : 0 < 2 ^ (r - k) := Nat.pow_pos (by decide)
  have hNlo : N * 2 ^ (r - k) ≤ lo := hlo ▸ Nat.div_mul_le_self lo _
  have hhiN : hi < (N + 1) * 2 ^ (r - k) := by
    rw [← hhi, Nat.mul_comm]; exact Nat.lt_mul_div_succ hi hD
  have h2r : (2 : ℝ≥0∞) ^ r ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2r' : (2 : ℝ≥0∞) ^ r ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hA : (lo : ℝ≥0∞) ≤ Ω_U2 * 2 ^ r := (ENNReal.div_le_iff h2r h2r').1 h.1
  have hB : Ω_U2 * 2 ^ r ≤ hi := (ENNReal.le_div_iff_mul_le (Or.inl h2r) (Or.inl h2r')).1 h.2
  have hsplit : Ω_U2 * 2 ^ r = Ω_U2 * 2 ^ k * (2 ^ (r - k) : ℕ) := by
    rw [mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.add_sub_cancel' hk]
  have hDne : ((2 ^ (r - k) : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hD.ne'
  have hDtop : ((2 ^ (r - k) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h1 : N < bitsVal (Ω2pre k) + 1 := by
    have : ((N * 2 ^ (r - k) : ℕ) : ℝ≥0∞) < ((bitsVal (Ω2pre k) + 1) * 2 ^ (r - k) : ℕ) := by
      calc ((N * 2 ^ (r - k) : ℕ) : ℝ≥0∞) ≤ lo := by exact_mod_cast hNlo
        _ ≤ Ω_U2 * 2 ^ k * (2 ^ (r - k) : ℕ) := hsplit ▸ hA
        _ < ((bitsVal (Ω2pre k) : ℝ≥0∞) + 1) * (2 ^ (r - k) : ℕ) :=
          (ENNReal.mul_lt_mul_iff_left hDne hDtop).2 (lt_bitsVal_Ω2pre k)
        _ = _ := by push_cast; rfl
    exact Nat.lt_of_mul_lt_mul_right (Nat.cast_lt.1 this)
  have h2 : bitsVal (Ω2pre k) < N + 1 := by
    have : ((bitsVal (Ω2pre k) * 2 ^ (r - k) : ℕ) : ℝ≥0∞) < ((N + 1) * 2 ^ (r - k) : ℕ) := by
      calc ((bitsVal (Ω2pre k) * 2 ^ (r - k) : ℕ) : ℝ≥0∞)
          = (bitsVal (Ω2pre k) : ℝ≥0∞) * (2 ^ (r - k) : ℕ) := by push_cast; rfl
        _ ≤ Ω_U2 * 2 ^ k * (2 ^ (r - k) : ℕ) := by gcongr; exact bitsVal_Ω2pre_le k
        _ ≤ hi := hsplit ▸ hB
        _ < _ := by exact_mod_cast hhiN
    exact Nat.lt_of_mul_lt_mul_right (Nat.cast_lt.1 this)
  omega

/-- The first `k` bits of Ω_U2 from bounds whose endpoints agree on their first `k` bits. -/
theorem Ω2pre_of_bounds {r k lo hi N : ℕ} (hk : k ≤ r)
    (h : (lo : ℝ≥0∞) / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ hi / 2 ^ r)
    (hlo : lo / 2 ^ (r - k) = N) (hhi : hi / 2 ^ (r - k) = N) : Ω2pre k = numeral k N := by
  have hv := bitsVal_Ω2pre_of_bounds hk h hlo hhi
  have hlen : (Ω2pre k).length = k := length_prefixOf _ _
  refine bitsVal_inj (by rw [hlen, length_numeral]) ?_
  have hlt := bitsVal_lt (Ω2pre k)
  rw [hlen, hv] at hlt
  rw [bitsVal_numeral, hv, Nat.mod_eq_of_lt hlt]

end Chaitin.U2
