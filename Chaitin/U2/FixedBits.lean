module

public import Chaitin.Cli
public import Chaitin.U2.Digits
public import Chaitin.U2.BestSound

/-!
# The fixed bits that `omega` prints

`omega` prints the bits that bounds `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r` fix as `Chaitin.Cli.fixedBits r lo
hi`, the first `Chaitin.Cli.sharedBits r lo hi` bits of `lo / 2^r`. `bitString_binPrefix_Ω_U2`
proves that they are the first bits of `Ω_U2`, and `bitString_binPrefix_Ω_U2_jobs` that this holds
for the output of the proved bounds function `u2JobsFrom`, whose run `omega u2-run` prints.
-/

@[expose] public section

open scoped ENNReal
open Chaitin.Cli

namespace Chaitin.U2

theorem binString_two_pow (lo : ℕ) {r k : ℕ} (hk : k ≤ r) :
    binString lo (2 ^ r) k = bitString (numeral k (lo / 2 ^ (r - k))) := by
  unfold binString bitString numeral
  congr 1
  rw [List.map_map]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  have hd : lo * 2 ^ (i + 1) / 2 ^ r = lo / 2 ^ (r - k) / 2 ^ (k - 1 - i) := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, show r - k + (k - 1 - i) = r - (i + 1) by omega,
      show 2 ^ r = 2 ^ (r - (i + 1)) * 2 ^ (i + 1) by rw [← pow_add]; congr 1; omega,
      Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
  simp [List.getElem_reverse, hd]

/-- Bounds fix the first `sharedBits r lo hi` bits of `Ω_U2`: those of `lo`. -/
theorem binPrefix_Ω_U2_sharedBits {r lo hi : ℕ}
    (h : (lo : ℝ≥0∞) / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ hi / 2 ^ r) :
    binPrefix Ω_U2 (sharedBits r lo hi) =
      numeral (sharedBits r lo hi) (lo / 2 ^ (r - sharedBits r lo hi)) := by
  rcases sharedBits_spec r lo hi with h0 | h0
  · rw [h0]; rfl
  · exact binPrefix_Ω_U2_of_bounds (sharedBits_le r lo hi) h rfl h0.symm

/-- The bits that `omega` prints as fixed by bounds are the first bits of `Ω_U2`. -/
theorem bitString_binPrefix_Ω_U2 {r lo hi : ℕ}
    (h : (lo : ℝ≥0∞) / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ hi / 2 ^ r) :
    bitString (binPrefix Ω_U2 (sharedBits r lo hi)) = fixedBits r lo hi := by
  rw [binPrefix_Ω_U2_sharedBits h, fixedBits, binString_two_pow lo (sharedBits_le r lo hi)]

/-- The bits that `omega u2-run` prints as fixed by the output of `u2JobsFrom` are the first bits
of `Ω_U2`. -/
theorem bitString_binPrefix_Ω_U2_jobs {fuel E Ed R : ℕ} {splits : List (List ℕ)} {t : Weights}
    (h : u2JobsFrom fuel E Ed R splits 0 = t) :
    bitString (binPrefix Ω_U2 (sharedBits R (t.lo potD) (t.hi potD))) =
      fixedBits R (t.lo potD) (t.hi potD) :=
  bitString_binPrefix_Ω_U2 (Ω_U2_bounds_jobs h rfl rfl)

end Chaitin.U2
