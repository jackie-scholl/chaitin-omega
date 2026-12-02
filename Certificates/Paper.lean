import Chaitin.U2.CountSound
import Chaitin.U2.Paper
import Certificates.Examples

/-!
# Table 2 and the partial sums of §6 of Calude & Dinneen (2007), up to 61 bits

`halts_counts_61` proves that the number of halting words of each length up to 61 bits is the
count of Table 2 (`u2Paper`), and `paper_partial_sums` that each line of §6 (`paperLines`), read
as a binary fraction, is the sum of `2^{-|w|}` over the halting words of at most `k` bits. Both
rest on one `native_decide` evaluation of `countU2 61 10000` (`countU2_61`), by `countU2_halts`.

`paper_upper_bound` proves the upper bound `Ω^85_U2(ub)` that ends §6 (`paperUpper`), from
`Ω_U2_bounds_56`, whose upper bound is below it. The paper's lower bound `Ω^84_U2(lb)`
(`paperLower`) is above the lower bound of `Ω_U2_bounds_56`, so it is not proved here.
-/

open scoped ENNReal

namespace Chaitin.U2

/-- `countU2` leaves no run undecided up to 61 bits and finds Table 2's counts. -/
theorem countU2_61 : (countU2 61 10000).unknown.all (· == 0) = true ∧
    (countU2 61 10000).halts.toList = u2Paper.toList.take 62 := by
  native_decide

/-- **Table 2 up to 61 bits**: the number of halting words of each length `L ≤ 61` is the count
that Table 2 gives. -/
theorem halts_counts_61 {L : ℕ} (hL : L ≤ 61) :
    {w : Word | w.length = L ∧ Halts w}.ncard = u2Paper.getD L 0 := by
  have h := countU2_61.2
  rw [countU2_halts countU2_61.1] at h
  have h' := congrArg (·.getD L 0) h
  have hL' : L < 62 := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hL',
    Option.map_some, Option.getD_some, List.getElem?_take, hL', ↓reduceIte] at h'
  rw [h', Array.getD_eq_getD_getElem?, ← Array.getElem?_toList]

/-- The lines of §6 against Table 2's counts. -/
theorem paperLines_check : ∀ k < 62,
    (paperLine k).length = k ∧ (paperLine k).all (fun c => c = '0' || c = '1') ∧
      binValue (paperLine k) = ∑ L ∈ Finset.range (k + 1), (u2Paper.getD L 0 : ℚ) / 2 ^ L := by
  decide +kernel

/-- **The partial sums of §6**: line `k` of §6, for every `k ≤ 61`, has `k` binary digits and is
`Ω^k_U2`, the sum over the halting words `w` of at most `k` bits of `2^{-|w|}`. -/
theorem paper_partial_sums {k : ℕ} (hk : k ≤ 61) :
    (paperLine k).length = k ∧ (paperLine k).all (fun c => c = '0' || c = '1') ∧
      binValue (paperLine k) =
        ∑ L ∈ Finset.range (k + 1), ({w : Word | w.length = L ∧ Halts w}.ncard : ℚ) / 2 ^ L := by
  obtain ⟨h1, h2, h3⟩ := paperLines_check k (by omega)
  refine ⟨h1, h2, h3.trans (Finset.sum_congr rfl fun L hL => ?_)⟩
  rw [Finset.mem_range] at hL
  rw [halts_counts_61 (by omega)]

/-- **The upper bound of §6**: `Ω_U2` is at most the paper's `Ω^85_U2(ub)`. -/
theorem paper_upper_bound : Ω_U2.toReal ≤ binValue paperUpper.toList := by
  have hq : binValue paperUpper.toList = 2427682465598577471340664 / 2 ^ 85 := by decide +kernel
  have h : Ω_U2.toReal ≤ ((4521910968410062 : ℝ≥0∞) / 2 ^ 56).toReal :=
    ENNReal.toReal_mono (ENNReal.div_ne_top (by simp) (by simp)) Ω_U2_bounds_56.2
  refine h.trans ?_
  rw [hq, ENNReal.toReal_div]
  norm_num

/--
info: 'Chaitin.U2.halts_counts_61' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 countU2_61._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms halts_counts_61

/--
info: 'Chaitin.U2.paper_partial_sums' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 countU2_61._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms paper_partial_sums

/--
info: 'Chaitin.U2.paper_upper_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Ω_U2_bounds_56._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms paper_upper_bound

end Chaitin.U2
