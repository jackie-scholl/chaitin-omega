import Chaitin.U2.CountCorrect

/-!
# The partial sums `Ω^k_U2` of §6 of Calude & Dinneen (2007)

§6 of C. S. Calude, M. J. Dinneen, *Exact Approximations of Omega Numbers*, CDMTCS Research
Report 293 (December 2006), pages 13–14, prints `Ω^k_U2 = Σ_{‖w‖ ≤ k, U2(w) halts} 2^{-‖w‖}` for
`k = 0, …, 61` as `0.` followed by exactly `k` binary digits. `paperLines` holds those digits as
printed. Since `Ω^k_U2` is a multiple of `2^{-k}` below 1, its `k` digits are exact: there is no
truncation or rounding. `paper_partial_sums` proves that every line, read as a binary fraction,
equals the sum of `ncard / 2^L` over the halting words of each length `L ≤ k`, by
`countU2_halts` at 61 bits.
-/

namespace Chaitin.U2.PaperSumsTests

/-- The digits after `0.` of `Ω^k_U2` for `k = 0, …, 61`, as printed in §6. -/
def paperLines : List String := [
  "",
  "0",
  "00",
  "000",
  "0001",
  "00010",
  "000100",
  "0001000",
  "00010000",
  "000100000",
  "0001000000",
  "00010000000",
  "000100000000",
  "0001000000010",
  "00010000000100",
  "000100000001000",
  "0001000000010000",
  "00010000000100000",
  "000100000001000000",
  "0001000000010000000",
  "00010000000100001000",
  "000100000001000010000",
  "0001000000010000101000",
  "00010000000100001010000",
  "000100000001000010100100",
  "0001000000010000101001000",
  "00010000000100001010010000",
  "000100000001000010100100000",
  "0001000000010000101001001010",
  "00010000000100001010011011100",
  "000100000001000010100110111000",
  "0001000000010000101001110011000",
  "00010000000100001010011101000100",
  "000100000001000010100111010101000",
  "0001000000010000101001110101010000",
  "00010000000100001010011101010100000",
  "000100000001000010100111011000010100",
  "0001000000010000101001110110010000010",
  "00010000000100001010011101101101100101",
  "000100000001000010100111011011011010011",
  "0001000000010000101001110110111101111111",
  "00010000000100001010011101101111110101111",
  "000100000001000010100111011100000001010111",
  "0001000000010000101001110111000000010110111",
  "00010000000100001010011101110000001111001000",
  "000100000001000010100111011100001010101001001",
  "0001000000010000101001110111000010110110001111",
  "00010000000100001010011101110000110111111101011",
  "000100000001000010100111011100001110010111000111",
  "0001000000010000101001110111000011101111001101011",
  "00010000000100001010011101110000111100001101011011",
  "000100000001000010100111011100001111000111010101011",
  "0001000000010000101001110111000011110100000110101110",
  "00010000000100001010011101110000111101010100011100001",
  "000100000001000010100111011100001111100001010011100111",
  "0001000000010000101001110111000011111000100100011011001",
  "00010000000100001010011101110000111110011001000001101101",
  "000100000001000010100111011100001111100110111101010111101",
  "0001000000010000101001110111000011111001111101100101000011",
  "00010000000100001010011101110000111110011111111001010111111",
  "000100000001000010100111011100001111101000001110000001001011",
  "0001000000010000101001110111000011111010001010111001010001001"]

/-- Line `k` of §6 as a list of digits. -/
def paperLine (k : ℕ) : List Char := (paperLines.getD k "").toList

/-- The value of the binary fraction `0.c₁c₂…`. -/
def binValue : List Char → ℚ
  | [] => 0
  | c :: s => ((if c = '1' then 1 else 0) + binValue s) / 2

theorem paper_check : (countU2 61 10000).unknown.all (· == 0) = true ∧ ∀ k < 62,
    (paperLine k).length = k ∧ (paperLine k).all (fun c => c = '0' || c = '1') ∧
      binValue (paperLine k) =
        ∑ L ∈ Finset.range (k + 1), ((countU2 61 10000).halts.toList.getD L 0 : ℚ) / 2 ^ L := by
  native_decide

/-- Line `k` of §6, for every `k ≤ 61`, has `k` binary digits and is `Ω^k_U2`, the sum over the
halting words `w` of at most `k` bits of `2^{-|w|}`. -/
theorem paper_partial_sums {k : ℕ} (hk : k ≤ 61) :
    (paperLine k).length = k ∧ (paperLine k).all (fun c => c = '0' || c = '1') ∧
      binValue (paperLine k) =
        ∑ L ∈ Finset.range (k + 1), ({w : Word | w.length = L ∧ Halts w}.ncard : ℚ) / 2 ^ L := by
  obtain ⟨hu, hc⟩ := paper_check
  obtain ⟨h1, h2, h3⟩ := hc k (by omega)
  refine ⟨h1, h2, h3.trans (Finset.sum_congr rfl fun L hL => ?_)⟩
  rw [Finset.mem_range] at hL
  rw [countU2_halts hu, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega), Option.map_some, Option.getD_some]

/--
info: 'Chaitin.U2.PaperSumsTests.paper_partial_sums' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 paper_check._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms paper_partial_sums

end Chaitin.U2.PaperSumsTests
