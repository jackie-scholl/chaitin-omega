import Chaitin.CharStep

/-!
# Deeper certificates

Not part of the default build: `lake build ChaitinDeep`. All use the per-character explorer
(`omega_bounds_base`).

* 51 and 52 bits gain nothing over 49: inside a character the potential already sums over the
  characters it can become. Below the last character boundary the explorer reads bit by bit,
  through the partial characters, so these cost more than 56 bits does.
* 63 bits (9 characters) takes about 55 s natively and 85 s under `native_decide`.
-/

open scoped ENNReal

namespace Chaitin

/-! Frozen at 49 bits when the counter decider was added, not hand-checked: the halting count is
unchanged, and the 18 counters such as `(a,1?0%` that the exact-cycle classifier left unknown
are now `dead`. -/
#guard let c := countWords 49 100; c.halts[49]! == 978 && c.unknown.all (· == 0)

/-- Every word of at most 51 bits. Still the 32 bits of depth 49. -/
theorem omega_bounds_51 :
    (17733990979832 : ℝ≥0∞) / 2 ^ 51 ≤ Ω ∧ Ω ≤ 2380215985868370457700 / (tailE * 2 ^ 51) :=
  omega_bounds_base 100 51 17733990979832 2380215985868370457700 (by native_decide)

/-- Every word of at most 52 bits. Still 32 bits. -/
theorem omega_bounds_52 :
    (35467981959704 : ℝ≥0∞) / 2 ^ 52 ≤ Ω ∧ Ω ≤ 4760431971736740915400 / (tailE * 2 ^ 52) :=
  omega_bounds_base 100 52 35467981959704 4760431971736740915400 (by native_decide)

/-- Every word of at most 63 bits (9 characters). The interval fixes the first 41 bits of `Ω`:
`0.00000010000001000010000010000111011100110`. -/
theorem omega_bounds_63 :
    (72638427054198582 : ℝ≥0∞) / 2 ^ 63 ≤ Ω ∧
      Ω ≤ 9749364644954594548334720 / (tailE * 2 ^ 63) :=
  omega_bounds_base 100 63 72638427054198582 9749364644954594548334720 (by native_decide)

end Chaitin
