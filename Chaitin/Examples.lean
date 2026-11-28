import Chaitin.Bounds

/-!
# Examples

Individual words, then bounds on Ω. `decide` checks in the kernel; `native_decide` trusts the
compiler (axiom `Lean.ofReduceBool`) and is what large certificates need.
-/

open scoped ENNReal

namespace Chaitin

/-! ## Halting words -/

/-- `%`: the empty program halts. 7 bits. -/
theorem halts_halt : Halts w!"%" := halts_of_haltsWithin (n := 1) (by decide)

/-- `)a%`: shift register `a` right, halt. -/
theorem halts_right : Halts w!")a%" := halts_of_haltsWithin (n := 2) (by decide)

/-- `!a%1`: read one bit, halt. -/
theorem halts_read : Halts w!"!a%1" := halts_of_haltsWithin (n := 2) (by decide)

/-- The paper's §5 example program with its data `10`. -/
theorem halts_paper_example :
    Halts w!"!a^b,4!c?11=a,0,8&c,110(c,101@b&c,101(c,113@b%10" :=
  halts_of_haltsWithin (n := 20) (by decide)

/-! ## Non-halting words -/

/-- `?0…`: whatever follows, the first instruction jumps to itself. Proved for the word
itself, by exact-cycle detection. -/
theorem not_halts_goto_self : ¬ Halts w!"?0%" := by
  have := classify_sound 10 w!"?0%"
  rw [show classify 10 w!"?0%" = .dead by decide] at this
  simpa using this []

/-- `!a%`: reads past the end of its (empty) data. -/
theorem not_halts_eof : ¬ Halts w!"!a%" := by
  have := classify_sound 10 w!"!a%"
  rwa [show classify 10 w!"!a%" = .split by decide] at this

/-- `%0`: halts with data left unread, and so does every extension. -/
theorem dead_unread : Dead w!"%0" := by
  have := classify_sound 10 w!"%0"
  rwa [show classify 10 w!"%0" = .dead by decide] at this

/-- A hand proof with an invariant (cycle detection also catches this one): labels 0 and 1
jump to each other. -/
theorem not_halts_ping_pong : ¬ Halts w!"?1?0%" :=
  not_halts_of_closed (P := ⟨#[], #[.goto 1, .goto 0, .halt]⟩) (d := [])
    (by decide) (fun c => c.pc < 2 ∧ c.input = [])
    (by simp [Program.start])
    (by
      rintro ⟨pc, regs, input⟩ ⟨hpc, hin⟩
      simp only at hpc hin
      subst hin
      rcases (by omega : pc = 0 ∨ pc = 1) with rfl | rfl <;> simp [step, exec])

/-! ## Bounds on Ω -/

/-- Exploring every word of at most 3 characters (21 bits). -/
theorem omega_bounds_3 : (16515 : ℝ≥0∞) / 128 ^ 3 ≤ Ω ∧ Ω ≤ 16769 / 128 ^ 3 :=
  omega_bounds (.base 100) 3 16515 16769 (by native_decide)

/-- Every word of at most 4 characters (28 bits). -/
theorem omega_bounds_4 : (2113928 : ℝ≥0∞) / 128 ^ 4 ≤ Ω ∧ Ω ≤ 2116429 / 128 ^ 4 :=
  omega_bounds (.base 100) 4 2113928 2116429 (by native_decide)

/-- Overrides work with the explorer: a hand-proved `dead` verdict and a re-run with more fuel
(neither changes the bounds here, since `base` already settles both words). -/
theorem omega_bounds_3_override : (16515 : ℝ≥0∞) / 128 ^ 3 ≤ Ω ∧ Ω ≤ 16769 / 128 ^ 3 :=
  omega_bounds (((Classifier.base 100).override w!"%0" .dead dead_unread).withFuel w!"%" 10)
    3 16515 16769 (by native_decide)

/-- Every word of at most 7 characters (49 bits). The interval fixes the first 27 bits of `Ω`. -/
theorem omega_bounds_7 : (4433229193098 : ℝ≥0∞) / 128 ^ 7 ≤ Ω ∧ Ω ≤ 4433232401229 / 128 ^ 7 :=
  omega_bounds (.base 100) 7 4433229193098 4433232401229 (by native_decide)

/-- Every word of at most 8 characters (56 bits). The interval fixes the first 28 bits of `Ω`:
`0.0000001000000100000110001000…`. -/
theorem omega_bounds_8 :
    (567453336721004 : ℝ≥0∞) / 128 ^ 8 ≤ Ω ∧ Ω ≤ 567453371830873 / 128 ^ 8 :=
  omega_bounds (.base 100) 8 567453336721004 567453371830873 (by native_decide)

end Chaitin
