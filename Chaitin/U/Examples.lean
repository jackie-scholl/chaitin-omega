import Chaitin.U.Deciders
import Chaitin.U.Tail
import Chaitin.U.CharStep
import Chaitin.U.Chunked

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# Examples

Individual words, then bounds on Ω. A word is a bit string: `prog!"…"` is the 7-bit encoding
of a program text, and the data bits follow with `++`. `decide` checks in the kernel;
`native_decide` trusts the compiler (it adds an axiom `<theorem>._native.native_decide.ax_1_1`
per theorem) and is what large certificates need.
-/

open scoped ENNReal

namespace Chaitin.U

/-! ## Halting words -/

/-- `%`: the empty program halts. 7 bits. -/
theorem halts_halt : Halts prog!"%" := halts_of_haltsWithin (n := 1) (by decide)

/-- `)a%`: shift register `a` right, halt. -/
theorem halts_right : Halts prog!")a%" := halts_of_haltsWithin (n := 2) (by decide)

/-- `!a%` with data `1`: read one bit, halt. 22 bits. -/
theorem halts_read : Halts (prog!"!a%" ++ [true]) := halts_of_haltsWithin (n := 2) (by decide)

/-! ## Non-halting words -/

/-- `?0…`: whatever follows, the first instruction jumps to itself. Proved for the word
itself, by exact-cycle detection. -/
theorem not_halts_goto_self : ¬ Halts prog!"?0%" := by
  simpa using classify_dead (fuel := 10) (p := prog!"?0%") (by decide) []

/-- `%` with data `0`: halts with data left unread, and so does every extension. Used by
`omega_bounds_21_override` below. -/
theorem dead_unread : Dead (prog!"%" ++ [false]) := classify_dead (fuel := 10) (by decide)

/-- `0000`: no alphabet character starts with these bits (the smallest, `!`, is `0100001`), so
the parser rejects every extension after 4 bits. -/
theorem dead_no_char : Dead [false, false, false, false] := classify_dead (fuel := 10) (by decide)

/-- A hand proof with an invariant (cycle detection also catches this one): labels 0 and 1
jump to each other. -/
theorem not_halts_ping_pong : ¬ Halts prog!"?1?0%" :=
  not_halts_of_closed (P := ⟨#[], #[.goto 1, .goto 0, .halt]⟩) (d := [])
    (by decide) (fun c => c.pc < 2 ∧ c.input = [])
    (by simp [Program.start])
    (by
      rintro ⟨pc, regs, input⟩ ⟨hpc, hin⟩
      simp only at hpc hin
      subst hin
      rcases (by omega : pc = 0 ∨ pc = 1) with rfl | rfl <;> simp [step, exec])

/-! ## Bounds on Ω

`omega_bounds_base fuel r lo hi` gives `lo / 2^r ≤ Ω ≤ hi / (tailE · 2^r)`, with `tailE = 2^27`,
for `Classifier.base fuel`. Every prefix the explorer leaves open adds the potential bound of
`Chaitin.U.Tail` (its share of the upper bound), not its full weight. `omega_bounds_char` does the
same for any classifier. `omega_bounds_plain` adds the full weight `2^{-|p|}`, and gives
`lo / 2^r ≤ Ω ≤ hi / 2^r`; the lower bounds of the two agree. -/

/-- Exploring every word of at most 21 bits. The plain bound at this depth is
`16759 / 2^21` (12 bits); this one fixes 18 bits. -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
theorem omega_bounds_21 : (16515 : ℝ≥0∞) / 2 ^ 21 ≤ Ω ∧ Ω ≤ 2216882494848 / (tailE * 2 ^ 21) :=
  omega_bounds_base 100 21 16515 2216882494848 (by native_decide)

/-- The plain bound at 21 bits, checked by the kernel. -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
theorem omega_bounds_21_plain : (16515 : ℝ≥0∞) / 2 ^ 21 ≤ Ω ∧ Ω ≤ 16759 / 2 ^ 21 :=
  omega_bounds_plain (.base 100) false 21 16515 16759 (by decide +kernel)

/-- Overrides work with the explorer, which keeps the words for them (`keep = true`): a
hand-proved `dead` verdict and a re-run with more fuel (neither changes the bounds here, since
`base` already settles both words). -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
theorem omega_bounds_21_override :
    (16515 : ℝ≥0∞) / 2 ^ 21 ≤ Ω ∧ Ω ≤ 2216882494848 / (tailE * 2 ^ 21) :=
  omega_bounds_char (((Classifier.base 100).override (prog!"%" ++ [false]) .dead
    dead_unread).withFuel prog!"%" 10) true 21 16515 2216882494848 (by native_decide)

/-- The exact-cycle classifier alone gives a looser plain upper bound at 21 bits. The
difference, 10, is the ten texts `?0` followed by an opcode other than `%` (`?0/`, `?0?`, …):
`base` sees that `?0` jumps to itself whatever follows. Checked by the kernel. -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
theorem omega_bounds_21_cycle : (16515 : ℝ≥0∞) / 2 ^ 21 ≤ Ω ∧ Ω ≤ 16769 / 2 ^ 21 :=
  omega_bounds_plain (.cycle 100) false 21 16515 16769 (by decide +kernel)

/-- Every word of at most 28 bits: 23 bits of `Ω` (the plain bound fixes 16). -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
theorem omega_bounds_28 :
    (2114054 : ℝ≥0∞) / 2 ^ 28 ≤ Ω ∧ Ω ≤ 283745378741120 / (tailE * 2 ^ 28) :=
  omega_bounds_base 100 28 2114054 283745378741120 (by native_decide)

/-! The 28-bit certificate again, in three slices of the 30 jobs below the first 2 characters,
as `omega u chunks` writes them one per module (`Chaitin.U.Chunked`): two with their values, and one
in the `chunk_cert` form that computes its value first. -/
namespace ChunkTest

theorem c0 : Chaitin.U.chunkSum 100 2 28 0 7 = (2097409, 336502272) := by native_decide
theorem c1 : Chaitin.U.chunkSum 100 2 28 7 20 = (16645, 1336700800) := by native_decide
chunk_cert c2 : 100 2 28 27 3
chunked_bounds omega_bounds_28 : 100 2 28 [c0, c1, c2]

example : (2114054 : ℝ≥0∞) / 2 ^ 28 ≤ Ω ∧ Ω ≤ 283745378741120 / (tailE * 2 ^ 28) :=
  omega_bounds_28

end ChunkTest

/-- Every word of at most 42 bits: 28 bits of `Ω` (the plain bound fixes 23). -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
theorem omega_bounds_42 :
    (34636701093 : ℝ≥0∞) / 2 ^ 42 ≤ Ω ∧ Ω ≤ 4648859516974925312 / (tailE * 2 ^ 42) :=
  omega_bounds_base 100 42 34636701093 4648859516974925312 (by native_decide)

/-- Every word of at most 49 bits. The interval fixes the first 32 bits
of `Ω`: `0.00000010000001000010000010000111`. The plain bound fixed 27. -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
theorem omega_bounds_49 :
    (4433497744722 : ℝ≥0∞) / 2 ^ 49 ≤ Ω ∧ Ω ≤ 595053996467295808768 / (tailE * 2 ^ 49) :=
  omega_bounds_base 100 49 4433497744722 595053996467295808768 (by native_decide)

/-- Every word of at most 56 bits (8 characters). The interval fixes the
first 37 bits of `Ω`: `0.0000001000000100001000001000011101110`. -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
theorem omega_bounds_56 :
    (567487711359294 : ℝ≥0∞) / 2 ^ 56 ≤ Ω ∧
      Ω ≤ 76166911309161889361792 / (tailE * 2 ^ 56) :=
  omega_bounds_base 100 56 567487711359294 76166911309161889361792 (by native_decide)

/-! The axioms behind the headline results: the bound theorems use only the standard ones, each
`native_decide` certificate adds the one axiom its call introduces, and the kernel-checked
plain certificates add none. -/

/--
info: 'Chaitin.U.omega_bounds_char' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega_bounds_char

/--
info: 'Chaitin.U.omega_bounds_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega_bounds_base

/--
info: 'Chaitin.U.omega_bounds_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega_bounds_plain

/--
info: 'Chaitin.U.omega_bounds_21_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega_bounds_21_plain

/--
info: 'Chaitin.U.omega_bounds_21_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms omega_bounds_21_cycle

/--
info: 'Chaitin.U.tail_le_pot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms tail_le_pot

/--
info: 'Chaitin.U.omega_bounds_56' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega_bounds_56._native.native_decide.ax_1_1]
-/
#guard_msgs in #print axioms omega_bounds_56

/--
info: 'Chaitin.U.tail_eq_chars' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms tail_eq_chars

/--
info: 'Chaitin.U.decode_eq_decodeLazy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms decode_eq_decodeLazy

/--
info: 'Chaitin.U.stateVerdict_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms stateVerdict_sound

/--
info: 'Chaitin.U.halts_prefixFree' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms halts_prefixFree

end Chaitin.U
