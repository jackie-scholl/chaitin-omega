import Chaitin.Deciders
import Chaitin.Tail
import Chaitin.Count

/-!
# Tests

Hand-checked examples of the semantics, under raw-bit accounting: a word is the 7-bit encoding
of a program text up to `%` (`prog!"…"`), followed by raw data bits. Everything here is checked
by `lake build`, so a semantics change that breaks a test fails the build. If a change is meant
to alter an expected value, derive the new value by hand before updating it.
-/

namespace Chaitin.Tests

open Chaitin

/-! ## Halting words, one or more per instruction -/

/-- `?1`: goto label 1, which is the `%`. -/
example : Halts prog!"?1%" := halts_of_haltsWithin (n := 2) (by decide)

/-- `^a,2` sets `a` to 1 (the label after it) and jumps to label 2, `@a`, which returns to
label 1, `?3`, which jumps to the `%`. -/
example : Halts prog!"^a,2?3@a%" := halts_of_haltsWithin (n := 4) (by decide)

/-- `=a,0,2`: `a` is 0, so the branch is taken, to the `%`. Not taking it reaches `?1`, which
loops. -/
example : Halts prog!"=a,0,2?1%" := halts_of_haltsWithin (n := 2) (by decide)

/-- `=a,1,0`: `a` is 0, not 1, so it falls through to the `%`. Taking it would loop. -/
example : Halts prog!"=a,1,0%" := halts_of_haltsWithin (n := 2) (by decide)

/-- `#a,1,2`: `a` is 0, not 1, so the branch is taken, to the `%`. Not taking it reaches
`?1`, which loops. -/
example : Halts prog!"#a,1,2?1%" := halts_of_haltsWithin (n := 2) (by decide)

/-- `#a,0,0`: `a` is 0, so it falls through to the `%`. Taking it would loop. -/
example : Halts prog!"#a,0,0%" := halts_of_haltsWithin (n := 2) (by decide)

/-- `(a,1` then `(a,0` make `a = 1·128 + 0 = 128`; `)a` makes it `1`, so `=a,1,5` jumps to
the `%`. Without the shift, `a mod 128 = 0` and the run would fall into the loop `?4`. -/
example : Halts prog!"(a,1(a,0)a=a,1,5?4%" := halts_of_haltsWithin (n := 5) (by decide)

/-- `(a,b` with a register operand: the static prefix sets `a = 3`, `b = 7`; then
`a := 3·128 + 7 = 391` and `b := 7 / 128 = 0`. So `#b,0,5` and `#a,7,5` fall through
(`391 mod 128 = 7`), `)a` makes `a = 3`, and `=a,3,6` jumps to the `%`. Every other path
ends in the loop `?5`. -/
example : Halts prog!"&a,3&b,7(a,b#b,0,5#a,7,5)a=a,3,6?5%" :=
  halts_of_haltsWithin (n := 6) (by decide +kernel)

/-- `(a,a` is a no-op. The static prefix sets `a = 5`; the body is `(a,a` (label 0), `#a,5,4`
(1), `)a` (2), `=a,0,5` (3), `?4` (4) and `%` (5). The shift-in runs first, `a := 5·128 + 5 =
645`, then the shift-out, `a := 645 / 128 = 5`. So `#a,5,4` falls through, `)a` makes `a = 0`,
and `=a,0,5` jumps to the `%`, after 5 steps. Had the shift-out run first (`a := 0`, then
`a := 0`), `#a,5,4` would jump to the loop `?4`; had only the shift-in run (`a = 645`, still
`5 mod 128`), `)a` would leave `a = 5` and `=a,0,5` would fall into the loop. -/
example : Halts prog!"&a,5(a,a#a,5,4)a=a,0,5?4%" :=
  halts_of_haltsWithin (n := 5) (by decide +kernel)

/-- `&` in the body, with a constant and a register operand: `a := 1`, `b := a`, then
`=b,1,5` jumps to the `%`; otherwise the run loops at `?4`. The leading `/` keeps the `&`s out
of the static prefix. -/
example : Halts prog!"/&a,1&b,a=b,1,5?4%" := halts_of_haltsWithin (n := 5) (by decide)

/-- `!a` reads the data bit `1` into `a`, so `=a,1,3` jumps to the `%` with no data left. -/
example : Halts (prog!"!a=a,1,3?2%" ++ [true]) := halts_of_haltsWithin (n := 3) (by decide)

/-- Three data bits read in order: `a = 1`, `b = 0`, `c = 1`. The checks `#a,1,6`, `#b,0,6`
fall through and `=c,1,7` jumps to the `%`; any other data ends in the loop `?6`. -/
example : Halts (prog!"!a!b!c#a,1,6#b,0,6=c,1,7?6%" ++ [true, false, true]) :=
  halts_of_haltsWithin (n := 7) (by decide +kernel)

/-- A read loop: `!a` then `=a,1,0` goes back to the read while the bit is `1`. The data
`110` is read in three rounds, and the final `0` falls through to the `%`. -/
example : Halts (prog!"!a=a,1,0%" ++ [true, true, false]) :=
  halts_of_haltsWithin (n := 7) (by decide)

/-- `/` is a no-op. -/
example : Halts prog!"/%" := halts_of_haltsWithin (n := 2) (by decide)

/-- The static prefix `&a,1` gets no label, so `?1` names the `%`, not `?1` itself (which would
loop). -/
example : Halts prog!"&a,1?1%" := halts_of_haltsWithin (n := 2) (by decide)

/-- The static prefix sets `a = 1` before the run, so `@a` jumps to label 1, the `%`. -/
example : Halts prog!"&a,1@a%" := halts_of_haltsWithin (n := 2) (by decide)

/-- `b` is never written, so it reads as 0, and `=b,0,3` jumps to the `%`. -/
example : Halts prog!")a=b,0,3?2%" := halts_of_haltsWithin (n := 3) (by decide)

/-- The paper's §5 example program with its data `10`. -/
example : Halts (prog!"!a^b,4!c?11=a,0,8&c,110(c,101@b&c,101(c,113@b%" ++ [true, false]) :=
  halts_of_haltsWithin (n := 20) (by decide +kernel)

/-! ## Words that don't halt, one per failure mode -/

/-- eof: `!a` reads past the end of the (empty) data. Appending a bit would rescue it, so the
verdict is `split`, not `dead`. -/
example : ¬ Halts prog!"!a%" := by
  have := classify_sound 10 prog!"!a%"
  rwa [show classify 10 prog!"!a%" = .split by decide] at this

/-- Unread data: `%` is reached with the data bit `0` unread. More data can't help. -/
example : Dead (prog!"%" ++ [false]) := by
  have := classify_sound 10 (prog!"%" ++ [false])
  rwa [show classify 10 (prog!"%" ++ [false]) = .dead by decide] at this

/-- Bad `@` target: `a = 5` but the body has only labels 0 and 1. -/
example : Dead prog!"&a,5@a%" := by
  have := classify_sound 10 prog!"&a,5@a%"
  rwa [show classify 10 prog!"&a,5@a%" = .dead by decide] at this

/-- An exact cycle: `/` then `?0` returns to the start with the same registers and input. -/
example : Dead prog!"/?0%" := by
  have := classify_sound 10 prog!"/?0%"
  rwa [show classify 10 prog!"/?0%" = .dead by decide] at this

/-- A counter, which no exact cycle catches: `(a,1` grows `a` forever. The invariant is that
the run stays at labels 0 and 1 with no data. -/
example : ¬ Halts prog!"(a,1?0%" :=
  not_halts_of_closed (P := ⟨#[0], #[.left 0 (.const 1), .goto 0, .halt]⟩) (d := [])
    (by decide) (fun c => c.pc < 2 ∧ c.input = [])
    (by simp [Program.start])
    (by
      rintro ⟨pc, regs, input⟩ ⟨hpc, hin⟩
      simp only at hpc hin
      subst hin
      rcases (by omega : pc = 0 ∨ pc = 1) with rfl | rfl <;>
        simp [step, exec, Config.put, Config.adv])

#guard classify 200 prog!"(a,1?0%" == .unknown

/-! ## The counter decider

`classifyFull` is the verdict of `Classifier.base`: `classify`, then the unreachable-`%` and
counter deciders. The tests use fuel 5 so that the run alone settles nothing. -/

/-- `(a,1?0%`: `a` goes 0, 1, 129, 16513, …, always `1 mod 128`. Exact cycle detection never
sees a repeat; the abstract values `a = 0`, `1`, `129`, then "`1 mod 128`" (16513 is above
`wideBound`) at labels 0 and 1 form a closed set with no `%` in it. -/
example : Dead prog!"(a,1?0%" := by
  have := classifyFull_sound 5 prog!"(a,1?0%"
  rwa [show classifyFull 5 prog!"(a,1?0%" = .dead by decide] at this

#guard classifyFull 200 prog!"(a,1?0%" == .dead

/-- `(a,1@b%`: `b` stays 0, so `@b` always returns to label 0. The abstract value of `b` is
exact, so `@b` has one target. -/
example : Dead prog!"(a,1@b%" := by
  have := classifyFull_sound 5 prog!"(a,1@b%"
  rwa [show classifyFull 5 prog!"(a,1@b%" = .dead by decide +kernel] at this

/-- A counter with a test on the low bits: `a mod 128` is always 1, so `=a,1,0` always jumps
back. -/
example : Dead prog!"(a,1=a,1,0%" := by
  have := classifyFull_sound 5 prog!"(a,1=a,1,0%"
  rwa [show classifyFull 5 prog!"(a,1=a,1,0%" = .dead by decide +kernel] at this

/-- Data decides: `!a` reads the bit, `=a,0,4` jumps to the `%` if it is 0, and otherwise the
run falls into the counter `(b,1?2`. With data `1` no extension halts: the known bit sends the
abstract run into the counter, and more data would be unread. -/
example : Dead (prog!"!a=a,0,4(b,1?2%" ++ [true]) := by
  have := classifyFull_sound 5 (prog!"!a=a,0,4(b,1?2%" ++ [true])
  rwa [show classifyFull 5 (prog!"!a=a,0,4(b,1?2%" ++ [true]) = .dead by decide +kernel] at this

/-- Must not claim `dead`: with no data the same text reads past the end (`split`), and the
extension by `0` halts. -/
example : classifyFull 5 prog!"!a=a,0,4(b,1?2%" = .split := by decide +kernel
example : Halts (prog!"!a=a,0,4(b,1?2%" ++ [false]) := halts_of_haltsWithin (n := 3) (by decide)

/-- Must not claim `dead`: `(a,1` makes `a = 1`, `)a` makes it 0, and `=a,0,4` jumps to the `%`
after 4 steps. With fuel 1 the run is unknown, and the abstract run, whose values stay exact,
reaches the `%`. -/
example : classifyFull 1 prog!"(a,1)a=a,0,4?0%" = .unknown := by decide +kernel
example : Halts prog!"(a,1)a=a,0,4?0%" := halts_of_haltsWithin (n := 4) (by decide)

/-! ## The unreachable-`%` decider -/

/-- `!a?0%` reads a bit forever: from label 0 the control flow only reaches labels 0 and 1. The
run reads past the end of every data string, so the exact-cycle classifier says only `split`,
and with raw data bits that left the whole mass of the word in the upper bound. -/
example : Dead prog!"!a?0%" := by
  have := classifyFull_sound 5 prog!"!a?0%"
  rwa [show classifyFull 5 prog!"!a?0%" = .dead by decide] at this

example : classify 5 prog!"!a?0%" = .split := by decide

/-- Incomplete text: after `?0/` the first instruction is a jump to itself, so whatever comes
next, `%` is unreachable. -/
example : Dead prog!"?0/" := by
  have := classifyFull_sound 5 prog!"?0/"
  rwa [show classifyFull 5 prog!"?0/" = .dead by decide] at this

/-- Incomplete text: `!a?0` is finished when the `(` arrives; the loop reads forever. -/
example : Dead prog!"!a?0(" := by
  have := classifyFull_sound 5 prog!"!a?0("
  rwa [show classifyFull 5 prog!"!a?0(" = .dead by decide] at this

/-- Must not claim `dead`: after `?1/` the jump leaves the known instructions (label 1 is the
`/`, which falls through to label 2, not yet written), and `?1/%` halts. -/
example : classifyFull 5 prog!"?1/" = .split := by decide
example : Halts prog!"?1/%" := halts_of_haltsWithin (n := 3) (by decide)

/-- Must not claim `dead`: `@a` may jump anywhere, including labels not yet written. Here the
static prefix makes `a = 2`, so `@a` skips the self-loop `?1` and lands on the `/` at label 2,
and `&a,2@a?1/%` halts at label 3. -/
example : classifyFull 5 prog!"&a,2@a?1/" = .split := by decide
example : Halts prog!"&a,2@a?1/%" := halts_of_haltsWithin (n := 3) (by decide)

/-- Label out of range: the body `?2`, `%` has labels 0 and 1 only. The text parses, but it
is not a program, and every extension only adds data. -/
example : Dead prog!"?2%" := by
  have := classify_sound 10 prog!"?2%"
  rwa [show classify 10 prog!"?2%" = .dead by decide] at this

/-- Non-canonical register order: the first register must be `a`. -/
example : Dead prog!")b" := by
  have := classify_sound 10 prog!")b"
  rwa [show classify 10 prog!")b" = .dead by decide] at this

/-- A leading zero: `?0` followed by another digit. -/
example : Dead prog!"?01" := by
  have := classify_sound 10 prog!"?01"
  rwa [show classify 10 prog!"?01" = .dead by decide] at this

/-- A constant above 127. (Labels may be larger; they are only bounded by the program.) -/
example : Dead prog!"&a,128" := by
  have := classify_sound 10 prog!"&a,128"
  rwa [show classify 10 prog!"&a,128" = .dead by decide] at this

/-- A character outside the alphabet: `A` is `1000001`. Its first 6 bits start `@`
(`1000000`), so it is only rejected once all 7 bits are read. -/
example : Dead prog!"/A" := by
  have := classify_sound 10 prog!"/A"
  rwa [show classify 10 prog!"/A" = .dead by decide] at this

/-- A partial character that no alphabet character extends: `1001` starts only the codes
72–79 (`H`–`O`), none of which is in the alphabet, so the parser rejects it after 4 bits. -/
example : Dead [true, false, false, true] := by
  have := classify_sound 10 [true, false, false, true]
  rwa [show classify 10 [true, false, false, true] = .dead by decide] at this

/-! ## The bit-level parser -/

/-- `%` is `0100101`. -/
example : prog!"%" = [false, true, false, false, true, false, true] := by decide

example : decode (prog!"!a%" ++ [true]) = some (⟨#[0], #[.read 0, .halt]⟩, [true]) := by
  decide

/-- The static prefix is evaluated in order: `b := a` sees `a = 3`. It is not in the body. -/
example : decode prog!"&a,3&b,a(a,b%" =
    some (⟨#[3, 3], #[.left 0 (.reg 1), .halt]⟩, []) := by decide

example : decode (prog!"=a,b,2#a,9,0%" ++ [false, false]) =
    some (⟨#[0, 0], #[.eq 0 (.reg 1) 2, .neq 0 (.const 9) 0, .halt]⟩, [false, false]) := by
  decide

/-- Label out of range: it parses, but `decode` rejects it. -/
example : (parse prog!"?2%").isSome ∧ decode prog!"?2%" = none := by decide

/-- Early rejection: the first 3 bits of `H` (`1001000`) are still viable (they start `@`),
the first 4 are not. -/
example : (parse [true, false, false]).isSome ∧ parse [true, false, false, true] = none := by
  decide

/-- No alphabet character starts `00` (the codes 0–31): rejected after 2 bits. -/
example : (parse [false]).isSome ∧ parse [false, false] = none := by decide

/-- A full character outside the alphabet is rejected when its 7th bit arrives. -/
example : (parse (prog!"/" ++ [true, false, false, false, false, false])).isSome ∧
    parse prog!"/A" = none := by decide

/-! ## Halting words per bit length, derived by hand

A halting word is a text of `k` characters ending in its only `%`, then exactly the `m` data
bits it reads, so its length is `7k + m`. Every halting word of at most 29 bits:

* `k = 1`: `%`, which reads no data. **7 bits: 1.**
* `k = 2`: one 1-character instruction before `%`. Only `/` has no operand. `/%`.
  **14 bits: 1.**
* `k = 3`: `//%`, or a 2-character instruction (an opcode with one operand) before `%`:
  `?0` loops, `?1` halts, `?2`… are out of range; `@a` jumps to itself; `)a` halts; `!a`
  halts reading exactly one bit. `^`, `(`, `&` need 4 characters, `=` and `#` 6.
  **21 bits: `//%`, `?1%`, `)a%` (3).** **22 bits: `!a%0`, `!a%1` (2).**
* `k = 4`: three characters before `%`. There is no 3-character instruction (a register is one
  letter, a 2-digit label is out of range and `?0x` has a leading zero), so they are `///` or
  `/` with a 2-character instruction, in either order. `?L` halts when `L` names the `%` or the
  `/` before it: `/?2`, `?1/`, `?2/` (`/?0` and `/?1` loop, `?0/` loops). `/)a` and `)a/`
  halt. `/@a` and `@a/` loop through label 0. `/!a` and `!a/` read exactly one bit.
  **28 bits: `///%`, `/?2%`, `?1/%`, `?2/%`, `/)a%`, `)a/%` (6).**
  **29 bits: `/!a%0`, `/!a%1`, `!a/%0`, `!a/%1` (4).**
* No other length up to 29 has a halting word: a text of at most 4 characters reads at most
  one bit (no loop through a read fits), and data after `%` that is not read is fatal.
-/

#guard haltingWords 7 100 == ["%"]
#guard haltingWords 14 100 == ["/%"]
#guard haltingWords 21 100 == [")a%", "//%", "?1%"]
#guard haltingWords 22 100 == ["!a%0", "!a%1"]
#guard haltingWords 28 100 == [")a/%", "/)a%", "///%", "/?2%", "?1/%", "?2/%"]
#guard haltingWords 29 100 == ["!a/%0", "!a/%1", "/!a%0", "/!a%1"]

#guard let c := countWords 29 100
  c.halts.toList ==
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 6, 4] &&
  c.unknown.all (· == 0)

/-! ## Frozen regression values: 30–44 bits

**Frozen from the implementation, not hand-checked.** These are the counts the enumerator gave
when the raw-bit machine was introduced. -/

#guard let c := countWords 44 100
  c.halts.toList.drop 30 == [0, 0, 0, 0, 0, 46, 18, 8, 0, 0, 0, 0, 293, 48, 24] &&
  c.unknown.all (· == 0)

/-! The frozen count at 49 bits is in `Chaitin/Deep/Count49.lean`. -/

/-! ## The potential bound on `tail`

`tail_le_pot` bounds the halting mass of the words extending a prefix in program mode by a
table entry per parser key (`Chaitin.Potential`). `T` is in units of `1 / tailDt`,
`tailDt = 2^20`, and `Tables.pot` in units of `2^{-|p|} / tailE`, `tailE = 128 · tailDt`. -/

/-- The uniform constant: at most 47 non-`%` characters keep the text going and `%` ends it,
so `c = 1/128 + 47 c / 128`, which gives `c = 1/81`. -/
example : (1 / 81 : ℚ) = 1 / 128 + 47 / 128 * (1 / 81) := by norm_num

/- 433 keys, in the order of `Mode.idx`: idle, then 9 opcodes × 3 counts of finished operands ×
16 tokens. An opcode has at most 3 slots and `,` needs a slot after it, so 0, 1 or 2 operands are
finished. The tokens are none, a register (all named `a`) and a number capped at 13 (`0`–`13`,
14 values), so 2 + 14 = 16. That gives 1 + 9 · 3 · 16 = 1 + 432 = 433. -/
#guard allKeys.length == 433 && (allKeys.zipIdx.all fun (k, i) => k.mode.idx == i)

/- The tables satisfy the potential inequality at every key, so `tailBounds` uses them. -/
#guard (mkTables tailRounds).ok

/- Per key, the tables are never worse than the uniform constant `1/81`. -/
#guard (mkTables tailRounds).T.all (· * 81 ≤ tailDt)

/- From `idle` the parser accepts 11 characters: `%` (data mode, worth `tailDt`), `/` (back to
`idle`) and the 9 opcodes. So `T(idle)` is a super-solution of
`128 · T(idle) ≥ tailDt + T(idle) + ∑_op T(op)`, and value iteration rounds it up by less than
one unit: `T(idle) = 8302`, about `1/126.3` against the uniform `1/81`. -/
#guard
  let tb := mkTables tailRounds
  let lhs := tailDt + tb.t 0 + (allOps.map fun op => tb.t (Mode.ops op [] .none).idx).sum
  tb.t 0 == 8302 && lhs ≤ 128 * tb.t 0 && 128 * tb.t 0 < lhs + 128

/- After `)` only a letter is valid (keys allow all 26), and after `)x` the parser behaves like
`idle`, so `T()) = ⌈26 · T(idle) / 128⌉ = ⌈1686.3⌉ = 1687`. -/
#guard
  let tb := mkTables tailRounds
  tb.t (Mode.ops .right [] (.reg 0)).idx == tb.t 0 &&
    tb.t (Mode.ops .right [] .none).idx == (26 * tb.t 0 + 127) / 128 &&
    tb.t (Mode.ops .right [] .none).idx == 1687

/- A partial character. The characters starting with `0100` are 32–39, of which `!`, `#`,
`%`, `&` are in the alphabet. So after these 4 bits the bound is
`2^4 · (T(!) + T(#) + tailDt + T(&))`, with `T(#) = 1` (after `#` a run of operands must follow)
and `T(&) = 4`. -/
#guard
  let tb := mkTables tailRounds
  let t (op : Op) := tb.t (Mode.ops op [] .none).idx
  let s := (parse [false, true, false, false]).getD BState.init
  tb.pot s == 2 ^ 4 * (t .read + t .neq + tailDt + t .set) && t .neq == 1 && t .set == 4

/- The analytic bound against an exhaustive count. The words of at most 28 more bits that
extend `)a` and halt weigh `2114312 · 2^{-42}`, and the rest are still open with a plain bound of
`2718 · 2^{-42}`. The analytic bound is `pot · 2^{-14} / tailE = 2125312 · 2^{-42}`: above what
the exhaustive count finds, as it must be, and within 0.6% of it. -/
#guard
  let tb := mkTables tailRounds
  let s := (parse prog!")a").getD BState.init
  let x := exploreC (baseVerdict 100) (fun _ => 1) false 28 [] s
  x == (2114312, 2718) && tb.pot s * 2 ^ 28 == 2125312 * tailE &&
    x.1 * tailE ≤ tb.pot s * 2 ^ 28

/-! ## The per-character explorer

`exploreC` reads a whole character at a boundary in program text (`Chaitin.CharStep`). Its
candidates come from `charTable`, one list per key. -/

/- 48 alphabet characters and 433 keys. From `idle` the key accepts the 11 characters listed for
`T(idle)` above. After `)` only a letter can follow: the key allows all 26, and `charsFor` keeps
all 26, but `sumChars` tries only `a` when no register has been seen yet (`badLetter`). -/
#guard alphaBits.length == 48 && charTable.size == 433 && (charsFor PState.init).length == 11 &&
  (charsFor ⟨[], 0, .ops .right [] .none⟩).length == 26 &&
  (sumChars ⟨[], 0, .ops .right [] .none⟩ false [] (fun _ _ => (1, 0))
    (charsFor ⟨[], 0, .ops .right [] .none⟩)) == (1, 0)

/- Lower bounds by hand: within 7 bits only `%` halts, so `lo = 1` in units of `2^{-7}`; within
14 bits `%` (worth `2^7` units of `2^{-14}`) and `/%` halt, so `lo = 129`. -/
#guard (tailBounds (baseVerdict 100) false 7).1 == 1 &&
  (tailBounds (baseVerdict 100) false 14).1 == 129

/- At every depth up to 35, keeping the words or not gives the same bounds for `base`, which
ignores the words, and the plain `pot = 1` finds the same halting mass as the potential: `pot`
only enters the open part. -/
#guard
  let tb := mkTables tailRounds
  (List.range 36).all fun r =>
    let x := exploreC (baseVerdict 100) tb.pot false r [] BState.init
    exploreC (baseVerdict 100) tb.pot true r [] BState.init == x &&
      (exploreC (baseVerdict 100) (fun _ => 1) false r [] BState.init).1 == x.1

/- An override at a character boundary. Calling `/` `unknown` (always a valid verdict) makes
the explorer stop there and count the potential of `/` instead of exploring below it. That
loosens both bounds: the upper one grows, and the lower one loses the halting words below `/`
within 21 bits, `/%` (14 bits, worth `2^7` units of `2^{-21}`) and `//%` (1 unit). With
`keep = false` the explorer doesn't build the words, so the override never fires; that is why
`omega_bounds_char` with `keep = false` needs a classifier that ignores the word. -/
#guard
  let tb := mkTables tailRounds
  let C := ((Classifier.base 100).override prog!"/" .unknown trivial).f
  let x := exploreC C tb.pot true 21 [] BState.init
  let base := exploreC (baseVerdict 100) tb.pot false 21 [] BState.init
  base.1 - x.1 == 129 && x.2 > base.2 && exploreC C tb.pot false 21 [] BState.init == base

/- An override on a partial character at a boundary (the 2 bits `01`) has no effect: the
explorer reads whole characters there and never asks about partial ones. -/
#guard
  let tb := mkTables tailRounds
  let C := ((Classifier.base 100).override [false, true] .unknown trivial).f
  exploreC C tb.pot true 21 [] BState.init == exploreC (baseVerdict 100) tb.pot false 21 [] BState.init

end Chaitin.Tests
