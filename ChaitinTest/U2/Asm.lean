import Chaitin.U2.AsmCmd

/-!
# Tests of the assembler `Chaitin.U2.Asm`

Every expected value is derived by hand from the spec in `Chaitin/U2/Syntax.lean`: the texts,
the lengths (4 bits per symbol, plus the data bits), the decoded programs and, for each error,
the line and column of the first symbol that the parser rejects.
-/

namespace Chaitin.U2.AsmTests

open Chaitin.U2 Chaitin.U2.Asm Chaitin.U2.AsmCmd

/-- The error of a source, if it does not assemble. -/
def errOf (s : String) : Option AsmError :=
  match assemble s with
  | .error e => some e
  | .ok _ => none

/-- The assembled program of a source, if it assembles. -/
def ok? (s : String) : Option Assembled := (assemble s).toOption

/-! ## Programs -/

def ex1 : String := "!a          ; 0: read a bit into a
=a,0,a      ; 1: if a = 0 jump to label a (= 0)
%           ; 2
data 0 0 1
"

-- 9 symbols `! a = a , 0 , a %`: 36 bits, and 3 data bits.
#guard (ok? ex1).map (Text.toString ·.text) == some "!a=a,0,a%"
#guard (ok? ex1).map (·.data) == some [false, false, true]
#guard (ok? ex1).map (·.bits) == some 39
#guard (ok? ex1).map (·.word) == some (u2!"!a=a,0,a%" ++ [false, false, true])
#guard (ok? ex1).map (·.program) ==
  some ⟨#[.read 0, .eq 0 (.const 0) 0, .halt], 1⟩
#guard (ok? ex1).map (·.labels.map (·.text)) == some #["!a", "=a,0,a", "%"]
#guard (ok? ex1).map (·.labels.map (·.pos)) == some #[⟨1, 1⟩, ⟨2, 1⟩, ⟨3, 1⟩]
#guard (ok? ex1).map (·.labels.map (·.source)) == some #["!a          ; 0: read a bit into a",
  "=a,0,a      ; 1: if a = 0 jump to label a (= 0)", "%           ; 2"]

/-- An instruction over two lines, spaces between tokens, and two data lines, one packed. -/
def ex2 : String := "; reads two bits
!a ; first
!b
& c , 101   ; spaces between tokens
=a,
 b,c
!a
%
; the data
  data 11
data 0 1"

#guard (ok? ex2).map (Text.toString ·.text) == some "!a!b&c,101=a,b,c!a%"
#guard (ok? ex2).map (·.data) == some [true, true, false, true]
-- 19 symbols: 76 bits, and 4 data bits.
#guard (ok? ex2).map (·.bits) == some 80
-- `c` is the third register; `101` is 5.
#guard (ok? ex2).map (·.program) == some
  ⟨#[.read 0, .read 1, .set 2 (.const 5), .eq 0 (.reg 1) 2, .read 0, .halt], 3⟩
#guard (ok? ex2).map (·.labels.map fun l => (l.text, l.pos, l.endPos)) == some #[
  ("!a", ⟨2, 1⟩, ⟨2, 2⟩), ("!b", ⟨3, 1⟩, ⟨3, 2⟩), ("&c,101", ⟨4, 1⟩, ⟨4, 9⟩),
  ("=a,b,c", ⟨5, 1⟩, ⟨6, 4⟩), ("!a", ⟨7, 1⟩, ⟨7, 2⟩), ("%", ⟨8, 1⟩, ⟨8, 1⟩)]
#guard (ok? ex2).map (·.labels[3]!.source) == some "=a,\n b,c"

-- `%` alone, and `%` with an empty data line: 4 bits.
#guard (ok? "%").map (·.bits) == some 4
#guard (ok? "%\ndata").map (·.data) == some []
-- `&a,b%`: `b` is the second register, read before it is written.
#guard (ok? "&a,b%").map (·.program) == some ⟨#[.set 0 (.reg 1), .halt], 2⟩
-- Comments may hold anything, `data` included.
#guard (ok? "% ; data 1 x").map (·.data) == some []
-- The ninth register is `aa`.
#guard (ok? "&a,b&c,d&e,f&g,h&aa,1%").map (·.program.nregs) == some 9

/-! ## The shortlex names -/

#guard regName 1 == "a"
#guard regName 8 == "h"
#guard regName 9 == "aa"
#guard regName 16 == "ah"
#guard regName 17 == "ba"
#guard regName 72 == "hh"
#guard regName 73 == "aaa"

/-! ## Errors: the first symbol that fails, and why -/

-- Register order: the second new register must be `b`.
#guard errOf "!a!c%" == some ⟨⟨1, 4⟩, .regOrder "c" "b" 1⟩
#guard errOf "!c%" == some ⟨⟨1, 2⟩, .regOrder "c" "a" 0⟩
-- `ba` with `a`, `b` in use: fails at its second letter.
#guard errOf "&a,b!ba%" == some ⟨⟨1, 7⟩, .regOrder "ba" "c" 2⟩
-- After `a`–`h`, `aa` is next and `ab` is not.
#guard errOf "&a,b&c,d&e,f&g,h&ab,1%" == some ⟨⟨1, 19⟩, .regOrder "ab" "aa" 8⟩
-- Over two lines.
#guard errOf "!a\n=a,0,c\n%" == some ⟨⟨2, 6⟩, .regOrder "c" "b" 1⟩

-- A leading zero.
#guard errOf "&a,01%" == some ⟨⟨1, 5⟩, .leadingZero⟩
#guard errOf "&a,00%" == some ⟨⟨1, 5⟩, .leadingZero⟩

-- A constant where only a register is allowed.
#guard errOf "!0%" == some ⟨⟨1, 2⟩, .constNotAllowed .read 1⟩
#guard errOf "=1,a,a%" == some ⟨⟨1, 2⟩, .constNotAllowed .eq 1⟩
#guard errOf "=a,0,1%" == some ⟨⟨1, 6⟩, .constNotAllowed .eq 3⟩
#guard errOf "&1,a%" == some ⟨⟨1, 2⟩, .constNotAllowed .set 1⟩
#guard errOf "+0,a%" == some ⟨⟨1, 2⟩, .constNotAllowed .add 1⟩

-- A register and a constant run together.
#guard errOf "&a,1b%" == some ⟨⟨1, 5⟩, .letterAfterConst⟩
#guard errOf "&a,a1%" == some ⟨⟨1, 5⟩, .digitAfterName⟩
#guard errOf "!a1%" == some ⟨⟨1, 3⟩, .digitAfterName⟩

-- Too many and too few operands, and empty ones.
#guard errOf "!a,b%" == some ⟨⟨1, 3⟩, .tooManyOperands .read⟩
#guard errOf "&a,b,c%" == some ⟨⟨1, 5⟩, .tooManyOperands .set⟩
#guard errOf "=a,b,c,d%" == some ⟨⟨1, 7⟩, .tooManyOperands .eq⟩
#guard errOf "=a,b%" == some ⟨⟨1, 5⟩, .tooFewOperands .eq 2⟩
#guard errOf "+a!a%" == some ⟨⟨1, 3⟩, .tooFewOperands .add 1⟩
#guard errOf "!%" == some ⟨⟨1, 2⟩, .missingOperand .read 1⟩
#guard errOf "&a,%" == some ⟨⟨1, 4⟩, .missingOperand .set 2⟩
#guard errOf "=a,,a%" == some ⟨⟨1, 4⟩, .missingOperand .eq 2⟩

-- A symbol that cannot start an instruction.
#guard errOf "a%" == some ⟨⟨1, 1⟩, .expectedOpcode 'a'⟩
#guard errOf " \n ,%" == some ⟨⟨2, 2⟩, .expectedOpcode ','⟩
-- After `!a` the parser is still in `!`, which has no second operand.
#guard errOf "!a\n,%" == some ⟨⟨2, 1⟩, .tooManyOperands .read⟩

-- Unknown characters.
#guard errOf "!x%" == some ⟨⟨1, 2⟩, .unknownChar 'x'⟩
#guard errOf "!a\n  !A%" == some ⟨⟨2, 4⟩, .unknownChar 'A'⟩

-- Text after `%`; `dat` is not `data`, and `d` is a symbol.
#guard errOf "!a%\ndat 1" == some ⟨⟨2, 1⟩, .textAfterHalt⟩
#guard errOf "%!a" == some ⟨⟨1, 2⟩, .textAfterHalt⟩
#guard errOf "%\ndata 1\n!a" == some ⟨⟨3, 1⟩, .textAfterHalt⟩

-- A missing `%`: the position is the end of the source.
#guard errOf "!a" == some ⟨⟨1, 3⟩, .missingHalt⟩
#guard errOf "!a\n" == some ⟨⟨2, 1⟩, .missingHalt⟩
#guard errOf "" == some ⟨⟨1, 1⟩, .missingHalt⟩
#guard errOf "=a,0" == some ⟨⟨1, 5⟩, .missingHalt⟩

-- Data lines: only after `%`, and only bits.
#guard errOf "!a\n  data 1\n%" == some ⟨⟨2, 3⟩, .dataBeforeHalt⟩
#guard errOf "%\ndata 0 2" == some ⟨⟨2, 8⟩, .badDataChar '2'⟩
#guard errOf "%\ndata1" == some ⟨⟨2, 1⟩, .textAfterHalt⟩

-- A gap inside a token, across a space, a line break or a comment.
#guard errOf "&a a,1%" == some ⟨⟨1, 4⟩, .splitName⟩
#guard errOf "&a,1 0%" == some ⟨⟨1, 6⟩, .splitConst⟩
#guard errOf "&a,1 ; ten\n0%" == some ⟨⟨2, 1⟩, .splitConst⟩
-- A gap between tokens is fine.
#guard (ok? "& a , 1 0 %").isNone
#guard (ok? "& a , 10 %").map (·.program) == some ⟨#[.set 0 (.const 2), .halt], 1⟩

/-! ## Named labels

`ex3` names labels 0 (`start`), 1 (`loop`, alone on its line, so it names `!b`) and 4 (`last`, the
`%`). `@last` is a forward reference, 4 = `100`; `@loop` a backward one, 1 = `1`. -/

def ex3 : String := "start: &a,@last   ; 0
loop:
!b                ; 1
&c,@loop          ; 2
=b,0,c            ; 3: if b = 0 jump to loop
last: %           ; 4
data 0 1"

-- 6 + 2 + 4 + 6 + 1 = 19 symbols: 76 bits, and 2 data bits.
#guard (ok? ex3).map (Text.toString ·.text) == some "&a,100!b&c,1=b,0,c%"
#guard (ok? ex3).map (·.bits) == some 78
#guard (ok? ex3).map (·.word) == some (u2!"&a,100!b&c,1=b,0,c%" ++ [false, true])
#guard (ok? ex3).map (·.program) == some
  ⟨#[.set 0 (.const 4), .read 1, .set 2 (.const 1), .eq 1 (.const 0) 2, .halt], 3⟩
#guard (ok? ex3).map (·.labels.map (·.names)) == some #[["start"], ["loop"], [], [], ["last"]]
-- The digits of `@last` end at its last letter, column 15; those of `@loop` at column 8.
#guard (ok? ex3).map (·.labels.map fun l => (l.text, l.pos, l.endPos)) == some #[
  ("&a,100", ⟨1, 8⟩, ⟨1, 15⟩), ("!b", ⟨3, 1⟩, ⟨3, 2⟩), ("&c,1", ⟨4, 1⟩, ⟨4, 8⟩),
  ("=b,0,c", ⟨5, 1⟩, ⟨5, 6⟩), ("%", ⟨6, 7⟩, ⟨6, 7⟩)]
-- The source of `!b` is its own line, without the `loop:` line before it.
#guard (ok? ex3).map (·.labels[1]!.source) == some "!b                ; 1"

-- Two names for one label; label 0 is the constant `0`.
#guard (ok? "x: y: &a,@y\n%").map (·.labels.map (·.names)) == some #[["x", "y"], []]
#guard (ok? "x: y: &a,@y\n%").map (Text.toString ·.text) == some "&a,0%"
-- A name may look like registers, or be `data`, or hold digits and `_`: the `:` makes it a name.
#guard (ok? "abc: data: _x1: %").map (·.labels.map (·.names)) == some #[["abc", "data", "_x1"]]
-- `@end` in `=`'s middle operand compares with the label: `end` is 1.
#guard (ok? "=a,@end,a\nend: %").map (·.program) == some ⟨#[.eq 0 (.const 1) 0, .halt], 1⟩
-- A file without names has no names, and the same text as before (`ex1` above).
#guard (ok? ex1).map (·.labels.all (·.names.isEmpty)) == some true
#guard (ok? ex2).map (·.labels.all (·.names.isEmpty)) == some true

/-! ### Errors of named labels -/

-- An undefined name.
#guard errOf "&a,@x%" == some ⟨⟨1, 4⟩, .undefinedName "x"⟩
-- A name defined twice: the error is at the second definition.
#guard errOf "x: &a,0\nx: %" == some ⟨⟨2, 1⟩, .nameTwice "x" ⟨1, 1⟩⟩
-- Malformed names: a leading digit, or no name at all.
#guard errOf "1x: %" == some ⟨⟨1, 1⟩, .badName "1x"⟩
#guard errOf "&a,@1x%" == some ⟨⟨1, 4⟩, .badName "1x"⟩
#guard errOf ": %" == some ⟨⟨1, 1⟩, .badName ""⟩
#guard errOf "&a,@%" == some ⟨⟨1, 4⟩, .badName ""⟩
-- A name after `%`: on its line, on the next, among data lines, and in or before a data line.
#guard errOf "% x:" == some ⟨⟨1, 3⟩, .nameAfterHalt "x"⟩
#guard errOf "%\nx:" == some ⟨⟨2, 1⟩, .nameAfterHalt "x"⟩
#guard errOf "%\ndata 1\nx:\ndata 0" == some ⟨⟨3, 1⟩, .nameAfterHalt "x"⟩
#guard errOf "%\ndata 1 x:" == some ⟨⟨2, 8⟩, .nameAfterHalt "x"⟩
#guard errOf "%\nx: data 1" == some ⟨⟨2, 1⟩, .nameAfterHalt "x"⟩
-- A name inside an instruction.
#guard errOf "&a, x: 1%" == some ⟨⟨1, 5⟩, .nameInsideInstr "x"⟩
#guard errOf "&a,1\n=a, x: a,a%" == some ⟨⟨2, 5⟩, .nameInsideInstr "x"⟩
-- A reference where only a register is allowed.
#guard errOf "x: =@x,a,a%" == some ⟨⟨1, 5⟩, .nameAsRegister "x" .eq 1⟩
#guard errOf "x: =a,0,@x%" == some ⟨⟨1, 9⟩, .nameAsRegister "x" .eq 3⟩
#guard errOf "x: &@x,a%" == some ⟨⟨1, 5⟩, .nameAsRegister "x" .set 1⟩
#guard errOf "x: +@x,a%" == some ⟨⟨1, 5⟩, .nameAsRegister "x" .add 1⟩
#guard errOf "x: !@x%" == some ⟨⟨1, 5⟩, .nameAsRegister "x" .read 1⟩
-- A reference that is not a whole operand.
#guard errOf "x: @x%" == some ⟨⟨1, 4⟩, .misplacedRef "x"⟩
#guard errOf "x: &a,1@x%" == some ⟨⟨1, 8⟩, .misplacedRef "x"⟩
#guard errOf "x: &a,@x@x%" == some ⟨⟨1, 9⟩, .misplacedRef "x"⟩
-- A digit after a reference, across a gap: the constant `0` then `1`.
#guard errOf "x: &a,@x 1%" == some ⟨⟨1, 10⟩, .splitConst⟩
-- A reference after `%`, and a name with no `%` after it.
#guard errOf "x: %@x" == some ⟨⟨1, 5⟩, .textAfterHalt⟩
#guard errOf "x:" == some ⟨⟨1, 3⟩, .missingHalt⟩

/-! ## Messages and the report of `u2-asm` -/

#guard (errOf "!a!c%").map (·.message) == some "1:4: register c used before b: the 2nd new \
  register must be b (new registers take the names a, …, h, aa, ab, … in shortlex order, in order \
  of first use)"
#guard (errOf "=a,0,1%").map (·.message) == some
  "1:6: a constant as the 3rd operand of =, which must be a register (a constant may only be the \
  2nd operand of =, & or +)"
#guard ordinal 11 == "11th" && ordinal 21 == "21st" && ordinal 112 == "112th"

/--
info: text: !a=a,0,a%
data: 001
9 symbols, 3 data bits: 4·9 + 3 = 39 bits, contributing 2^-39 to Ω
label  instruction  line  source
    0  !a              1  !a          ; 0: read a bit into a
    1  =a,0,a          2  =a,0,a      ; 1: if a = 0 jump to label a (= 0)
    2  %               3  %           ; 2
lean: u2!"!a=a,0,a%" ++ [false, false, true]
-/
#guard_msgs in
#eval match ok? ex1 with
  | some a => IO.println (report a true)
  | none => IO.println "error"

-- With a name, the listing has a name column, 4 wide (`name`, `end:`).
/--
info: text: &a,1%
data: (none)
5 symbols, 0 data bits: 4·5 + 0 = 20 bits, contributing 2^-20 to Ω
label  name  instruction  line  source
    0        &a,1            1  &a,@end
    1  end:  %               2  end: %
-/
#guard_msgs in
#eval match ok? "&a,@end\nend: %" with
  | some a => IO.println (report a false)
  | none => IO.println "error"

#guard (errOf "x: !@x%").map (·.message) == some "1:5: @x as the 1st operand of !, which must be a \
  register: @x is a constant, so load it into a register first (e.g. &d,@x) and use the register"
#guard (errOf "&a,@x%").map (·.message) == some
  "1:4: @x: no label is named x (name one with x: before its instruction)"

end Chaitin.U2.AsmTests
