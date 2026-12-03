import Chaitin.U2.Debug

/-!
# Tests of the debugger `Chaitin.U2.Debug`

Every expected value is derived by hand from the semantics in `Chaitin/U2/Machine.lean`: the
configurations of each run, its final outcome and the reason, and what the commands print, in the
formats documented in `Chaitin/U2/Debug.lean`.
-/

namespace Chaitin.U2.DebugTests

open Chaitin.U2 Chaitin.U2.Debug

/-- A session of a raw text and data, with fuel `fuel` (the empty program `%` if it does not
load). -/
def ld (t d : String) (fuel : Nat := 10000) : Session :=
  match loadText t d with
  | .ok (P, d) => Session.ofProgram P d fuel
  | .error _ => Session.ofProgram ⟨#[.halt], 0⟩ [] 0

/-- `n` spaces. -/
def sp (n : Nat) : String := String.ofList (List.replicate n ' ')

/-! ## `!a=a,0,a%` on `001`

Labels: 0 `!a`, 1 `=a,0,a`, 2 `%`; one register `a`. From `a = 0` and data `001`: `!a` reads 0
(label 1), `a = 0` so it jumps to label `a = 0`; again with data `1`; then `!a` reads 1, `a ≠ 0`
goes on to label 2, and `%` with no data left halts: 7 steps. -/

def s1 : Session := ld "!a=a,0,a%" "001"

#guard s1.prog == ⟨#[.read 0, .eq 0 (.const 0) 0, .halt], 1⟩
#guard s1.texts == #["!a", "=a,0,a", "%"]

/-- The configurations after 0, …, 6 steps. -/
def run1 : List Config := [
  ⟨0, #[0], [false, false, true]⟩,
  ⟨1, #[0], [false, true]⟩,
  ⟨0, #[0], [false, true]⟩,
  ⟨1, #[0], [true]⟩,
  ⟨0, #[0], [true]⟩,
  ⟨1, #[1], []⟩,
  ⟨2, #[1], []⟩]

#guard (List.range 7).map (fun k => (s1.stepN k).cur) == run1
#guard (List.range 7).all fun k => (s1.stepN k).final == none && (s1.stepN k).steps == k
#guard (s1.stepN 7).final == some .halt
#guard (s1.stepN 7).steps == 7
#guard (s1.stepN 7).cur == ⟨2, #[1], []⟩
#guard (s1.stepN 7).history == (run1.take 6).reverse
-- Past the end, nothing changes.
#guard (s1.stepN 100).steps == 7 && (s1.stepN 100).cur == ⟨2, #[1], []⟩

#guard s1.trace == [
  " step    pc  instruction  registers  unread data",
  "    0     0  !a" ++ sp 11 ++ "a=0" ++ sp 8 ++ "001",
  "    1     1  =a,0,a" ++ sp 7 ++ "a=0" ++ sp 8 ++ "01",
  "    2     0  !a" ++ sp 11 ++ "a=0" ++ sp 8 ++ "01",
  "    3     1  =a,0,a" ++ sp 7 ++ "a=0" ++ sp 8 ++ "1",
  "    4     0  !a" ++ sp 11 ++ "a=0" ++ sp 8 ++ "1",
  "    5     1  =a,0,a" ++ sp 7 ++ "a=1" ++ sp 8 ++ "-",
  "    6     2  %" ++ sp 12 ++ "a=1" ++ sp 8 ++ "-",
  "halt after 7 steps: % at label 2 with every data bit read"]

#guard s1.banner == "program: !a=a,0,a% (3 labels, 1 register); data: 001; h lists the commands"

/-! The state is the step line, then the listing with the registers and the unread data beside
it, from the row of label 0 on. The rows of `s1` are 21 (the header), 12, 16 and 11 characters
long, so the registers and data start in column 22, after `  |  `. -/

/-- The state of `s1` after `step` steps, at `pc`, with register `a = a` (0 or 1, its own binary),
`d` the text of the unread data, and the breakpoints `brks`. -/
def v1 (step pc a : Nat) (d : String) (brks : List Nat := []) : String :=
  let m (i : Nat) := (if i == pc then ">" else " ") ++ (if brks.contains i then "*" else " ")
  "\n".intercalate [s!"step {step}  pc {pc}  {(["!a", "=a,0,a", "%"].getD pc "")}",
    "   label  instruction",
    m 0 ++ "     0  !a" ++ sp 9 ++ s!"  |  a = {a} (binary {a})",
    m 1 ++ "     1  =a,0,a" ++ sp 5 ++ s!"  |  unread data: {d}",
    m 2 ++ "     2  %"]

#guard s1.state == "\n".intercalate [
  "step 0  pc 0  !a",
  "   label  instruction",
  ">      0  !a           |  a = 0 (binary 0)",
  "       1  =a,0,a       |  unread data: 001 (3 bits)",
  "       2  %"]
#guard s1.state == v1 0 0 0 "001 (3 bits)"

/-! ## Fatal: unread data -/

-- `%` at label 0 with the data bit `1` unread.
def s2 : Session := ld "%" "1"

#guard (s2.stepN 1).final == some (.fatal (.unread 1))
#guard (s2.stepN 1).steps == 1
#guard (s2.stepN 1).cur == ⟨0, #[], [true]⟩
#guard s2.trace.getLast? == some
  "fatal after 1 step: % at label 0 with 1 data bit unread (1): a halt must read the data exactly"
-- No registers; the side column is longer than the 2 rows of the listing, so it goes on below.
#guard (s2.stepN 1).state == "\n".intercalate [
  "step 1  pc 0  %",
  "   label  instruction",
  ">      0  %" ++ sp 10 ++ "  |  registers: none",
  sp 21 ++ "  |  unread data: 1 (1 bit)",
  "fatal after 1 step: % at label 0 with 1 data bit unread (1): a halt must read the data exactly"]

/-! `=a,b,c%` has 2 labels and 3 registers (`b` and `c` come right after `a` in the first
instruction): the registers run past the listing. From all zeros, `a = b` jumps to label `c = 0`. -/

def s6 : Session := ld "=a,b,c%" ""

#guard s6.prog.nregs == 3
#guard s6.state == "\n".intercalate [
  "step 0  pc 0  =a,b,c",
  "   label  instruction",
  ">      0  =a,b,c" ++ sp 5 ++ "  |  a = 0 (binary 0)",
  "       1  %" ++ sp 10 ++ "  |  b = 0 (binary 0)",
  sp 21 ++ "  |  c = 0 (binary 0)",
  sp 21 ++ "  |  unread data: none"]

/-! ## Fatal: an illegal branch

`&a,11=a,a,a%` has labels 0 `&a,11`, 1 `=a,a,a`, 2 `%`. `a := 3`; then `a = a`, so it jumps to the
label `a = 3`, one past the `%` at label 2. -/

def s3 : Session := ld "&a,11=a,a,a%" ""

#guard (s3.stepN 1).cur == ⟨1, #[3], []⟩
#guard (s3.stepN 2).final == some (.fatal (.badJump 0 3))
#guard (s3.stepN 2).steps == 2
#guard s3.trace.getLast? == some ("fatal after 2 steps: =a,a,a at label 1 jumps to label 3 (the \
  value of a), but the program only has labels 0..2: an illegal branch")

/-! `&a,1+a,1+a,1=a,a,a%` (labels 0 to 4, `%` at 4) is not one: `a` reaches 3 at label 3, and `=a,a,a`
jumps to label 3, itself, which is in range. It cycles: the configuration after 4 steps is the one
after 3. -/

def s3' : Session := ld "&a,1+a,1+a,1=a,a,a%" ""

#guard (s3'.stepN 3).cur == ⟨3, #[3], []⟩
#guard (s3'.stepN 4).cur == ⟨3, #[3], []⟩
#guard s3'.cont.2 == .cycle 3
#guard s3'.cont.1.steps == 4
#guard s3'.trace.getLast? == some
  "stopped: the configuration at step 4 repeats the one at step 3, so the run cycles and never halts"
-- With fuel 2, `c` stops after 2 steps, at label 2 with `a = 2`.
#guard (ld "&a,1+a,1+a,1=a,a,a%" "" 2).cont.2 == .fuel
#guard (ld "&a,1+a,1+a,1=a,a,a%" "" 2).cont.1.cur == ⟨2, #[2], []⟩

/-! ## Eof -/

-- `!a` at label 0 with no data.
def s4 : Session := ld "!a%" ""

#guard (s4.stepN 1).final == some .eof
#guard (s4.stepN 1).cur == ⟨0, #[0], []⟩
#guard s4.trace.getLast? == some "eof after 1 step: !a at label 0 reads past the end of the data"

/-! ## Stepping back -/

#guard ((s1.stepN 3).backN 2).1.cur == ⟨1, #[0], [false, true]⟩
#guard ((s1.stepN 3).backN 2).1.steps == 1
#guard ((s1.stepN 3).backN 2).2 == 2
-- Back from the halt: the configuration of the `%`, after 6 steps, with no outcome.
#guard ((s1.stepN 7).backN 1).1.final == none
#guard ((s1.stepN 7).backN 1).1.steps == 6
#guard ((s1.stepN 7).backN 1).1.cur == ⟨2, #[1], []⟩
-- Back past the start stops at step 0.
#guard ((s1.stepN 2).backN 5).2 == 2
#guard ((s1.stepN 2).backN 5).1.cur == s1.prog.start [false, false, true]
#guard (s1.backN 1).2 == 0

/-! ## Breakpoints -/

-- A breakpoint at label 1 stops `c` after 1 step, then after 3; one at label 2 after 6.
def withBreak (s : Session) (i : Nat) : Session := (s.command s!"b {i}").session

#guard (withBreak s1 1).breaks == [1]
#guard (withBreak s1 1).cont.2 == .brk
#guard (withBreak s1 1).cont.1.steps == 1
#guard (withBreak s1 1).cont.1.cont.1.steps == 3
#guard (withBreak s1 1).cont.1.cont.1.cur == ⟨1, #[0], [true]⟩
#guard (withBreak s1 2).cont.1.steps == 6
#guard (withBreak s1 2).cont.1.cur == ⟨2, #[1], []⟩
-- Without one, `c` runs to the halt.
#guard s1.cont.2 == .final
#guard s1.cont.1.final == some .halt
-- `b` toggles, and lists in order.
#guard (withBreak (withBreak s1 1) 1).breaks == []
#guard (withBreak (withBreak s1 2) 0).breaks == [0, 2]
#guard ((withBreak (withBreak s1 2) 0).command "b").out == "breakpoints: 0 (!a), 2 (%)"
#guard (s1.command "b 3").out == "no label 3: the program has labels 0..2"
#guard (s1.command "b 3").session.breaks == []

/-! ## The prompt -/

/-! A script: set a breakpoint at label 1, continue twice (the empty line repeats `c`), step 2,
back 1, show, remove the breakpoint, continue to the halt, quit; the `p` after `q` is not run. -/

#guard s1.script ["b 1", "c", "", "s 2", "back", "p", "b 1", "c", "q", "p"] == [
  "> b 1", "breakpoint at label 1: =a,0,a",
  "> c", "breakpoint at label 1\n" ++ v1 1 1 0 "01 (2 bits)" [1],
  "> ", "breakpoint at label 1\n" ++ v1 3 1 0 "1 (1 bit)" [1],
  "> s 2", v1 5 1 1 "none" [1],
  "> back", v1 4 0 0 "1 (1 bit)" [1],
  "> p", v1 4 0 0 "1 (1 bit)" [1],
  "> b 1", "breakpoint at label 1 removed",
  "> c", v1 7 2 1 "none" ++ "\nhalt after 7 steps: % at label 2 with every data bit read",
  "> q"]

-- After the halt, `s` and `c` say so; `r` goes back to the start.
#guard ((s1.stepN 7).command "s").out.startsWith "the run has ended; back steps back, r restarts\n"
#guard ((s1.stepN 7).command "r").session.cur == s1.prog.start [false, false, true]
#guard ((s1.stepN 7).command "r").session.steps == 0
#guard ((s1.stepN 7).command "r").out == "restarted\n" ++ s1.state
#guard (s1.command "s x").out == "s takes a number of steps, not 'x'"
#guard (s1.command "zz").out == "unknown command 'zz'; h lists the commands"
#guard (s1.command "q").quit
#guard (s1.command "l").out == "   label  instruction\n>      0  !a\n       1  =a,0,a\n       2  %"

/-! ## From a source -/

def src : String := "!a ; read
=a,0,a
%
data 1
"

def s5 : Session := match Asm.assemble src with
  | .ok a => Session.ofAssembled a 10000
  | .error _ => s1

-- The rows are 29, 40, 37 and 32 characters long: the side column starts after the longest.
#guard s5.state == "\n".intercalate [
  "step 0  pc 0  !a",
  "   label  instruction  source",
  ">      0  !a" ++ sp 9 ++ "  line 1: !a ; read  |  a = 0 (binary 0)",
  "       1  =a,0,a" ++ sp 5 ++ "  line 2: =a,0,a" ++ sp 3 ++ "  |  unread data: 1 (1 bit)",
  "       2  %" ++ sp 10 ++ "  line 3: %"]
#guard s5.listing == "   label  instruction  source\n" ++
  ">      0  !a" ++ sp 11 ++ "line 1: !a ; read\n" ++
  "       1  =a,0,a" ++ sp 7 ++ "line 2: =a,0,a\n" ++
  "       2  %" ++ sp 12 ++ "line 3: %"
-- `!a` reads 1, `a ≠ 0` goes on to `%`: halt after 3 steps.
#guard s5.cont.1.final == some .halt && s5.cont.1.steps == 3

/-! A source with a named label: `end` is label 1, so `@end` is the constant `1`. The listing gets
a name column, 4 wide (`name`, `end:`), before the instruction. -/

def sNamed : Session := match Asm.assemble "&a,@end\nend: %\n" with
  | .ok a => Session.ofAssembled a 10000
  | .error _ => s1

#guard sNamed.names == #["", "end:"]
#guard sNamed.listing == "   label  name  instruction  source\n" ++
  ">      0" ++ sp 8 ++ "&a,1" ++ sp 9 ++ "line 1: &a,@end\n" ++
  "       1  end:  %" ++ sp 12 ++ "line 2: end: %"
-- Without names there is no name column, as in `s5`.
#guard s5.names == #[]

/-! ## Reloading a source

`s5` after 2 steps (at `%`, label 2, `a = 1`), with breakpoints at labels 0 and 2. -/

def s5r : Session := ((s5.command "b 0").session.command "b 2").session.stepN 2

#guard s5r.breaks == [0, 2] && s5r.steps == 2 && s5r.cur == ⟨2, #[1], []⟩

/-! The new source `!a` / `%` with data `0` has labels 0 and 1: the breakpoint at 2 goes, the one
at 0 stays, and the run starts again on the new program and data. Its rows are 29, 33 and 32
characters long. -/

def src2 : String := "!a\n%\ndata 0\n"

def r2 : Reply := s5r.reload "f.u2a" src2

#guard r2.session.prog == ⟨#[.read 0, .halt], 1⟩
#guard r2.session.data == [false]
#guard r2.session.breaks == [0]
#guard r2.session.steps == 0 && r2.session.history == [] && r2.session.final == none
#guard r2.session.cur == ⟨0, #[0], [false]⟩
#guard r2.session.fuel == 10000
#guard r2.session.last == s5r.last
#guard (match Asm.assemble src2 with | .ok a => (s5r.reloaded a).2 | .error _ => []) == [2]
#guard r2.session.state == "\n".intercalate [
  "step 0  pc 0  !a",
  "   label  instruction  source",
  ">*     0  !a" ++ sp 9 ++ "  line 1: !a  |  a = 0 (binary 0)",
  "       1  %" ++ sp 10 ++ "  line 2: %" ++ sp 1 ++ "  |  unread data: 0 (1 bit)"]
#guard r2.out == "reloaded f.u2a\nprogram: !a% (2 labels, 1 register); data: 0\n\
  breakpoints dropped, past the last label 1: 2\nrestarted\n" ++ r2.session.state
-- `!a` reads 0, then `%` with no data left: halt after 2 steps.
#guard r2.session.cont.1.final == some .halt && r2.session.cont.1.steps == 2

-- The same source again: every breakpoint stays and none is dropped.
#guard (s5r.reload "f.u2a" src).session.breaks == [0, 2]
#guard (s5r.reload "f.u2a" src).out == "reloaded f.u2a\nprogram: !a=a,0,a% (3 labels, 1 register); \
  data: 1\nrestarted\n" ++ { s5 with breaks := [0, 2] }.state

-- A source that does not assemble: the error, at line 1, column 2, and the old run as it was.
def r3 : Reply := s5r.reload "f.u2a" "!b%\n"

#guard r3.out.startsWith "f.u2a:1:2: register b used before a"
#guard r3.out.endsWith "\nthe file does not assemble: the old program stays, as it was"
#guard r3.session.prog == s5.prog && r3.session.cur == s5r.cur && r3.session.steps == 2
#guard r3.session.breaks == [0, 2] && r3.session.history == s5r.history

-- The loop reloads on `r`, and on an empty line after one.
#guard (s5r.resolve "r").2 == ["r"]
#guard ((s5r.resolve "r").1.resolve "").2 == ["r"]
#guard (s5r.resolve "  ").2 == ["b", "2"]

/-! ## Loading raw input -/

/-- The error of a load, if it fails. -/
def errOf (e : Except String (Program × List Bool)) : Option String :=
  match e with
  | .error m => some m
  | .ok _ => none

-- `%` is code 13, `1101`; a data bit after it.
#guard (loadBits "11011").toOption == some (⟨#[.halt], 0⟩, [true])
-- `!` is `1100`, then `b` (`0001`) as the first register: the parser rejects the 8th bit.
#guard (errOf (loadBits "11000001")).any (·.startsWith "--bits: no word starting with the first \
  8 bits is a program: bit 8 is in symbol 2 of the text, after '!': register b used before a")
#guard errOf (loadBits "11000000") == some
  "--bits: the bits end inside the program text, before its %: the text so far is '!a'"
#guard errOf (loadBits "102") == some "--bits: '2' is not a bit (only 0 and 1)"
#guard (errOf (loadText "!a=a,0,a" "")).any (·.startsWith "--text:1:9: the text ends without %")
#guard (errOf (loadText "!b%" "")).any (·.startsWith "--text:1:2: register b used before a")
#guard errOf (loadText "!a%" "012") == some "--data: '2' is not a bit (only 0 and 1)"
#guard errOf (loadText "!a;%" "") == some
  "--text: ';' is not a U2 symbol (the symbols are abcdefgh+,=&!%01)"
#guard (loadText "!a=a,0,a%" "001").toOption == some (s1.prog, [false, false, true])

end Chaitin.U2.DebugTests
