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

#guard s1.state == "step 0  pc 0  !a\n  a = 0 (binary 0)\n  unread data: 001 (3 bits)"

/-! ## Fatal: unread data -/

-- `%` at label 0 with the data bit `1` unread.
def s2 : Session := ld "%" "1"

#guard (s2.stepN 1).final == some (.fatal (.unread 1))
#guard (s2.stepN 1).steps == 1
#guard (s2.stepN 1).cur == ⟨0, #[], [true]⟩
#guard s2.trace.getLast? == some
  "fatal after 1 step: % at label 0 with 1 data bit unread (1): a halt must read the data exactly"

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
  "> c", "breakpoint at label 1\nstep 1  pc 1  =a,0,a\n  a = 0 (binary 0)\n  unread data: 01 (2 bits)",
  "> ", "breakpoint at label 1\nstep 3  pc 1  =a,0,a\n  a = 0 (binary 0)\n  unread data: 1 (1 bit)",
  "> s 2", "step 5  pc 1  =a,0,a\n  a = 1 (binary 1)\n  unread data: none",
  "> back", "step 4  pc 0  !a\n  a = 0 (binary 0)\n  unread data: 1 (1 bit)",
  "> p", "step 4  pc 0  !a\n  a = 0 (binary 0)\n  unread data: 1 (1 bit)",
  "> b 1", "breakpoint at label 1 removed",
  "> c", "step 7  pc 2  %\n  a = 1 (binary 1)\n  unread data: none\n\
    halt after 7 steps: % at label 2 with every data bit read",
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

#guard s5.state == "step 0  pc 0  !a\n  source: line 1: !a ; read\n  a = 0 (binary 0)\n  \
  unread data: 1 (1 bit)"
#guard s5.listing == "   label  instruction  source\n" ++
  ">      0  !a" ++ sp 11 ++ "line 1: !a ; read\n" ++
  "       1  =a,0,a" ++ sp 7 ++ "line 2: =a,0,a\n" ++
  "       2  %" ++ sp 12 ++ "line 3: %"
-- `!a` reads 1, `a ≠ 0` goes on to `%`: halt after 3 steps.
#guard s5.cont.1.final == some .halt && s5.cont.1.steps == 3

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
