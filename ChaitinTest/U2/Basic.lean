import Chaitin.U2.Count
import Chaitin.U2.Explore
import Chaitin.U2.Best
import ChaitinTest.Helpers

/-!
# Tests for U2

Hand-checked examples of U2's semantics (`Chaitin.U2.Syntax`), checked by `lake test`. A word
is the 4-bit encoding of a text up to `%` (`u2!"…"`) followed by raw data bits. If a change is
meant to alter an expected value, derive the new value by hand before updating it.
-/

namespace Chaitin.U2.Tests

open Chaitin.U2

/-! ## Halting words, one or more per instruction and branch -/

/-- `%` alone, the shortest halting word (4 bits). -/
example : Halts u2!"%" := halts_of_haltsWithin (n := 1) (by decide)

/-- `!a` reads the one data bit. -/
example : Halts (u2!"!a%" ++ [true]) := halts_of_haltsWithin (n := 2) (by decide)

/-- `&a,b`: `b` is read before it is written, and is 0. -/
example : Halts u2!"&a,b%" := halts_of_haltsWithin (n := 2) (by decide)

/-- `=a,1,a`: `a = 0 ≠ 1`, so it falls through to `%`. Taking the jump would go to label 0. -/
example : Halts u2!"=a,1,a%" := halts_of_haltsWithin (n := 2) (by decide)

/-- `=b,0,a` takes the jump, to the label held in `a`, which `&a,10` set to 2: the `%`. -/
example : Halts u2!"&a,10=b,0,a%" := halts_of_haltsWithin (n := 3) (by decide)

/-- `+a,a` doubles: `a` is 1, then 2 (`10`), so `=a,10,b` jumps to label 5 (`101`), the `%`.
Falling through reaches `=c,c,c`, which jumps to label 0 and repeats the same run forever. -/
example : Halts u2!"&a,1+a,a&b,101=a,10,b=c,c,c%" := halts_of_haltsWithin (n := 5) (by decide)

/-- `+b,1` with a constant, in a loop: `=c,c,c` jumps back to label 0 until `b = 5`, when
`=b,101,a` jumps to label 4 (`100`), the `%`. -/
example : Halts u2!"&a,100+b,1=b,101,a=c,c,c%" := halts_of_haltsWithin (n := 25) (by decide)

/-- Reading until a `1`: `=a,0,a` jumps back to label 0 (the value of `a`) after each `0`. -/
example : Halts (u2!"!a=a,0,a%" ++ [false, false, true]) :=
  halts_of_haltsWithin (n := 7) (by decide)

/-! ## Non-halting words, one per failure mode -/

/-- eof: `!a` with no data bit. -/
example : ¬ Halts u2!"!a%" := not_halts_of_failsWithin (n := 1) (by decide)

/-- Unread data at `%`. -/
example : ¬ Halts (u2!"%" ++ [false]) := not_halts_of_failsWithin (n := 1) (by decide)

/-- Illegal branch: label 3 is past the `%` (label 2). The text parses; the run fails. -/
example : (decode u2!"&a,11=b,0,a%").isSome := by decide

example : ¬ Halts u2!"&a,11=b,0,a%" := not_halts_of_failsWithin (n := 2) (by decide)

/-- A jump to label 2, the `%`, is legal (see the halting example above); label 3 is not. -/
example : failsWithin 2 u2!"&a,10=b,0,a%" = false := by decide

/-- Exact cycle: `=a,a,a` jumps to label 0, itself. -/
example : ¬ Halts u2!"=a,a,a%" := not_halts_of_cyclesWithin (k := 1) (by decide)

/-- Registers out of order: the first register must be `a`. -/
example : ¬ Halts u2!"&b,a%" := not_halts_of_failsWithin (n := 0) (by decide)
example : ¬ Halts (u2!"!b%" ++ [true]) := not_halts_of_failsWithin (n := 0) (by decide)

/-- A leading zero. -/
example : ¬ Halts u2!"&a,01%" := not_halts_of_failsWithin (n := 0) (by decide)

/-- `aa` before `h` (shortlex order): illegal as the second register. -/
example : ¬ Halts u2!"&a,aa%" := not_halts_of_failsWithin (n := 0) (by decide)

/-- `aa` is the ninth register, after `a`–`h`, and `ab` the tenth. -/
example : (decode u2!"=a,b,c=d,e,f=g,h,aa%").isSome := by decide
example : decode u2!"=a,b,c=d,e,f=g,h,ab%" = none := by decide

/-- A constant as `R3`. -/
example : ¬ Halts u2!"=a,a,1%" := not_halts_of_failsWithin (n := 0) (by decide)
example : ¬ Halts u2!"=a,a,0%" := not_halts_of_failsWithin (n := 0) (by decide)

/-! ## The bit-level parser -/

/-- `%` is code 13, `1101`. -/
example : u2!"%" = [true, true, false, true] := by decide

/- A character outside the alphabet is rejected when `u2!` elaborates. -/
/-- error: u2!: 'x' is not a U2 symbol -/
#guard_msgs in example : Word := u2!"!x%"

example : decode (u2!"!a%" ++ [true]) = some (⟨#[.read 0, .halt], 1⟩, [true]) := by decide

example : decode u2!"=a,10,b%" = some (⟨#[.eq 0 (.const 2) 1, .halt], 2⟩, []) := by decide

/-- Early rejection inside a symbol: after `!` only `a` (`0000`) is allowed, so a leading `1`
bit is rejected at once, and `000` is still viable. -/
example : parse (u2!"!" ++ [true]) = none ∧ (parse (u2!"!" ++ [false, false, false])).isSome := by
  decide

/-- A word ending inside a symbol, or inside an instruction, is not a program. -/
example : decode (u2!"!a" ++ [true, true]) = none ∧ decode u2!"!a" = none := by decide

/-! ## The abstract check

`aDead` (in `countU2`) must prove the counters dead, and must not call dead a start from which
some data halts. -/

def deadAtStart (w : Word) : Bool :=
  match decode w with
  | some (P, _) => aDead P deadBudget 0 (Array.replicate P.nregs 0)
  | none => false

/- `a` grows forever. -/
#guard deadAtStart u2!"+a,1=b,b,b%"
/- `a` and `b` grow together and stay equal, so `=a,b,c` always jumps to label 0. Only the
difference `b - a = 0` shows that. -/
#guard deadAtStart u2!"+a,1+b,1=a,b,c%"
#guard deadAtStart u2!"+a,1&b,a=b,a,c%"
/- Reads forever: `=b,b,b` always jumps back to the read. -/
#guard deadAtStart u2!"!a=b,b,b%"
/- Not dead: these halt on some data, or with none. -/
#guard !deadAtStart u2!"!a=a,0,a%"
#guard !deadAtStart u2!"&a,100+b,1=b,101,a=c,c,c%"
#guard !deadAtStart u2!"&a,1+a,a&b,101=a,10,b=c,c,c%"

/-! ## The proved check

`deadFrom` (proved sound by `deadFrom_sound`) must prove these dead from the start, whatever the
data, and must not call dead a start from which some data halts. -/

def provedDeadAt (w : Word) (pc : Nat) (regs : Array Nat) : Bool :=
  match decode w with
  | some (P, _) => deadFrom P deadCap deadBudget pc regs
  | none => false

def provedDeadAtStart (w : Word) : Bool :=
  match decode w with
  | some (P, _) => provedDeadAt w 0 (Array.replicate P.nregs 0)
  | none => false

/- `a` grows forever and never equals `b = 0`; `=c,c,c` jumps back to label 0. -/
#guard provedDeadAtStart u2!"+a,1=a,b,c=c,c,c%"
/- `a` grows forever. -/
#guard provedDeadAtStart u2!"+a,1=b,b,b%"
/- Reads forever: `=b,b,b` always jumps back to the read. -/
#guard provedDeadAtStart u2!"!a=b,b,b%"
/- Both branches of `=b,11,c` lead back to label 0, whatever `b` adds up to. -/
#guard provedDeadAtStart u2!"!a+b,a=b,11,c=c,c,c%"
/- `a` doubles forever from 1, so `=a,0,c` never jumps; `=b,b,b` goes back to label 1. -/
#guard provedDeadAtStart u2!"&a,1&b,1+a,a=a,0,c=b,b,b%"
/- From a configuration other than the start: `!a=a,1,b%` at label 1 with `a = 1` jumps back
to the read, and reaches `%` after reading a 0. At label 1 with `a = 1` in `!a=a,a,b%` it
reads forever. -/
#guard !provedDeadAt u2!"!a=a,1,b%" 1 #[1, 0]
#guard provedDeadAt u2!"!a=a,a,b%" 1 #[1, 0]
/- Not dead: each halts on some data, or with none. -/
#guard !provedDeadAtStart u2!"!a=a,1,b%"
example : Halts (u2!"!a=a,1,b%" ++ [false]) := halts_of_haltsWithin (n := 3) (by decide)
#guard !provedDeadAtStart u2!"!a=a,0,a%"
#guard !provedDeadAtStart u2!"&a,100+b,1=b,101,a=c,c,c%"
#guard !provedDeadAtStart u2!"&a,1+a,a&b,101=a,10,b=c,c,c%"
/- Halts only when the two bits it reads are both 1 (then `b = 2` and the jump goes to label 6,
the `%`); otherwise `=d,d,d` goes back to label 0 and reads two more. -/
#guard !provedDeadAtStart u2!"&a,110!b!c+b,c=b,10,a=d,d,d%"
example : Halts (u2!"&a,110!b!c+b,c=b,10,a=d,d,d%" ++ [true, true]) :=
  halts_of_haltsWithin (n := 6) (by decide)
/- Beyond the domain: `a` and `b` grow together and stay equal, so `=a,b,c` always jumps to
label 0, but with values capped at `deadCap` the check loses that they are equal. -/
#guard !provedDeadAtStart u2!"+a,1+b,1=a,b,c%"

/-! ## Halting words per bit length, derived by hand

A halting word is a text of `k` symbols ending in its only `%`, then exactly the `m` data bits
it reads, so its length is `4k + m`. The shortest instructions are `!a` (2 symbols), `&R,X` and
`+R,X` (4 with one-symbol operands) and `=R1,X,R3` (6). There is no 1- or 3-symbol instruction:
a second-symbol register name `aa` needs eight registers first. Every halting word of at most
29 bits:

* `k = 1`: `%`. **4 bits: 1.**
* `k = 2`: no 1-symbol instruction, so none.
* `k = 3`: `!a%`, which reads one bit. **13 bits: `!a%0`, `!a%1` (2).**
* `k = 4`: 3 symbols before `%`: no instruction or pair of instructions has 3 symbols. None.
* `k = 5`: 4 symbols before `%`:
  * one 4-symbol instruction: `&a,X` or `+a,X` with `X` ∈ {`a`, `b`, `0`, `1`} (`b` is the
    next new register, read as 0). All halt with no data. **20 bits: 8.**
  * `!a!a` or `!a!b`: they read two bits. **22 bits: 2 · 4 = 8.**
* `k = 6`: 5 symbols before `%`: `&a,X` or `+a,X` with `X` ∈ {`10`, `11`} (`aa` is not
  allowed, being the ninth name); `2 + 3` and `3 + 2` are impossible. No reads.
  **24 bits: 4.**
* `k = 7`: 6 symbols before `%`:
  * `&a,1xx`, `+a,1xx` (4 + 4), halting with no data;
  * `=a,X,R`: `X` ∈ {`a`, `0`, `1`} with `R` ∈ {`a`, `b`}, or `X = b` with `R` ∈ {`a`, `b`,
    `c`}: 9 texts. Every register is 0, so the jump is to label 0, which repeats the run, unless
    `X = 1`, when it falls through to `%`: `=a,1,a%`, `=a,1,b%`. **28 bits: 4 + 4 + 2 = 10.**
  * `!a` then `&R,X` or `+R,X`: `R = a` with `X` ∈ {`a`, `b`, `0`, `1`} (4), or `R = b` with
    `X` ∈ {`a`, `b`, `c`, `0`, `1`} (5): 2 · 9 = 18 texts reading one bit;
  * `&a,X` or `+a,X` then `!R`: `R` ∈ {`a`, `b`} after `X` ∈ {`a`, `0`, `1`}, `R` ∈ {`a`,
    `b`, `c`} after `X = b`: 2 · (3 · 2 + 3) = 18 texts reading one bit.
    **29 bits: (18 + 18) · 2 = 72.**
  * `!a!R!R'` reads 3 bits (31 bits).
* Lengths 1–3, 5–12, 14–19, 21, 23 and 25–27 have none: data that is not read is fatal, and the
  texts of at most 6 symbols read at most 2 bits (`!a!a%`).

All of these agree with Table 2 of the paper.
-/

#guard haltingWordsU2 4 100 == ["%"]
#guard haltingWordsU2 13 100 == ["!a%0", "!a%1"]
#guard haltingWordsU2 20 100 ==
  ["+a,a%", "+a,b%", "+a,0%", "+a,1%", "&a,a%", "&a,b%", "&a,0%", "&a,1%"]
#guard haltingWordsU2 22 100 ==
  ["!a!a%00", "!a!a%01", "!a!a%10", "!a!a%11", "!a!b%00", "!a!b%01", "!a!b%10", "!a!b%11"]
#guard haltingWordsU2 24 100 == ["+a,10%", "+a,11%", "&a,10%", "&a,11%"]
#guard haltingWordsU2 28 100 ==
  ["+a,100%", "+a,101%", "+a,110%", "+a,111%", "=a,1,a%", "=a,1,b%",
   "&a,100%", "&a,101%", "&a,110%", "&a,111%"]
#guard (haltingWordsU2 29 100).length == 72

#guard
  let c := countU2 29 10000
  c.halts.toList ==
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0, 4, 0, 0, 0, 10, 72] &&
  c.unknown.all (· == 0)

/- The same counts from `bruteU2`, which runs every parsed word with `run` and shares only
`feed` with `countU2`, here and up to 44 bits. -/
#guard (bruteU2 29 1000).toList ==
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0, 4, 0, 0, 0, 10, 72]
#guard (bruteU2 44 1000).toList == (countU2 44 10000).halts.toList

/- The explorer's halting mass agrees with `countU2`: a halting word of `k` bits weighs
`2^(r-k)` units of `2^{-r}`. With the check for unreachable `%` only the upper bound moves. -/
def countMass (r : Nat) (c : Counts) : Nat :=
  (c.halts.toList.zipIdx.map fun (n, k) => n * 2 ^ (r - k)).sum

#guard
  let c := countU2 36 10000
  c.unknown.all (· == 0) && (u2TallyPlain 1000 36).halt == countMass 36 c &&
  (u2TallyPlainDead 1000 36).halt == countMass 36 c

/-! ## The potential bound on open text, derived by hand

A key's index is `157 · nregs + m`, with `m = 0` at `idle` and
`m = 1 + 13 · (3 · op + slot) + tok` in an operand, where `op` is `=`, `&`, `+`, `!` = 0–3 and
`tok` is 0 for none, `v + 1` for the name of rank `v`, 11 for a constant other than `0` and
12 for the constant `0`. So there are `9 · 157 = 1413` keys.

The accepted symbols, at the states after:
* the empty text: `%` and the 4 opcodes (5);
* `&`, with no register yet: only `a` (1);
* `&a`: only `,`, since `&a` is not an instruction (1);
* `&a,`: `a`, `b`, `0`, `1` (4);
* `&a,0`: `%` and the 4 opcodes, since `0` takes no more digits (5);
* `&a,1`: `0`, `1`, `%` and the 4 opcodes (7);
* `!a`: `%` and the 4 opcodes (5).

One round of value iteration from `potD = 2^32` everywhere gives `2^28` per accepted symbol.
After two rounds, `&a,0` (one register) has `(potD + 4 · 2 · 2^28) / 16 = 3 · 2^27`: `%` gives
`potD`, and each opcode a key that accepts the two letters `a` and `b`. -/

def acceptedCount (k : PState) : Nat := ((List.finRange 16).filter fun c => (feed k c).isSome).length

#guard allKeys.length == 1413
#guard allKeys.zipIdx.all fun (k, i) => k.kidx == some i
#guard ["", "&", "&a", "&a,", "&a,0", "&a,1", "!a"].map (acceptedCount ∘ stateOf) == [5, 1, 1, 4, 5, 7, 5]
#guard ["", "&", "&a,", "&a,0", "&a,1", "!a"].map (fun s => (stateOf s).kidx) ==
  [some 0, some 40, some 210, some 222, some 221, some 120]
#guard ["", "&", "&a,", "&a,0", "&a,1", "!a"].map (fun s => (mkPotTable 1).potT (stateOf s)) ==
  [5 * 2 ^ 28, 2 ^ 28, 4 * 2 ^ 28, 5 * 2 ^ 28, 7 * 2 ^ 28, 5 * 2 ^ 28]
#guard (mkPotTable 2).potT (stateOf "&a,0") == 3 * 2 ^ 27
/- Data mode, and a state without an index, get the full weight. -/
#guard (mkPotTable 2).potT (stateOf "%") == potD
#guard (mkPotTable 2).potT ⟨[], 9, .idle⟩ == potD
/- The table that is `potD` everywhere is a super-solution (16 symbols at most); the one that is
`0` everywhere is not (`%` alone gives `potD`). -/
#guard (PotTable.mk (Array.replicate 1413 potD)).ok
#guard !(PotTable.mk (Array.replicate 1413 0)).ok
#guard (mkPotTable potRounds).ok

/-! ## Open text, derived by hand

`exploreT … b s` walks 4-bit symbols while at least 4 text bits are left and the data of a
complete program to `b` bits; an open text prefix with `b` bits left counts `2^b`. The 5 symbols
accepted after `!a` are `%` and the 4 opcodes; with 4 bits left, each opcode leaves 0 text bits,
so it counts `1` (`text`), and `!a%` reads past its empty data: `1` still reading (`dhi`).
Below the empty text with 4 bits, `%` halts (`1`) and the 4 opcodes are open. -/

#guard exploreT noDead 100 4 (stateOf "!a") == Tally.ofText 0 4 + .ofData 0 1
#guard exploreT noDead 100 4 PState.init == Tally.ofHalt 1 + .ofText 0 4

/-! ## Data-mode bounds, derived by hand

`dataBound P dbDefault pc regs` bounds `potD · h`, where `h` is the probability that the run from
`(pc, regs)` halts on fair coins; `potD = 2^32`. `prog` is the program of a text. -/

def prog (w : Word) : Program :=
  match decode w with
  | some (P, _) => P
  | none => ⟨#[], 0⟩

/- `!a%` reads one bit and halts: every first bit leads to `%`, where the word may end, so
`h = 1` and the graph has no cycle, so both bounds are exact. -/
#guard dataBound (prog u2!"!a%") dbDefault 0 #[0] == (potD, potD)

/- `!a=a,0,b%` reads until it sees a `1` (`=a,0,b` jumps back to label `b = 0` on a `0`), so
`h = 1`. The lower bound rounds down around the loop: at the read, `x = ⌊(x + potD)/2⌋`, whose
fixed point reached from `0` is `potD - 1`. The upper bound starts at `potD` (every node reaches
`%`) and stays there. -/
#guard dataBound (prog u2!"!a=a,0,b%") dbDefault 0 #[0, 0] == (potD - 1, potD)

/- `&a,10!b=b,1,a%`: `a := 2`, read `b`; on `1`, `=b,1,a` jumps to label 2, itself, forever;
on `0` it falls through to `%`. So `h = 1/2`, exactly: the loop cannot reach `%`, so both
bounds give it `0`, and the read averages `potD` and `0`. -/
#guard dataBound (prog u2!"&a,10!b=b,1,a%") dbDefault 0 #[0, 0] == (potD / 2, potD / 2)

/- From label 1 (the read) with `a = 2`, the same `h = 1/2`. -/
#guard dataBound (prog u2!"&a,10!b=b,1,a%") dbDefault 1 #[2, 0] == (potD / 2, potD / 2)

/- `&a,111!b=b,0,a!b=b,1,c&d,110=d,d,d%`: read `b`; on `0` jump to `%` (label 7, in `a`);
otherwise read `b` again; on `1` jump back to label 0 (in `c`); on `0` set `d := 6` and loop at
`=d,d,d` (label 6) forever. So `h = 1/2 + h/4`, `h = 2/3`: the bounds straddle `2·potD/3`
(`3·lo ≤ 2·potD ≤ 3·hi`) and are a few units apart. -/
#guard
  let (lo, hi) := dataBound (prog u2!"&a,111!b=b,0,a!b=b,1,c&d,110=d,d,d%") dbDefault 0 #[0, 0, 0, 0]
  3 * lo ≤ 2 * potD && 2 * potD ≤ 3 * hi && hi ≤ lo + 4

/- `!a+b,1+c,a=b,c,a%`: read `a`, then `b := b + 1`, `c := c + a`, and jump to label `a` if
`b = c`. On `a = 0`, `b = 1 ≠ 0 = c` falls through to `%`; on `a = 1`, `b = c` always, so it
jumps to label 1 forever. So `h = 1/2`. Past the cap the nodes forget `b = c`, and the upper
bound stays `potD`; `DGraph.relHi` (`relTests > 0`) proves the loop dead with `aDeadD`, which
keeps `c - b = 0`, and the bound is exact. -/
#guard dataBound (prog u2!"!a+b,1+c,a=b,c,a%") dbDefault 0 #[0, 0, 0] == (potD / 2, potD)
#guard dataBound (prog u2!"!a+b,1+c,a=b,c,a%") { dbDefault with relTests := 2, relGate := 1 } 0
  #[0, 0, 0] == (potD / 2, potD / 2)
/- The gate: `hi − lo = potD / 2` at the first node is below `potD / 2^0`. -/
#guard dataBound (prog u2!"!a+b,1+c,a=b,c,a%") { dbDefault with relTests := 2 } 0
  #[0, 0, 0] == (potD / 2, potD)

/- `=a,a,a%`, from label 0, jumps to label `a = 0` forever: `h = 0`, as `deadFrom` shows. -/
#guard dataBound (prog u2!"=a,a,a%") dbDefault 0 #[0] == (0, 0)

/- `DGraph.loIterW` settles a graph component by component, `DGraph.loIterS` sweeps it whole:
from `0`, where both settle, they reach the least fixed point of the same updates, so they
agree. `loAgree` checks it where the sweeps settle within 200 (one more changes nothing). -/
def loAgree (G : DGraph) : Bool :=
  let v0 := Array.replicate G.nodes.size 0
  let s := G.loIterS (fun _ => potD) 200 v0
  (G.loSweepW (fun _ => potD) G.nodes.size s false).2 || G.loIter 200 v0 == s

/-- The graph of `P` from label 0 with the registers `regs`. -/
def graphOf (P : Program) (regs : Array Nat) : DGraph :=
  (bBuild P dbDefault.cap dbDefault.budget (DConf.ofConcrete dbDefault.cap 0 regs)).1

#guard loAgree (graphOf (prog u2!"!a%") #[0])
#guard loAgree (graphOf (prog u2!"!a=a,0,b%") #[0, 0])
#guard loAgree (graphOf (prog u2!"&a,10!b=b,1,a%") #[0, 0])
#guard loAgree (graphOf (prog u2!"&a,111!b=b,0,a!b=b,1,c&d,110=d,d,d%") #[0, 0, 0, 0])

/- A graph whose components are not in the order of the nodes: the cycle `0 ↔ 1` (a read and a
choice) reads the cycle `2 ↔ 4` (two reads, one with an unknown successor `8`); `6` reads `0` and
the choice `5` that loops on itself (value `0`); `3` is `%` and `7` may fail. -/
#guard loAgree ⟨Array.ofFn (n := 8) fun i => { pc := i, regs := #[] },
  #[.read 3 1, .choice [2, 0] false, .read 3 4, .halt, .read 2 8, .choice [5, 3] false,
    .read 5 0, .choice [3] true]⟩

/-- A pseudo-random graph of `n` nodes from `seed` (a linear congruential generator), with
successors up to `n`, the unknown node. Of the 300 below, the sweeps of seed 256 do not settle
within 200. -/
def rndGraph (seed n : Nat) : DGraph := Id.run do
  let mut s := seed * 2654435761 + 1
  let mut ks : Array GKind := #[]
  for _ in [0:n] do
    s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    let r := s / 2 ^ 33
    let a := r / 8 % (n + 1)
    let b := r / 1024 % (n + 1)
    ks := ks.push <| match r % 8 with
      | 0 => .halt
      | 1 | 2 | 3 => .read a b
      | 4 | 5 => .choice [a, b] false
      | 6 => .choice [a] false
      | _ => .choice [a] (r / 2 ^ 20 % 2 == 0)
  return ⟨Array.ofFn (n := n) fun i => { pc := i, regs := #[] }, ks⟩

#guard (List.range 300).all fun s => loAgree (rndGraph s (4 + s % 20))
#guard
  let G := rndGraph 256 20
  (G.loSweepW (fun _ => potD) 20 (G.loIterS (fun _ => potD) 200 (Array.replicate 20 0)) false).2

/-- `rndGraph` with every successor above its node (up to `n`, the unknown node), where
`loAtW` reads only nodes above (`DGraph.loFwd`). -/
def fwdGraph (seed n : Nat) : DGraph :=
  let G := rndGraph seed n
  let up (i j : Nat) : Nat := i + 1 + j % (n - i)
  ⟨G.nodes, G.kinds.mapIdx fun i k => match k with
    | .read a b => .read (up i a) (up i b)
    | .choice js f => .choice (js.map (up i)) f
    | .halt => .halt⟩

/- On these, the one sweep of `DGraph.loIterW` gives what `DGraph.loIterScc` (`scc`) and
`DGraph.loIterS` give. -/
#guard (List.range 300).all fun s =>
  let G := fwdGraph s (4 + s % 20)
  let v0 := Array.replicate G.nodes.size 0
  G.loFwd && G.loIter 200 v0 == G.loIter 200 v0 1 &&
    G.loIter 200 v0 == G.loIterS (fun _ => potD) 200 v0
#guard !(rndGraph 1 20).loFwd

/- The paths of `DGraph.loIterW` give the same values, whether or not the passes settle: the
default (`DGraph.settleGo`, then `sccGo`), `sccGo` alone (`1`), and `sccGo` after the check
for one sweep (`2`), with 200 passes and with 3. -/
def loPathsAgree (G : DGraph) : Bool :=
  let v0 := Array.replicate G.nodes.size 0
  [200, 3].all fun n =>
    G.loIter n v0 == G.loIter n v0 1 && G.loIter n v0 == G.loIter n v0 2

#guard (List.range 300).all fun s =>
  loPathsAgree (rndGraph s (4 + s % 40)) && loPathsAgree (fwdGraph s (4 + s % 20))
#guard loPathsAgree (graphOf (prog u2!"&a,111!b=b,0,a!b=b,1,c&d,110=d,d,d%") #[0, 0, 0, 0])

/- `sortSeg` sorts the entries from `k` on, by insertion up to 32 of them, else by `qsort`. -/
#guard sortSeg #[5, 3, 9, 1, 4] 1 3 == #[5, 1, 3, 9, 4]
#guard sortSeg #[2, 1] 0 2 == #[1, 2]
#guard
  let a := (List.range 40).toArray.map fun i => (i * 7919) % 40
  sortSeg (#[99] ++ a) 1 40 == #[99] ++ (List.range 40).toArray &&
    sortSeg (#[99] ++ a.extract 0 30) 1 30 == #[99] ++ (a.extract 0 30).qsort (· < ·)
#guard (graphOf (prog u2!"!a%") #[0]).loFwd

/- The sweeps of `DGraph.reach` mark the nodes that the search of `DGraph.reachDfs` marks: on the
graphs above, on 300 pseudo-random graphs, and with the nodes of the cycle `2 ↔ 4` killed. -/
def reachAgree (G : DGraph) : Bool := G.reach == G.reachDfs

#guard reachAgree (graphOf (prog u2!"!a=a,0,b%") #[0, 0])
#guard reachAgree (graphOf (prog u2!"&a,111!b=b,0,a!b=b,1,c&d,110=d,d,d%") #[0, 0, 0, 0])
#guard reachAgree (graphOf (prog u2!"=a,a,a%") #[0])
#guard (List.range 300).all fun s => reachAgree (rndGraph s (4 + s % 40))
#guard
  let G : DGraph := ⟨Array.ofFn (n := 8) fun i => { pc := i, regs := #[] },
    #[.read 3 1, .choice [2, 0] false, .read 3 4, .halt, .read 2 8, .choice [5, 3] false,
      .read 5 0, .choice [3] true]⟩
  let G' := G.kill #[false, false, true, false, true]
  reachAgree G && reachAgree G' &&
    G'.reach == #[true, true, false, true, false, true, true, true]

/- The data walk below `!a=a,0,b%` with no data: the run reads past the data at once, at
label 0 with `a = b = 0`, where the table is built. With no bits left it adds the bounds above;
with one bit left they are exact up to rounding (`lo + 1 = hi`), so it stops and adds twice the
bounds. One data node each. -/
#guard exploreDataS noDead potD u2Charger 0 (prog u2!"!a=a,0,b%") 1000 0 [] ==
  Tally.dnode + .ofData (potD - 1) potD
#guard exploreDataS noDead potD u2Charger 0 (prog u2!"!a=a,0,b%") 1000 1 [] ==
  Tally.dnode + .ofData (2 * (potD - 1)) (2 * potD)

/- Below `&a,10!b=b,1,a%` with 3 bits left: the run reads past the data at label 1 with
`a = 2`, where `h = 1/2` exactly, so the walk stops there with `2^3 · potD / 2`. -/
#guard exploreDataS noDead potD u2Charger 0 (prog u2!"&a,10!b=b,1,a%") 1000 3 [] ==
  Tally.dnode + .ofData (4 * potD) (4 * potD)

/- Below `!a%` with the data `0` and no bits left, the run halts: one unit of `2^{-R}`. -/
#guard exploreDataS noDead potD u2Charger 0 (prog u2!"!a%") 1000 0 [false] ==
  Tally.dnode + .ofHalt 1

/- The combined explorer only tightens: at 28 bits it keeps every halting word of
`u2BoundsPlainDead`, and bounds the runs still reading and the open text. -/
#guard
  let (lo, hi) := u2Bounds 1000 28 0 0
  let (lo', hi') := u2BoundsPlainDead 1000 28
  lo' ≤ lo && hi ≤ hi'

/-! ## Jobs, derived by hand

Splitting only the empty text gives one job per accepted first symbol, in code order: `+` (8),
`=` (10), `&` (11), `!` (12) and `%` (13), each with 4 of the 8 bits left. The `%` job reads no
data and halts on the empty data, so its 4 bits of data count `2^4`, in one data node.
Splitting nothing leaves the root as the only job. -/

#guard (u2Jobs [[]] 8).map (fun j => (j.path, j.bits)) ==
  [([8], 4), ([10], 4), ([11], 4), ([12], 4), ([13], 4)]
#guard u2ChunkSum 1000 0 0 8 [[]] 4 1 == ⟨16, 0, 0, 0, 0⟩
#guard ((u2Jobs [[]] 8).drop 4).map (u2JobVal 1000 0 0) == [Tally.dnode + .ofHalt 16]
#guard (u2Jobs [] 8).map (fun j => (j.path, j.bits)) == [([], 8)]
#guard u2JobsFrom 1000 0 0 20 [[], [12], [12, 0]] 0 ==
  u2ChunkSum 1000 0 0 20 [[], [12], [12, 0]] 0 3 + u2JobsFrom 1000 0 0 20 [[], [12], [12, 0]] 3

/-! ## Frozen regression values: 30–52 bits

**Frozen from the implementation, not hand-checked.** Every length is exact (no undecided run),
and every count equals Table 2 of the paper. -/

#guard
  let c := countU2 52 10000
  c.halts.toList.drop 30 ==
    [0, 40, 20, 32, 0, 0, 212, 90, 609, 9, 473, 177, 249, 9, 602, 3513, 765, 5325, 1521, 4829,
     1669, 2037, 9304] &&
  c.unknown.all (· == 0)

end Chaitin.U2.Tests
