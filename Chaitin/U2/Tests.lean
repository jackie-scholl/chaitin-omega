import Chaitin.U2.Count
import Chaitin.U2.Explore
import Chaitin.U2.Potential
import Chaitin.U2.Jobs
import Chaitin.U2.DataBound

/-!
# Tests for U2

Hand-checked examples of U2's semantics (`Chaitin.U2.Syntax`), checked by `lake build`. A word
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
  | some (P, _) => aDead P aBudget 0 (Array.replicate P.nregs 0)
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

#guard (countU2 29 10000).halts.toList ==
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0, 4, 0, 0, 0, 10, 72]
#guard (countU2 29 10000).unknown.all (· == 0)

/- The same counts from `bruteU2`, which runs every parsed word with `run` and shares only
`feed` with `countU2`. -/
#guard (bruteU2 29 1000).toList ==
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0, 4, 0, 0, 0, 10, 72]

/- The explorer's halting mass agrees with `countU2`: a halting word of `k` bits weighs
`2^(r-k)` units of `2^{-r}`. With the check for unreachable `%` only the upper bound moves. -/
def countMass (r : Nat) : Nat :=
  ((countU2 r 10000).halts.toList.zipIdx.map fun (n, k) => n * 2 ^ (r - k)).sum

#guard (countU2 36 10000).unknown.all (· == 0)
#guard (u2Tally 1000 36).halt == countMass 36
#guard (u2TallyDead 1000 36).halt == countMass 36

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

def stateOf (s : String) : PState := ((parse (Text.ofString s).toBits).map (·.ps)).getD PState.init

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

/-! ## The data margin, derived by hand

`exploreTP … k b s` walks 4-bit symbols while at least 4 text bits are left and the data of a
complete program to `b + k` bits; a unit is `2^{-(r+k)}`. With the potential `1` everywhere an
open text prefix with `b` bits left counts `2^(b+k)`. The 5 symbols accepted after `!a` are `%`
and the 4 opcodes; with 4 bits left, each opcode leaves 0 text bits, so it counts `2^k`.
* `!a%` with `k = 0` reads past its empty data: `1` still reading. With `k = 1` both data bits
  halt (`2`), and with `k = 2` all four 2-bit extensions halt (`4`), though only 1 bit is read:
  each counts `2^{k-1}`.
* `!a!a%` reads 2 bits: with `k = 1` both 1-bit prefixes still read (`2`); with `k = 2` all four
  halt (`4`).
* The empty text with 4 bits: `%` halts with every one of the `2^k` data extensions counted
  (it reads nothing, and the word `%` weighs `2^k` units), and the 4 opcodes are open. -/

def noDead : DeadCheck := fun _ _ _ => false

#guard exploreTP noDead 100 (fun _ => 1) 0 4 (stateOf "!a") == ⟨0, 4, 1, 0⟩
#guard exploreTP noDead 100 (fun _ => 1) 1 4 (stateOf "!a") == ⟨2, 8, 0, 0⟩
#guard exploreTP noDead 100 (fun _ => 1) 2 4 (stateOf "!a") == ⟨4, 16, 0, 0⟩
#guard exploreTP noDead 100 (fun _ => 1) 1 4 (stateOf "!a!a") == ⟨0, 8, 2, 0⟩
#guard exploreTP noDead 100 (fun _ => 1) 2 4 (stateOf "!a!a") == ⟨4, 16, 0, 0⟩
#guard exploreTP noDead 100 (fun _ => 1) 3 4 PState.init == ⟨8, 32, 0, 0⟩
/- `k = 0` is the cut of `u2BoundsPot`. -/
#guard u2BoundsPotK 1000 20 0 == u2BoundsPot 1000 20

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

/- `=a,a,a%`, from label 0, jumps to label `a = 0` forever: `h = 0`, as `deadFrom` shows. -/
#guard dataBound (prog u2!"=a,a,a%") dbDefault 0 #[0] == (0, 0)

/- The explorer below `!a=a,0,b%` with no data: the run reads past the data at once, at
label 0 with `a = b = 0`. With no bits left it adds the bounds above; with one bit left the
table built there is exact up to rounding (`hi ≤ lo + 1`), so it stops and adds twice the
bounds. -/
#guard exploreDBS noDead (fun P pc regs => mkTable P dbDefault pc regs) dbLazy
  (prog u2!"!a=a,0,b%") 1000 0 [] == ⟨0, 0, 0, 0, potD - 1, potD⟩
#guard exploreDBS noDead (fun P pc regs => mkTable P dbDefault pc regs) dbLazy
  (prog u2!"!a=a,0,b%") 1000 1 [] == ⟨0, 0, 0, 0, 2 * (potD - 1), 2 * potD⟩

/- Below `&a,10!b=b,1,a%` with 3 bits left: the run reads past the data at label 1 with
`a = 2`, where `h = 1/2` exactly, so the explorer stops there with `2^3 · potD / 2`. -/
#guard exploreDBS noDead (fun P pc regs => mkTable P dbDefault pc regs) dbLazy
  (prog u2!"&a,10!b=b,1,a%") 1000 3 [] == ⟨0, 0, 0, 0, 4 * potD, 4 * potD⟩

/- Below `!a%` with the data `0` and no bits left, the run halts: one unit of `2^{-R}`. -/
#guard exploreDBS noDead (fun P pc regs => mkTable P dbDefault pc regs) dbLazy
  (prog u2!"!a%") 1000 0 [false] == ⟨1, 0, 0, 0, 0, 0⟩

/- The data-mode bounds only tighten: at 28 bits they keep every halting word of
`u2BoundsPot` and bound the 41 units still reading (`u2-bounds 28`). -/
#guard
  let (lo, hi) := u2BoundsPotB 1000 28 0
  let (lo', hi') := u2BoundsPot 1000 28
  lo' ≤ lo && hi ≤ hi'

/-! ## Jobs, derived by hand

Splitting only the empty text gives one job per accepted first symbol, in code order: `+` (8),
`=` (10), `&` (11), `!` (12) and `%` (13), each with 4 of the 8 bits left. The `%` job reads no
data and halts on the empty data; with `k = 0` its 4 bits of data margin make it count `2^4`.
Splitting nothing leaves the root as the only job. -/

#guard (u2Jobs [[]] 8).map (fun j => (j.1, j.2.1)) ==
  [([8], 4), ([10], 4), ([11], 4), ([12], 4), ([13], 4)]
#guard u2ChunkSum 1000 0 8 [[]] 4 1 == ⟨16, 0, 0, 0⟩
#guard (u2Jobs [] 8).map (fun j => (j.1, j.2.1)) == [([], 8)]
#guard u2JobsFrom 1000 2 20 [[], [12], [12, 0]] 0 == u2TallyPotK 1000 20 2
#guard u2JobsFrom 1000 2 20 [[], [12], [12, 0]] 0 ==
  u2ChunkSum 1000 2 20 [[], [12], [12, 0]] 0 3 + u2JobsFrom 1000 2 20 [[], [12], [12, 0]] 3

/-! ## Frozen regression values: 30–52 bits

**Frozen from the implementation, not hand-checked.** Every length is exact (no undecided run),
and every count equals Table 2 of the paper. -/

#guard ((countU2 52 10000).halts.toList.drop 30) ==
  [0, 40, 20, 32, 0, 0, 212, 90, 609, 9, 473, 177, 249, 9, 602, 3513, 765, 5325, 1521, 4829,
   1669, 2037, 9304]
#guard (countU2 52 10000).unknown.all (· == 0)

end Chaitin.U2.Tests
