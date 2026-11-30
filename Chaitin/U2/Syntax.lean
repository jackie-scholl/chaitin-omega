module

/-!
# Syntax of the machine U2 of Calude & Dinneen (2007)

C. S. Calude, M. J. Dinneen, *Exact Approximations of Omega Numbers*, Int. J. Bifurcation and
Chaos 17(6) (2007), 1937–1954, doi:10.1142/S0218127407018130; CDMTCS report 293 (2006), §3
and §6.

The alphabet has 16 symbols, 4 bits each:

  `a b c d e f g h + , = & ! % 0 1`

(the paper's list prints `i` where `+` belongs). Every 4-bit code is a symbol, so the choice of
codes does not affect counts or Ω; here code `i` is the `i`-th symbol of that list. A word is a
program text, up to and including its only `%`, followed by raw data bits, so a text of `k`
symbols with `m` data bits is a word of `4k + m` bits.

| text        | meaning                                                                  |
|-------------|--------------------------------------------------------------------------|
| `=R1,X,R3`  | if `R1 = X` (full values) go to the instruction whose label is the value of `R3`, else to the next one. A label past the `%` is an illegal branch, which is final and not a halt |
| `&R1,X`     | `R1 := X`                                                                |
| `+R1,X`     | `R1 := R1 + X`                                                           |
| `!R1`       | `R1 :=` the next data bit; reading past the data is `eof`                |
| `%`         | halt; it is the last instruction, and halting with unread data is `fatal` |

`R1`, `R3` are registers and `X` is a register or a binary constant `0` or `1(0|1)*`.
Instructions are labelled `0, 1, …` in order, `%` included, and there are no separators between
instructions.

Decisions on points the paper leaves open, with the evidence from Table 2 (lengths in bits;
the derivations are in `ChaitinTest/U2/Basic.lean`):
* Registers start at `0`, and a register may be read before it is written. Evidence: 20 bits
  has 8 halting words only if `&a,b%` and `+a,b%` are programs.
* A register name is a nonempty string over `a`–`h`, and the `k`-th distinct register to appear
  (textually, operands left to right) must be the `k`-th name in *shortlex* order `a, …, h, aa,
  ab, …, hh, aaa, …`. The paper says "lexicographic", but read literally `b` would need `aa,
  aaa, …` first. Evidence: 24 bits has 4 (`&a,10% &a,11% +a,10% +a,11%`) only if `&a,aa%` and
  `+a,aa%` are illegal. Only single letters (8 registers) gives the same counts below 80 bits:
  an instruction has at least two symbols per register it names, so a ninth register needs at
  least 20 symbols; Table 2 cannot tell the two apart, since it is exact only to 61.
* `R3` is a register, not a constant, although the paper's example program contains
  `=a,a,10`. Evidence: 28 bits has 10; with constant targets `=a,1,0% =a,0,1% =a,a,1% =a,b,1%`
  and `=a,1,1%` would halt as well, giving 15. The paper's list of the ten prefixes of 61 bits
  (`!a=a,0,a%0…` and so on) also only makes sense with `R3` a register.
* Jumping to the label of `%` halts (it is an instruction); a larger label is an illegal branch.
* Constants have no leading zeros (`0` alone is allowed), and have no upper bound.
* The data must be read exactly: halting with unread data is not a halt.

The parser is a symbol-at-a-time state machine (`feed`) under a bit-at-a-time one
(`BState.feedBit`, through `BState.feedProg` in program text). A register name is rejected as soon as it can no longer become an allowed
name, and a partial symbol as soon as no symbol with those leading bits is accepted, so "no
extension of this prefix parses" follows from the parser failing on the prefix.
-/

@[expose] public section

namespace Chaitin.U2

/-- A 4-bit symbol. -/
abbrev Code := Fin 16

/-- Program text. -/
abbrev Text := List Code

/-- An input to U2: a bit string. -/
abbrev Word := List Bool

/-- The symbols, in code order. -/
def symbols : List Char := "abcdefgh+,=&!%01".toList

/-- The character that spells a symbol. -/
def Code.toChar (c : Code) : Char := symbols.getD c.val '?'

/-- The symbol a character spells; a character outside the alphabet becomes code 0. -/
def Code.ofChar (c : Char) : Code :=
  match symbols.idxOf? c with
  | some i => ⟨i % 16, Nat.mod_lt _ (by decide)⟩
  | none => 0

/-- The text spelled by a string, character by character (see `Code.ofChar`). -/
def Text.ofString (s : String) : Text := s.toList.map Code.ofChar

/-- The string that spells a text. -/
def Text.toString (t : Text) : String := String.ofList (t.map Code.toChar)

/-- The 4 bits of a symbol, most significant first. -/
def Code.toBits (c : Code) : Word := (List.range 4).reverse.map fun i => c.val.testBit i

/-- The bits of a text: 4 per symbol. -/
def Text.toBits (t : Text) : Word := t.flatMap Code.toBits

/-- `symbols` for the macro `u2!`, which runs at compile time and so can only call `meta` code. -/
private meta def metaSymbols : List Char := "abcdefgh+,=&!%01".toList

example : metaSymbols = symbols := rfl

/-- `u2!"…"` is the bit string of the U2 text spelled by a string. Append data bits with `++`.
A character outside the alphabet is an error, not code 0 as in `Code.ofChar`. -/
macro:max "u2!" s:str : term => do
  match s.getString.toList.find? (· ∉ metaSymbols) with
  | some c => Lean.Macro.throwErrorAt s s!"u2!: '{c}' is not a U2 symbol"
  | none => `(Text.toBits (Text.ofString $s))

/-- An operand: register `r` (the `r + 1`-th name in shortlex order) or a constant. -/
inductive Arg where
  | reg (r : Nat)
  | const (k : Nat)
  deriving DecidableEq, Repr, Hashable

/-- A U2 instruction; `halt` is the `%` that ends the program text. -/
inductive Instr where
  /-- `=R1,X,R3` -/
  | eq (r : Nat) (x : Arg) (t : Nat)
  /-- `&R1,X` -/
  | set (r : Nat) (x : Arg)
  /-- `+R1,X` -/
  | add (r : Nat) (x : Arg)
  /-- `!R1` -/
  | read (r : Nat)
  | halt
  deriving DecidableEq, Repr

/-- The opcodes that take operands (`=`, `&`, `+`, `!`). -/
inductive Op where
  | eq | set | add | read
  deriving DecidableEq, Repr

/-- Every `Op`. -/
def allOps : List Op := [.eq, .set, .add, .read]

/-- `true` for a slot that also takes a constant. -/
def Op.slots : Op → List Bool
  | .eq => [false, true, false]
  | .set | .add => [false, true]
  | .read => [false]

/-- The instruction of an opcode and its finished operands, if the target slots are registers. -/
def Op.build : Op → List Arg → Option Instr
  | .eq, [.reg r, x, .reg t] => some (.eq r x t)
  | .set, [.reg r, x] => some (.set r x)
  | .add, [.reg r, x] => some (.add r x)
  | .read, [.reg r] => some (.read r)
  | _, _ => none

/-- The operand being read. A name is kept as its shortlex rank plus one, `v`, which is its
value as a bijective base-8 numeral (`a = 1`, …, `h = 8`, `aa = 9`); a constant as its value and
whether it is the single digit `0`. -/
inductive Tok where
  | none
  | name (v : Nat)
  | num (n : Nat) (zero : Bool)
  deriving DecidableEq, Repr

/-- What the parser is reading. -/
inductive Mode where
  /-- Expecting an opcode or `%`. -/
  | idle
  /-- Reading the operands of `op`: `args` are finished, `tok` is in progress. -/
  | ops (op : Op) (args : List Arg) (tok : Tok)
  /-- After `%`: the data bits read so far. -/
  | data (bits : List Bool)
  deriving DecidableEq, Repr

/-- The state of the symbol-level parser. -/
structure PState where
  /-- Finished instructions, most recent first. -/
  done : List Instr
  /-- Number of distinct registers so far; they are the first `nregs` names in shortlex order. -/
  nregs : Nat
  /-- What is being read. -/
  mode : Mode
  deriving DecidableEq, Repr

/-- The parser before any symbol: nothing finished, no registers, expecting an opcode. -/
def PState.init : PState := ⟨[], 0, .idle⟩

instance : Inhabited PState := ⟨PState.init⟩

/-- The opcode a symbol stands for (`=`, `&`, `+`, `!`), if any. -/
def opOf (c : Code) : Option Op :=
  match c.val with
  | 10 => some .eq
  | 11 => some .set
  | 8 => some .add
  | 12 => some .read
  | _ => none

/-- Finish the token: a register (registering it if it is the next new name) or a constant. -/
def finishTok (nregs : Nat) : Tok → Option (Arg × Nat)
  | .none => none
  | .name v => some (.reg (v - 1), if v = nregs + 1 then nregs + 1 else nregs)
  | .num n _ => some (.const n, nregs)

/-- Finish the instruction in progress (`s.mode` must be `ops`), returning to `idle`. -/
def PState.close (s : PState) : Option PState :=
  match s.mode with
  | .ops op args tok => do
      let (a, n) ← finishTok s.nregs tok
      let i ← op.build (args ++ [a])
      some { done := i :: s.done, nregs := n, mode := .idle }
  | _ => none

/-- An opcode or `%` in `idle`. -/
def PState.start (s : PState) (c : Code) : Option PState :=
  if c.val = 13 then some { s with done := .halt :: s.done, mode := .data [] }
  else (opOf c).map fun op => { s with mode := .ops op [] .none }

/-- Feed one symbol of program text. `none` means no extension parses. -/
def feed (s : PState) (c : Code) : Option PState :=
  match s.mode with
  | .data _ => none
  | .idle => s.start c
  | .ops op args tok =>
      let constOk := (op.slots[args.length]?).getD false
      if c.val < 8 then
        -- A letter. A name `p` can still become an allowed name iff `p` itself is one (in
        -- shortlex order `p` comes before its extensions), that is iff its rank is at most
        -- `nregs`.
        let v := match tok with
          | .none => some (c.val + 1)
          | .name v => some (8 * v + c.val + 1)
          | .num _ _ => none
        match v with
        | some v => if v ≤ s.nregs + 1 then some { s with mode := .ops op args (.name v) }
                    else none
        | none => none
      else if c.val = 14 ∨ c.val = 15 then
        let d := c.val - 14
        if !constOk then none
        else match tok with
          | .none => some { s with mode := .ops op args (.num d (d == 0)) }
          | .num n z => if z then none else some { s with mode := .ops op args (.num (2 * n + d) false) }
          | .name _ => none
      else if c.val = 9 then
        match finishTok s.nregs tok with
        | some (a, n) =>
            if args.length + 1 < op.slots.length then
              some { s with nregs := n, mode := .ops op (args ++ [a]) .none }
            else none
        | none => none
      else do
        let s' ← s.close
        s'.start c

/-- A parsed U2 program. -/
structure Program where
  /-- Label `i` is `body[i]`; the last instruction is `halt`. -/
  body : Array Instr
  /-- Number of distinct registers it uses. -/
  nregs : Nat
  deriving DecidableEq, Repr

/-- The program and the data bits read so far, once the parser is past `%`. -/
def PState.finish (s : PState) : Option (Program × List Bool) :=
  match s.mode with
  | .data bits => some (⟨s.done.reverse.toArray, s.nregs⟩, bits)
  | _ => none

/-! ## Reading bits -/

/-- The state of the bit-level parser. -/
structure BState where
  /-- The symbol-level parser state. -/
  ps : PState
  /-- In program mode: how many bits of the current symbol have been read (`0`–`3`). -/
  n : Nat
  /-- Their value. -/
  acc : Nat
  deriving DecidableEq, Repr

/-- The bit parser before any bit. -/
def BState.init : BState := ⟨PState.init, 0, 0⟩

/-- Some symbol whose first `n` bits have value `acc` is accepted by `feed s`. -/
def viable (s : PState) (n acc : Nat) : Bool :=
  (List.finRange 16).any fun c => c.val >>> (4 - n) == acc && (feed s c).isSome

/-- Read one bit of program text: collect 4 bits, then `feed` the symbol. -/
def BState.feedProg (s : BState) (b : Bool) : Option BState :=
  if s.n + 1 < 4 then
    (if viable s.ps (s.n + 1) (2 * s.acc + b.toNat) then
      some ⟨s.ps, s.n + 1, 2 * s.acc + b.toNat⟩ else none)
  else if h : 2 * s.acc + b.toNat < 16 then (feed s.ps ⟨_, h⟩).map (⟨·, 0, 0⟩) else none

/-- Read one bit. `none` means no extension parses. -/
def BState.feedBit (s : BState) (b : Bool) : Option BState :=
  match s.ps.mode with
  | .data bits => some { s with ps := { s.ps with mode := .data (bits ++ [b]) } }
  | _ => s.feedProg b

/-- Feed every bit of a word; `none` if some prefix has no parsing extension. -/
def parse (w : Word) : Option BState := w.foldlM BState.feedBit BState.init

/-- Split a word into a program and its data, if it is a U2 program followed by data bits. -/
def decode (w : Word) : Option (Program × List Bool) := (parse w).bind (·.ps.finish)

end Chaitin.U2
