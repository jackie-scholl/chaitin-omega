/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# Syntax of Chaitin's register machine (compressed canonical form)

The machine follows Calude, Dinneen & Shu, *Computing a Glimpse of Randomness*
(Experimental Mathematics 11:3, 2002; arXiv nlin/0112022), §5, except for how data is
encoded. An input to `U` is a bit string: a program text of 7-bit ASCII characters (most
significant bit first), up to and including the first `%`, followed by raw data bits, each
costing one bit. A program of `k` characters with `m` data bits is a word of `7k + m` bits.

The paper instead writes each data bit as the character `0` or `1`, 7 bits per data bit.
That machine is not universal in the algorithmic-information sense: only 48 of the 128
characters are valid, so at most about `48^{L/7} ≈ 2^{0.8 L}` words of length `≤ L` are
programs, while a universal prefix-free machine must give each of the `2^n` strings of length
`n` a halting program of length `n + O(log n)`. So its `Ω` need not be a Chaitin `Ω`. With raw
data bits, a fixed program text can read any self-delimiting input bit by bit and simulate any
prefix-free machine on it, which is the argument that this `U` is universal. Turing
universality is proved in `Chaitin.U.Universal.Turing`, and universality for prefix-free
machines in `Chaitin.U.Universal.AIT`.

Compressed form: no labels, spaces or colons; operands separated by `,`; constants written
in decimal. The 48-symbol alphabet is

  `? ^ @ = # ) ( & ! / % ,`, the digits `0`–`9`, and the letters `a`–`z`.

| text       | meaning                                                         |
|------------|-----------------------------------------------------------------|
| `?L`       | goto `L`                                                        |
| `^R,L`     | `R := ` label of next instruction; goto `L`                     |
| `@R`       | goto the label held in `R`                                      |
| `=R,X,L`   | if `R mod 128 = X mod 128` goto `L`                              |
| `#R,X,L`   | if `R mod 128 ≠ X mod 128` goto `L`                              |
| `)R`       | `R := R / 128`                                                  |
| `(R,X`     | `R := 128 R + X mod 128`; then, if `X` is a register, `X := X / 128` |
| `&R,X`     | `R := X`                                                        |
| `!R`       | read one data bit into `R`                                      |
| `/`        | dump (no-op)                                                    |
| `%`        | halt; must be the last instruction                              |

`X` is a register or a constant `0..127`. The paper's leading run of `&` instructions is
"static" preloading, and the first non-static instruction gets label `0`.

Decisions on points the paper leaves open. With the paper's 7-bit data, these reproduced
Table 1 for 7–42 bits. `Chaitin.U.Tests` checks each of them.
* Registers start at `0`; reading a register before writing it is allowed.
* Canonical register names: the `k`-th distinct register to appear (textually) is the
  `k`-th letter. Multi-character register names are never canonical.
* Numbers have no leading zeros, and constants are at most `127`.
* Labels must name an instruction of the program, else the string is not a program at all.
  Label `0` is the first instruction after the leading run of static `&` instructions.
* `(R,R` is a no-op: the shift-in `R := 128 R + R mod 128` runs first, then the shift-out
  `R := R / 128`.
* The data bits follow `%` as raw bits, one bit each (this departs from the paper), and a run
  must read them exactly.

The parser is a bit-at-a-time state machine (`BState.feedBit`) on top of the
character-at-a-time `feed`, so "no extension of this prefix parses" follows from the parser
failing on the prefix.
-/

namespace Chaitin.U

/-- A 7-bit character. -/
abbrev Code := Fin 128

/-- Program text: a string of 7-bit characters. -/
abbrev Text := List Code

/-- An input to `U`: a bit string. -/
abbrev Word := List Bool

/-! Character codes the parser tests for. They are notations, not definitions, so that `omega`,
`decide` and `simp` see plain numerals. -/

/-- `%`, the halt instruction, which ends the program text. -/
notation "Code.percent" => (37 : Nat)
/-- `,`, which separates operands. -/
notation "Code.comma" => (44 : Nat)
/-- `0`; the digits are `0`–`9`. -/
notation "Code.digit0" => (48 : Nat)
notation "Code.digit9" => (57 : Nat)
/-- `a`; the letters are `a`–`z`. -/
notation "Code.letterA" => (97 : Nat)
notation "Code.letterZ" => (122 : Nat)

def Code.ofChar (c : Char) : Code := ⟨c.toNat % 128, Nat.mod_lt _ (by decide)⟩

def Text.ofString (s : String) : Text := s.toList.map Code.ofChar

/-- `t!"…"` is the program text spelled by an ASCII string. -/
macro:max "t!" s:str : term => `(Text.ofString $s)

def Text.toString (t : Text) : String := String.ofList (t.map fun c => Char.ofNat c.val)

/-- The 7 bits of a character, most significant first. -/
def Code.toBits (c : Code) : Word := (List.range 7).reverse.map fun i => c.val.testBit i

/-- The bit string of a program text, 7 bits per character. -/
def Text.toBits (t : Text) : Word := t.flatMap Code.toBits

/-- `prog!"…"` is the bit string of the program text spelled by an ASCII string. Append the
data bits with `++`, as in `prog!"!a%" ++ [true]`. -/
macro:max "prog!" s:str : term => `(Text.toBits (Text.ofString $s))

/-- Renders a word as its program text up to the first `%`, then the data bits as `0`/`1`.
A trailing partial character is shown in brackets. -/
def Word.toString (w : Word) : String := Id.run do
  let mut out := ""
  let mut acc := 0
  let mut n := 0
  let mut data := false
  for b in w do
    if data then
      out := out.push (if b then '1' else '0')
    else
      acc := 2 * acc + (if b then 1 else 0)
      n := n + 1
      if n = 7 then
        out := out.push (Char.ofNat acc)
        if acc = Code.percent then data := true
        acc := 0
        n := 0
  if n = 0 then return out
  return out ++ "[" ++ String.ofList ((List.range n).reverse.map fun i =>
    if acc.testBit i then '1' else '0') ++ "]"

inductive Operand where
  | reg (r : Nat)
  | const (k : Nat)
  deriving DecidableEq, Repr

inductive Instr where
  | goto (l : Nat)
  | jump (r : Nat) (l : Nat)
  | goback (r : Nat)
  | eq (r : Nat) (x : Operand) (l : Nat)
  | neq (r : Nat) (x : Operand) (l : Nat)
  | right (r : Nat)
  | left (r : Nat) (x : Operand)
  | set (r : Nat) (x : Operand)
  | read (r : Nat)
  | dump
  | halt
  deriving DecidableEq, Repr

/-- Opcodes that take operands. -/
inductive Op where
  | goto | jump | goback | eq | neq | right | left | set | read
  deriving DecidableEq, Repr

/-- What an operand slot accepts. -/
inductive Slot where
  | reg | label | regOrConst
  deriving DecidableEq, Repr

def Op.slots : Op → List Slot
  | .goto => [.label]
  | .jump => [.reg, .label]
  | .goback => [.reg]
  | .eq => [.reg, .regOrConst, .label]
  | .neq => [.reg, .regOrConst, .label]
  | .right => [.reg]
  | .left => [.reg, .regOrConst]
  | .set => [.reg, .regOrConst]
  | .read => [.reg]

/-- A parsed operand before it is given its type. -/
inductive Arg where
  | reg (r : Nat)
  | num (n : Nat)
  deriving DecidableEq, Repr

def Arg.toOperand : Arg → Operand
  | .reg r => .reg r
  | .num n => .const n

def Op.build : Op → List Arg → Option Instr
  | .goto, [.num l] => some (.goto l)
  | .jump, [.reg r, .num l] => some (.jump r l)
  | .goback, [.reg r] => some (.goback r)
  | .eq, [.reg r, x, .num l] => some (.eq r x.toOperand l)
  | .neq, [.reg r, x, .num l] => some (.neq r x.toOperand l)
  | .right, [.reg r] => some (.right r)
  | .left, [.reg r, x] => some (.left r x.toOperand)
  | .set, [.reg r, x] => some (.set r x.toOperand)
  | .read, [.reg r] => some (.read r)
  | _, _ => none

/-- The operand token currently being read. -/
inductive Tok where
  | none
  /-- A number. A leading `0` takes no more digits; `n = 0` only then, since a non-zero first
  digit keeps `n` non-zero. -/
  | num (n : Nat)
  | reg (r : Nat)
  deriving DecidableEq, Repr

inductive Mode where
  /-- Expecting an opcode. -/
  | idle
  /-- Reading operands of `op`; `args` are finished (in order), `tok` is in progress. -/
  | ops (op : Op) (args : List Arg) (tok : Tok)
  /-- After `%`: the data bits read so far. -/
  | data (bits : List Bool)
  deriving DecidableEq, Repr

structure PState where
  /-- Finished instructions, most recent first. -/
  done : List Instr
  /-- Number of distinct registers seen so far. -/
  nregs : Nat
  mode : Mode
  deriving DecidableEq, Repr

def PState.init : PState := ⟨[], 0, .idle⟩

def Code.isDigit (c : Code) : Bool := Code.digit0 ≤ c.val && c.val ≤ Code.digit9
def Code.isLetter (c : Code) : Bool := Code.letterA ≤ c.val && c.val ≤ Code.letterZ

/-- What the first character of an instruction other than `%` stands for. -/
inductive Lead where
  /-- An opcode that takes operands. -/
  | op (o : Op)
  /-- `/`, which takes none. -/
  | dump
  deriving DecidableEq, Repr

def opOf (c : Code) : Option Lead :=
  match c.val with
  | 63 => some (.op .goto)    -- ?
  | 94 => some (.op .jump)    -- ^
  | 64 => some (.op .goback)  -- @
  | 61 => some (.op .eq)      -- =
  | 35 => some (.op .neq)     -- #
  | 41 => some (.op .right)   -- )
  | 40 => some (.op .left)    -- (
  | 38 => some (.op .set)     -- &
  | 33 => some (.op .read)    -- !
  | 47 => some .dump          -- /
  | _ => none

def Tok.finish : Tok → Option Arg
  | .none => Option.none
  | .num n => some (.num n)
  | .reg r => some (.reg r)

/-- Start an instruction from opcode character `c` (`%` is handled by `feed`). -/
def PState.opcode (s : PState) (c : Code) : Option PState :=
  match opOf c with
  | some (.op op) => some { s with mode := .ops op [] .none }
  | some .dump => some { s with done := .dump :: s.done }
  | none => none

/-- Finish the instruction in progress, returning to `idle`. -/
def PState.close (s : PState) : Option PState :=
  match s.mode with
  | .idle => some s
  | .ops op args tok => do
      let a ← tok.finish
      let i ← op.build (args ++ [a])
      some { s with done := i :: s.done, mode := .idle }
  | .data _ => none

/-- Feed one program character to the parser. `none` means no extension parses. After `%` the
input is raw data bits, which `feedBit` reads; no character is accepted there. -/
def feed (s : PState) (c : Code) : Option PState :=
  match s.mode with
  | .data _ => none
  | .idle =>
      if c.val = Code.percent then some { s with done := .halt :: s.done, mode := .data [] }
      else s.opcode c
  | .ops op args tok =>
      let slot := (op.slots[args.length]?).getD .reg
      if c.isDigit then
        let d := c.val - Code.digit0
        match tok with
        | .none =>
            if slot = .reg then none
            else some { s with mode := .ops op args (.num d) }
        | .num n =>
            if n = 0 then none
            else
              let n' := 10 * n + d
              if slot = .regOrConst ∧ 127 < n' then none
              else some { s with mode := .ops op args (.num n') }
        | .reg _ => none
      else if c.isLetter then
        let r := c.val - Code.letterA
        match tok with
        | .none =>
            if slot = .label then none
            else if r < s.nregs then some { s with mode := .ops op args (.reg r) }
            else if r = s.nregs then
              some { s with nregs := s.nregs + 1, mode := .ops op args (.reg r) }
            else none
        | _ => none
      else if c.val = Code.comma then
        match tok.finish with
        | some a =>
            if args.length + 1 < op.slots.length then
              some { s with mode := .ops op (args ++ [a]) .none }
            else none
        | none => none
      else do
        let s' ← s.close
        if c.val = Code.percent then some { s' with done := .halt :: s'.done, mode := .data [] }
        else s'.opcode c

/-- A letter that `feed ps` rejects because it is past the next new register. -/
def PState.badLetter (ps : PState) (c : Code) : Bool := c.isLetter && ps.nregs < c.val - 97

def Instr.labelsOk (n : Nat) : Instr → Bool
  | .goto l | .jump _ l | .eq _ _ l | .neq _ _ l => l < n
  | _ => true

def Operand.isConst : Operand → Bool
  | .const _ => true
  | .reg _ => false

/-- A program. One from `decode` ends in `halt` and uses only registers below `init.size`, but
the structure enforces neither. On a hand-built program, a write to a register past
`init.size` is dropped (`Config.put` uses `setIfInBounds`) and a read of it gives `0`.
`Program.WF` in `Chaitin.U.Universal.Render` states the invariants. -/
structure Program where
  /-- Register values after the static `&` preloading. -/
  init : Array Nat
  /-- Instructions after the static prefix; label `i` is `body[i]`. -/
  body : Array Instr
  deriving DecidableEq, Repr

def Operand.eval (regs : Array Nat) : Operand → Nat
  | .reg r => regs.getD r 0
  | .const k => k

def Instr.isSet : Instr → Bool
  | .set _ _ => true
  | _ => false

def applyStatic (regs : Array Nat) : List Instr → Array Nat
  | [] => regs
  | .set r x :: is => applyStatic (regs.setIfInBounds r (x.eval regs)) is
  | _ :: is => applyStatic regs is

/-- Turn the finished instructions (most recent first) into a program. -/
def buildProgram (done : List Instr) (nregs : Nat) : Option Program :=
  let is := done.reverse
  let static := is.takeWhile Instr.isSet
  let body := is.dropWhile Instr.isSet
  if body.all (Instr.labelsOk body.length) then
    some ⟨applyStatic (Array.replicate nregs 0) static, body.toArray⟩
  else none

def PState.finish (s : PState) : Option (Program × List Bool) :=
  match s.mode with
  | .data bits => (buildProgram s.done s.nregs).map (·, bits)
  | _ => none

/-! ## Reading bits

A word is read one bit at a time. In program mode the bits are collected into 7-bit
characters (most significant first) and each finished character goes to `feed`. After `%`
every bit is a data bit.

A partial character is rejected as soon as no alphabet character starts with its bits
(`viable`), which `feed` would reject anyway. `Chaitin.U.decode_eq_decodeLazy` proves that this
rejects nothing that `feedBitLazy`, which waits for all 7 bits, would accept.
-/

/-- One of the 48 alphabet symbols: the characters `feed` can accept. -/
def Code.inAlphabet (c : Code) : Bool :=
  (opOf c).isSome || c.isDigit || c.isLetter || c.val == Code.comma || c.val == Code.percent

def alphabet : List Code := (List.finRange 128).filter Code.inAlphabet

/-- Some alphabet character starts with the `n` bits whose value is `acc`. -/
def viable (n acc : Nat) : Bool := alphabet.any fun c => c.val >>> (7 - n) == acc

structure BState where
  ps : PState
  /-- In program mode: how many bits of the current character have been read. -/
  n : Nat
  /-- In program mode: the value of those bits. -/
  acc : Nat
  deriving DecidableEq, Repr

def BState.init : BState := ⟨PState.init, 0, 0⟩

/-- Read one bit. `none` means no extension parses. -/
def BState.feedBit (s : BState) (b : Bool) : Option BState :=
  match s.ps.mode with
  | .data bits => some { s with ps := { s.ps with mode := .data (bits ++ [b]) } }
  | _ =>
    let acc := 2 * s.acc + b.toNat
    if s.n + 1 < 7 then
      if viable (s.n + 1) acc then some ⟨s.ps, s.n + 1, acc⟩ else none
    else if h : acc < 128 then (feed s.ps ⟨acc, h⟩).map (⟨·, 0, 0⟩)
    else none

/-- `feedBit` without early rejection: the reference reading of the bit-level syntax. -/
def BState.feedBitLazy (s : BState) (b : Bool) : Option BState :=
  match s.ps.mode with
  | .data bits => some { s with ps := { s.ps with mode := .data (bits ++ [b]) } }
  | _ =>
    let acc := 2 * s.acc + b.toNat
    if s.n + 1 < 7 then some ⟨s.ps, s.n + 1, acc⟩
    else if h : acc < 128 then (feed s.ps ⟨acc, h⟩).map (⟨·, 0, 0⟩)
    else none

def parse (w : Word) : Option BState := w.foldlM BState.feedBit BState.init

def BState.finish (s : BState) : Option (Program × List Bool) := s.ps.finish

/-- Split a word into a program and its data, if it is a canonical compressed program
followed by data bits. -/
def decode (w : Word) : Option (Program × List Bool) := (parse w).bind BState.finish

def decodeLazy (w : Word) : Option (Program × List Bool) :=
  (w.foldlM BState.feedBitLazy BState.init).bind BState.finish

end Chaitin.U
