/-!
# Syntax of Chaitin's register machine (compressed canonical form)

The machine follows Calude, Dinneen & Shu, *Computing a Glimpse of Randomness*
(Experimental Mathematics 11:3, 2002; arXiv nlin/0112022), §5. A program is a string
of 7-bit ASCII characters, so a string of `k` characters is a bit string of length `7k`.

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

`X` is a register or a constant `0..127`. The data bits follow `%` as the ASCII characters
`0` and `1`. The paper's leading run of `&` instructions is "static" preloading, and the
first non-static instruction gets label `0`.

Decisions on points the paper leaves open (checked against Table 1 by `lake exe omega`):
* Registers start at `0`; reading a register before writing it is allowed.
* Canonical register names: the `k`-th distinct register to appear (textually) is the
  `k`-th letter. Multi-character register names are never canonical.
* Numbers have no leading zeros. Labels must name an instruction of the program, else the
  string is not a program at all.

The parser is a character-at-a-time state machine (`feed`), so "no extension of this prefix
parses" follows from `feed` failing on the prefix.
-/

namespace Chaitin

/-- A 7-bit character. -/
abbrev Code := Fin 128

/-- A string of 7-bit characters; `w` stands for the bit string of length `7 * w.length`. -/
abbrev Word := List Code

def Code.ofChar (c : Char) : Code := ⟨c.toNat % 128, Nat.mod_lt _ (by decide)⟩

/-- `w!"..."`-style helper: the word spelled by an ASCII string. -/
def Word.ofString (s : String) : Word := s.toList.map Code.ofChar

/-- `w!"…"` is the word spelled by an ASCII string. -/
macro:max "w!" s:str : term => `(Word.ofString $s)

def Word.toString (w : Word) : String := String.ofList (w.map fun c => Char.ofNat c.val)

/-- The bit string a word stands for (7 bits per character, most significant first). -/
def Word.toBits (w : Word) : List Bool :=
  w.flatMap fun c => (List.range 7).reverse.map fun i => c.val.testBit i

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
  | num (n : Nat) (zero : Bool)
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

def Code.isDigit (c : Code) : Bool := 48 ≤ c.val && c.val ≤ 57
def Code.isLetter (c : Code) : Bool := 97 ≤ c.val && c.val ≤ 122

def opOf (c : Code) : Option (Option Op) :=
  match c.val with
  | 63 => some (some .goto)    -- ?
  | 94 => some (some .jump)    -- ^
  | 64 => some (some .goback)  -- @
  | 61 => some (some .eq)      -- =
  | 35 => some (some .neq)     -- #
  | 41 => some (some .right)   -- )
  | 40 => some (some .left)    -- (
  | 38 => some (some .set)     -- &
  | 33 => some (some .read)    -- !
  | 47 => some none            -- /
  | _ => none

def Tok.finish : Tok → Option Arg
  | .none => Option.none
  | .num n _ => some (.num n)
  | .reg r => some (.reg r)

/-- Start an instruction from opcode character `c` (`%` is handled by `feed`). -/
def PState.opcode (s : PState) (c : Code) : Option PState :=
  match opOf c with
  | some (some op) => some { s with mode := .ops op [] .none }
  | some none => some { s with done := .dump :: s.done }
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

def bitOf (c : Code) : Option Bool :=
  if c.val = 48 then some false else if c.val = 49 then some true else none

/-- Feed one character to the parser. `none` means no extension parses. -/
def feed (s : PState) (c : Code) : Option PState :=
  match s.mode with
  | .data bits => (bitOf c).map fun b => { s with mode := .data (bits ++ [b]) }
  | .idle =>
      if c.val = 37 then some { s with done := .halt :: s.done, mode := .data [] }
      else s.opcode c
  | .ops op args tok =>
      let slot := (op.slots[args.length]?).getD .reg
      if c.isDigit then
        let d := c.val - 48
        match tok with
        | .none =>
            if slot = .reg then none
            else some { s with mode := .ops op args (.num d (d == 0)) }
        | .num n z =>
            if z then none
            else
              let n' := 10 * n + d
              if slot = .regOrConst ∧ 127 < n' then none
              else some { s with mode := .ops op args (.num n' false) }
        | .reg _ => none
      else if c.isLetter then
        let r := c.val - 97
        match tok with
        | .none =>
            if slot = .label then none
            else if r < s.nregs then some { s with mode := .ops op args (.reg r) }
            else if r = s.nregs then
              some { s with nregs := s.nregs + 1, mode := .ops op args (.reg r) }
            else none
        | _ => none
      else if c.val = 44 then
        match tok.finish with
        | some a =>
            if args.length + 1 < op.slots.length then
              some { s with mode := .ops op (args ++ [a]) .none }
            else none
        | none => none
      else do
        let s' ← s.close
        if c.val = 37 then some { s' with done := .halt :: s'.done, mode := .data [] }
        else s'.opcode c

def Instr.labelsOk (n : Nat) : Instr → Bool
  | .goto l | .jump _ l | .eq _ _ l | .neq _ _ l => l < n
  | _ => true

def Operand.isConst : Operand → Bool
  | .const _ => true
  | .reg _ => false

structure Program where
  /-- Register values after the static `&` preloading. -/
  init : Array Nat
  /-- Instructions after the static prefix; label `i` is `body[i]`. The last is `halt`. -/
  body : Array Instr
  deriving DecidableEq, Repr

def Operand.eval (regs : Array Nat) : Operand → Nat
  | .reg r => regs.getD r 0
  | .const k => k

def isSet : Instr → Bool
  | .set _ _ => true
  | _ => false

def applyStatic (regs : Array Nat) : List Instr → Array Nat
  | [] => regs
  | .set r x :: is => applyStatic (regs.setIfInBounds r (x.eval regs)) is
  | _ :: is => applyStatic regs is

/-- Turn the finished instructions (most recent first) into a program. -/
def buildProgram (done : List Instr) (nregs : Nat) : Option Program :=
  let is := done.reverse
  let static := is.takeWhile isSet
  let body := is.dropWhile isSet
  if body.all (Instr.labelsOk body.length) then
    some ⟨applyStatic (Array.replicate nregs 0) static, body.toArray⟩
  else none

def PState.finish (s : PState) : Option (Program × List Bool) :=
  match s.mode with
  | .data bits => (buildProgram s.done s.nregs).map (·, bits)
  | _ => none

def parseState (w : Word) : Option PState := w.foldlM feed PState.init

/-- Split a word into a program and its data, if it is a canonical compressed program. -/
def decode (w : Word) : Option (Program × List Bool) := (parseState w).bind PState.finish

end Chaitin
