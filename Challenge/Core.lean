module

/-!
# The machine U2, for the challenge

A copy of the definitions of `Chaitin/U2/Syntax.lean` and `Chaitin/U2/Machine.lean` (the macro
`u2!` and the executable checks left out), of the types of the results that the bounds and
the counts are computed as, and of the jobs of `u2-run` and how its slices cut them (`Tiles`). Like the project's computational core, it imports nothing, not even
Mathlib, whose instances (for `^` on `Nat`, say) would change the terms. See `Challenge.lean`.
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
          | .num n z =>
            if z then none else some { s with mode := .ops op args (.num (2 * n + d) false) }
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


/-- A configuration of a running program. -/
structure Config where
  /-- The label of the next instruction. -/
  pc : Nat
  /-- The register values; register `r` is `regs[r]`. -/
  regs : Array Nat
  /-- The data bits not yet read. -/
  input : List Bool
  deriving DecidableEq, Repr

/-- The outcome of one step: the next configuration, or one of the final outcomes. -/
inductive Result where
  | next (c : Config)
  | halt
  | fatal
  | eof
  deriving DecidableEq, Repr

/-- The value of register `r` (`0` if out of range). -/
def Config.get (c : Config) (r : Nat) : Nat := c.regs.getD r 0

/-- Set register `r` to `v` (no change if out of range). -/
def Config.put (c : Config) (r v : Nat) : Config := { c with regs := c.regs.setIfInBounds r v }

/-- Move to the next instruction. -/
def Config.adv (c : Config) : Config := { c with pc := c.pc + 1 }

/-- The value of an operand. -/
def Config.val (c : Config) : Arg → Nat
  | .reg r => c.get r
  | .const k => k

/-- Execute instruction `i` of `P`. `=` jumps to the label held in its third register, and a
jump outside the program is `fatal`. -/
def exec (P : Program) (i : Instr) (c : Config) : Result :=
  match i with
  | .eq r x t =>
      if c.get r = c.val x then
        if c.get t < P.body.size then .next { c with pc := c.get t } else .fatal
      else .next c.adv
  | .set r x => .next (c.put r (c.val x)).adv
  | .add r x => .next (c.put r (c.get r + c.val x)).adv
  | .read r =>
      match c.input with
      | [] => .eof
      | b :: bs => .next { (c.put r b.toNat).adv with input := bs }
  | .halt => if c.input = [] then .halt else .fatal

/-- Execute the instruction at `c.pc`; a `pc` outside the program is `fatal`. -/
def step (P : Program) (c : Config) : Result :=
  match P.body[c.pc]? with
  | none => .fatal
  | some i => exec P i c

/-- Run for at most `n` steps. `halt`, `fatal` and `eof` are final. -/
def run (P : Program) : Nat → Config → Result
  | 0, c => .next c
  | n + 1, c =>
    match step P c with
    | .next c' => run P n c'
    | r => r

/-- The initial configuration on data `d`: label 0, every register 0. -/
def Program.start (P : Program) (d : List Bool) : Config :=
  ⟨0, Array.replicate P.nregs 0, d⟩

/-- `w` is a U2 program with its data, and it halts. This is the domain of U2. -/
def Halts (w : Word) : Prop :=
  ∃ P d, decode w = some (P, d) ∧ ∃ n, run P n (P.start d) = .halt


/-! ## The results of the computed bounds and counts (`Tally.lean`, `Count.lean`) -/

/-- The denominator of the combined explorer's weights. -/
@[noinline] def potD : Nat := 2 ^ 32

/-- Weights in units of `2^{-R}` (`halt`, `undec`) and of `2^{-R} / D` (`text`, `dlo`, `dhi`), and
the numbers of nodes visited. -/
structure Tally where
  /-- Halting words. -/
  halt : Nat
  /-- Runs still going after `fuel` steps. -/
  undec : Nat
  /-- Open text leaves. -/
  text : Nat
  /-- The lower charges of the data leaves. -/
  dlo : Nat
  /-- The upper charges of the data leaves. -/
  dhi : Nat
  /-- Text nodes visited. -/
  tnodes : Nat
  /-- Data nodes visited. -/
  dnodes : Nat
  deriving DecidableEq, Repr, Inhabited

/-- What the certificates state of a `Tally`: its weights, without the node counts. -/
structure Weights where
  /-- `Tally.halt`. -/
  halt : Nat
  /-- `Tally.undec`. -/
  undec : Nat
  /-- `Tally.text`. -/
  text : Nat
  /-- `Tally.dlo`. -/
  dlo : Nat
  /-- `Tally.dhi`. -/
  dhi : Nat
  deriving DecidableEq, Repr, Inhabited

instance : Add Weights := ⟨fun a b => ⟨a.halt + b.halt, a.undec + b.undec, a.text + b.text,
  a.dlo + b.dlo, a.dhi + b.dhi⟩⟩

instance : Zero Weights := ⟨⟨0, 0, 0, 0, 0⟩⟩

/-- The weights of a tally, dropping the node counts. -/
def Tally.weights (t : Tally) : Weights := ⟨t.halt, t.undec, t.text, t.dlo, t.dhi⟩

/-- The lower bound, in units of `2^{-R}`, rounding the data leaves down. -/
def Weights.lo (D : Nat) (t : Weights) : Nat := t.halt + t.dlo / D

/-- The upper bound, in units of `2^{-R}`, rounding the open text and the data leaves up. -/
def Weights.hi (D : Nat) (t : Weights) : Nat := t.halt + t.undec + (t.text + t.dhi + D - 1) / D

/-- The result of `countU2`. -/
structure Counts where
  /-- `halts[k]`: halting words of `k` bits. -/
  halts : Array Nat
  /-- `unknown[k]`: runs left undecided at `k` bits; counts from `k` bits on are unproved. -/
  unknown : Array Nat
  /-- The first 20 words left undecided. -/
  samples : Array String
  /-- The most executions of `=` in a halting run. -/
  maxEqs : Nat
  /-- A halting word that executes `=` `maxEqs` times. -/
  maxEqsWord : String
  /-- Halting words that execute `=` more than `longEqs` times. -/
  long : Array String
  deriving Repr

/-- The first `k` lengths with no undecided run: every count below the returned length is
exact. -/
def Counts.exactBelow (r : Counts) : Nat :=
  (r.unknown.toList.findIdx? (· ≠ 0)).getD r.unknown.size

/-! ## The jobs of `u2-run` (`Jobs.lean`, `ParRun.lean`) -/

/-- A job: a text prefix just after a symbol. -/
structure Job where
  /-- The path of symbols from the empty text. -/
  path : List Nat
  /-- The text bits left. -/
  bits : Nat
  /-- The parser state after the path. -/
  state : PState

/-- Whether the slices `(start, count)` cut the jobs `a` to `len - 1` in order, the last one
ending at `len`. -/
def Tiles : List (Nat × Nat) → Nat → Nat → Bool
  | [], a, len => a == len
  | (b, n) :: cs, a, len => b == a && Tiles cs (a + n) len

end Chaitin.U2
