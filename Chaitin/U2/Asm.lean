module

public import Chaitin.U2.Syntax
public import Chaitin.U2.Machine

/-!
# An assembler for U2

The source is raw U2 text (`Chaitin.U2.Syntax`) made readable, with no macros, labels or names:

* the text is the U2 symbols `abcdefgh+,=&!%01`, in order. Spaces, tabs, line breaks and
  comments (from `;` to the end of the line) may go between any two symbols, but not inside a
  token: a register name is one run of letters and a constant one run of digits, so a gap between
  two letters or two digits is an error;
* a line whose first word is `data` is a data line: after `data`, the bits `0` and `1`, packed or
  separated by spaces. Data lines come after the `%` that ends the text, and their bits
  concatenate in order. Nothing but data lines, comments and blank lines may follow the `%`.

The parser of `Syntax.lean` is the authority. `assemble` feeds the text to `feed` symbol by symbol,
and at the first symbol that `feed` rejects reports its line and column and, from the parser
state, why (`ErrorKind`). At the end it checks that `decode` of the word (the bits of the text,
then the data) gives back the program and exactly the data. `Assembled.labels` gives, for each
label, its instruction and where it is in the source.
-/

@[expose] public section

namespace Chaitin.U2.Asm

/-- A position in the source: line and column, both from 1. -/
structure Pos where
  /-- The line, from 1. -/
  line : Nat
  /-- The column (in characters), from 1. -/
  col : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Why the source is not a U2 program with its data. -/
inductive ErrorKind where
  /-- A character that is not a U2 symbol, a space or a comment. -/
  | unknownChar (c : Char)
  /-- A space, line break or comment between two letters of a register name. -/
  | splitName
  /-- A space, line break or comment between two digits of a constant. -/
  | splitConst
  /-- A symbol other than `=`, `&`, `+`, `!` or `%` where an instruction starts. -/
  | expectedOpcode (c : Char)
  /-- A register name `name` that is not allowed: `k` registers are in use, so a new one must be
  `next`, the `k + 1`-th name in shortlex order. -/
  | regOrder (name next : String) (k : Nat)
  /-- A letter right after a constant. -/
  | letterAfterConst
  /-- A digit right after a register name. -/
  | digitAfterName
  /-- A constant as operand `k` (from 1) of `op`, which only takes a register there. -/
  | constNotAllowed (op : Op) (k : Nat)
  /-- A constant with a leading zero. -/
  | leadingZero
  /-- Operand `k` (from 1) of `op` is empty. -/
  | missingOperand (op : Op) (k : Nat)
  /-- A `,` after the last operand of `op`. -/
  | tooManyOperands (op : Op)
  /-- `op` ends after `got` operands. -/
  | tooFewOperands (op : Op) (got : Nat)
  /-- A symbol after the `%` that ends the text. -/
  | textAfterHalt
  /-- A data line before the `%`. -/
  | dataBeforeHalt
  /-- A character other than `0` and `1` in a data line. -/
  | badDataChar (c : Char)
  /-- The source ends before the `%`. -/
  | missingHalt
  /-- The parser rejects the symbol `c` for none of the reasons above (not expected to happen). -/
  | rejected (c : Char)
  /-- `decode` does not give back the program and the data (not expected to happen). -/
  | notDecoded
  deriving DecidableEq, Repr

/-- An assembly error: where, and why. -/
structure AsmError where
  /-- The position of the offending symbol, or the end of the source. -/
  pos : Pos
  /-- Why. -/
  kind : ErrorKind
  deriving DecidableEq, Repr

/-- The symbol of an opcode. -/
def opSym : Op → Char
  | .eq => '='
  | .set => '&'
  | .add => '+'
  | .read => '!'

/-- The register name of rank `v - 1` in shortlex order (`v` is the name read as a bijective
base-8 numeral, `a = 1`, …, `h = 8`, `aa = 9`, as in `Tok.name`); `""` for `0`. -/
def regName : Nat → String
  | 0 => ""
  | v + 1 => regName (v / 8) ++ String.singleton (symbols.getD (v % 8) '?')
decreasing_by omega

/-- `n` with its English ordinal suffix. -/
def ordinal (n : Nat) : String :=
  let suf := if n % 100 / 10 == 1 then "th" else
    match n % 10 with
    | 1 => "st"
    | 2 => "nd"
    | 3 => "rd"
    | _ => "th"
  s!"{n}{suf}"

/-- The explanation of an error kind, in U2 terms. -/
def ErrorKind.message : ErrorKind → String
  | .unknownChar c => s!"'{c}' is not a U2 symbol (the symbols are abcdefgh+,=&!%01)"
  | .splitName => "a gap inside a register name: a register name is one run of letters"
  | .splitConst => "a gap inside a constant: a constant is one run of digits"
  | .expectedOpcode c =>
    s!"'{c}' cannot start an instruction: an instruction starts with =, &, + or !, or is %"
  | .regOrder name next k =>
    s!"register {name} used before {next}: the {ordinal (k + 1)} new register must be {next} \
      (new registers take the names a, …, h, aa, ab, … in shortlex order, in order of first use)"
  | .letterAfterConst => "a letter right after a constant: an operand is a register or a constant"
  | .digitAfterName => "a digit right after a register name: an operand is a register or a constant"
  | .constNotAllowed op k =>
    s!"a constant as the {ordinal k} operand of {opSym op}, which must be a register (a constant \
      may only be the 2nd operand of =, & or +)"
  | .leadingZero => "a constant with a leading zero: a constant is 0 or 1 followed by 0s and 1s"
  | .missingOperand op k => s!"the {ordinal k} operand of {opSym op} is missing"
  | .tooManyOperands op => s!"too many operands: {opSym op} takes {op.slots.length}"
  | .tooFewOperands op got => s!"too few operands: {opSym op} takes {op.slots.length}, not {got}"
  | .textAfterHalt => "text after %: the % ends the program text, and only data lines may follow"
  | .dataBeforeHalt => "a data line before %: data lines come after the % that ends the text"
  | .badDataChar c => s!"'{c}' in a data line: a data line holds only the bits 0 and 1"
  | .missingHalt => "the text ends without %: the last instruction of a program is %"
  | .rejected c => s!"the parser rejects '{c}' here"
  | .notDecoded => "decode does not give back this program and data"

/-- `line:col: why`. -/
def AsmError.message (e : AsmError) : String := s!"{e.pos.line}:{e.pos.col}: {e.kind.message}"

/-- Why `feed s c` fails, from the parser state `s`. -/
def explain (s : PState) (c : Code) : ErrorKind :=
  let ch := c.toChar
  match s.mode with
  | .data _ => .textAfterHalt
  | .idle => .expectedOpcode ch
  | .ops op args tok =>
    let k := args.length + 1
    if c.val < 8 then
      match tok with
      | .num _ _ => .letterAfterConst
      | .none => .regOrder (regName (c.val + 1)) (regName (s.nregs + 1)) s.nregs
      | .name v => .regOrder (regName (8 * v + c.val + 1)) (regName (s.nregs + 1)) s.nregs
    else if c.val = 14 ∨ c.val = 15 then
      match tok with
      | .name _ => .digitAfterName
      | .num _ true => .leadingZero
      | _ => if !(op.slots[args.length]?).getD false then .constNotAllowed op k else .rejected ch
    else if c.val = 9 then
      match tok with
      | .none => .missingOperand op k
      | _ => .tooManyOperands op
    else
      match tok with
      | .none => .missingOperand op k
      | _ => if k < op.slots.length then .tooFewOperands op k else .rejected ch

/-! ## Reading the source -/

/-- A piece of the source. -/
inductive Item where
  /-- A text symbol; `gap` when a space, line break or comment comes before it. -/
  | sym (c : Code) (p : Pos) (gap : Bool)
  /-- The word `data` that starts a data line. -/
  | dataLine (p : Pos)
  /-- A data bit. -/
  | bit (b : Bool) (p : Pos)
  /-- A character that cannot be read. -/
  | err (e : AsmError)

/-- The items of the text part of line `n`, from column `col`. -/
def lexText (n : Nat) : Nat → Bool → List Char → List Item
  | _, _, [] => []
  | col, gap, ch :: cs =>
    if ch.isWhitespace then lexText n (col + 1) true cs
    else if symbols.contains ch then .sym (Code.ofChar ch) ⟨n, col⟩ gap :: lexText n (col + 1) false cs
    else [.err ⟨⟨n, col⟩, .unknownChar ch⟩]

/-- The bits of a data line `n`, from column `col`. -/
def lexData (n : Nat) : Nat → List Char → List Item
  | _, [] => []
  | col, ch :: cs =>
    if ch.isWhitespace then lexData n (col + 1) cs
    else if ch == '0' || ch == '1' then .bit (ch == '1') ⟨n, col⟩ :: lexData n (col + 1) cs
    else [.err ⟨⟨n, col⟩, .badDataChar ch⟩]

/-- The items of line `n` (its text without the comment). -/
def lexLine (n : Nat) (cs : List Char) : List Item :=
  let cs := cs.takeWhile (· != ';')
  let ws := (cs.takeWhile Char.isWhitespace).length
  let rest := cs.drop ws
  if rest.take 4 == "data".toList && ((rest.drop 4).head?.all Char.isWhitespace) then
    .dataLine ⟨n, ws + 1⟩ :: lexData n (ws + 5) (rest.drop 4)
  else lexText n 1 true cs

/-- The lines of the source. -/
def lines (src : String) : List String := src.splitOn "\n"

/-- The items of the source, in order. -/
def lex (src : String) : List Item :=
  ((lines src).zipIdx 1).flatMap fun (l, n) => lexLine n l.toList

/-! ## Assembling -/

/-- An instruction of the program, where it is in the source. -/
structure Label where
  /-- Its text, e.g. `=a,0,a`. -/
  text : String
  /-- The position of its first symbol (its opcode, or `%`). -/
  pos : Pos
  /-- The position of its last symbol. -/
  endPos : Pos
  /-- The source lines from `pos.line` to `endPos.line`, without trailing spaces. -/
  source : String
  deriving DecidableEq, Repr, Inhabited

/-- An assembled program. -/
structure Assembled where
  /-- The program text, up to and including `%`. -/
  text : Text
  /-- The data bits. -/
  data : List Bool
  /-- The program, as `decode` gives it. -/
  program : Program
  /-- Label `i` is `labels[i]`, the instruction `program.body[i]`. -/
  labels : Array Label
  deriving Repr

/-- The word of an assembled program: the bits of its text, then its data. -/
def Assembled.word (a : Assembled) : Word := Text.toBits a.text ++ a.data

/-- The length of the word in bits: 4 per symbol, plus the data bits. -/
def Assembled.bits (a : Assembled) : Nat := 4 * a.text.length + a.data.length

/-- The state of the assembler. -/
structure St where
  /-- The parser state after the text so far. -/
  ps : PState
  /-- The text so far, most recent symbol first. -/
  text : List Code
  /-- The labels so far, as text, first and last position. -/
  labels : Array (String × Pos × Pos)
  /-- The data bits so far. -/
  data : Array Bool

/-- Whether a symbol is an opcode or `%`, the first symbol of an instruction. -/
def startsInstr (c : Code) : Bool := (opOf c).isSome || c.val == 13

/-- Whether two symbols are both letters or both digits, the kind of one token. -/
def sameToken (c d : Code) : Option ErrorKind :=
  if c.val < 8 && d.val < 8 then some .splitName
  else if c.val ≥ 14 && d.val ≥ 14 then some .splitConst
  else none

/-- Read the items in order, stopping at the first error. -/
def feedItems : List Item → St → Except AsmError St
  | [], st => .ok st
  | .err e :: _, _ => .error e
  | .dataLine p :: is, st =>
    match st.ps.mode with
    | .data _ => feedItems is st
    | _ => .error ⟨p, .dataBeforeHalt⟩
  | .bit b _ :: is, st => feedItems is { st with data := st.data.push b }
  | .sym c p gap :: is, st => do
    if gap then
      if let some prev := st.text.head? then
        if let some k := sameToken prev c then throw ⟨p, k⟩
    let some ps := feed st.ps c | throw ⟨p, explain st.ps c⟩
    let labels :=
      if startsInstr c then st.labels.push (String.singleton c.toChar, p, p)
      else st.labels.modify (st.labels.size - 1) fun (t, q, _) => (t.push c.toChar, q, p)
    feedItems is { st with ps := ps, text := c :: st.text, labels := labels }

/-- The position just after the end of the source. -/
def endPos (src : String) : Pos :=
  let ls := lines src
  ⟨ls.length, (ls.getLastD "").length + 1⟩

/-- Lines `a` to `b` (from 1) of the source, without trailing spaces. -/
def snippet (ls : Array String) (a b : Nat) : String :=
  "\n".intercalate ((List.range (b + 1 - a)).map fun i =>
    String.ofList ((ls.getD (a + i - 1) "").toList.reverse.dropWhile Char.isWhitespace).reverse)

/-- Assemble a source: the program and its data, or the first error. -/
def assemble (src : String) : Except AsmError Assembled := do
  let st ← feedItems (lex src) ⟨PState.init, [], #[], #[]⟩
  let some (P, _) := st.ps.finish | throw ⟨endPos src, .missingHalt⟩
  let text := st.text.reverse
  let data := st.data.toList
  unless decode (Text.toBits text ++ data) == some (P, data) do throw ⟨endPos src, .notDecoded⟩
  let ls := (lines src).toArray
  let labels := st.labels.map fun (t, p, q) => ⟨t, p, q, snippet ls p.line q.line⟩
  return ⟨text, data, P, labels⟩

end Chaitin.U2.Asm
