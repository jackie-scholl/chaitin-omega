module

public import Chaitin.U2.Syntax
public import Chaitin.U2.Machine

/-!
# An assembler for U2

The source is raw U2 text (`Chaitin.U2.Syntax`) made readable, with no macros or names except
named labels:

* the text is the U2 symbols `abcdefgh+,=&!%01`, in order. Spaces, tabs, line breaks and
  comments (from `;` to the end of the line) may go between any two symbols, but not inside a
  token: a register name is one run of letters and a constant one run of digits, so a gap between
  two letters or two digits is an error;
* a line whose first word is `data` is a data line: after `data`, the bits `0` and `1`, packed or
  separated by spaces. Data lines come after the `%` that ends the text, and their bits
  concatenate in order. Nothing but data lines, comments and blank lines may follow the `%`;
* `name:` names the label of the instruction that follows it, on the same line or a later one
  (`%` included), and `@name` stands for that label as a binary constant, wherever a constant may
  be: the 2nd operand of `=`, `&` or `+`. A name is a letter or `_`, then letters, digits and `_`;
  the `:` is what makes it a name, so `abc:` is a name and not registers. To jump to a named
  label, load it into a register first: `&d,@loop` … `=a,a,d`. A reference may come before the
  name's definition. Names are only in the source: the text and the word are those of the
  program with the constants written out.

The parser of `Syntax.lean` is the authority. `assemble` first finds the label of each name (the
instructions before its definition), then feeds the text to `feed` symbol by symbol, with each
`@name` written out as its digits, and at the first symbol that `feed` rejects reports its line
and column and, from the parser state, why (`ErrorKind`). At the end it checks that `decode` of
the word (the bits of the text, then the data) gives back the program and exactly the data.
`Assembled.labels` gives, for each label, its instruction, its names and where it is in the
source.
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
  /-- A label name `s` that is not a letter or `_` then letters, digits and `_` (`""` for a `:`
  or `@` without a name). -/
  | badName (s : String)
  /-- `@name` with no definition `name:`. -/
  | undefinedName (name : String)
  /-- A second definition of `name`; the first is at `first`. -/
  | nameTwice (name : String) (first : Pos)
  /-- A definition `name:` after the `%`. -/
  | nameAfterHalt (name : String)
  /-- A definition `name:` inside an instruction. -/
  | nameInsideInstr (name : String)
  /-- `@name` as operand `k` (from 1) of `op`, which only takes a register there. -/
  | nameAsRegister (name : String) (op : Op) (k : Nat)
  /-- `@name` that is not a whole operand. -/
  | misplacedRef (name : String)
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
  | .badName s =>
    let rule := "a label name is a letter or _, then letters, digits and _"
    if s.isEmpty then s!"a label without a name: {rule}" else s!"'{s}' is not a label name: {rule}"
  | .undefinedName n => s!"@{n}: no label is named {n} (name one with {n}: before its instruction)"
  | .nameTwice n q => s!"label {n} named twice: it is already defined at {q.line}:{q.col}"
  | .nameAfterHalt n =>
    s!"label {n} after %: a name is for an instruction, and only data lines may follow %"
  | .nameInsideInstr n =>
    s!"label {n} inside an instruction: a name goes before an instruction, or alone on a line \
      before it"
  | .nameAsRegister n op k =>
    s!"@{n} as the {ordinal k} operand of {opSym op}, which must be a register: @{n} is a \
      constant, so load it into a register first (e.g. &d,@{n}) and use the register"
  | .misplacedRef n =>
    s!"@{n} is a constant, so it must be a whole operand: the 2nd operand of =, & or +"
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
  /-- A label name defined, `name:`. -/
  | name (s : String) (p : Pos)
  /-- A reference `@name`. -/
  | ref (s : String) (p : Pos)
  /-- A character that cannot be read. -/
  | err (e : AsmError)

/-- Whether a character may be in a label name. -/
def isNameChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- Whether a run of name characters is a label name: it does not start with a digit. -/
def isName (s : List Char) : Bool := s.head?.any fun c => c.isAlpha || c == '_'

/-- The run of name characters at the start, if a `:` follows it: a definition `name:`. -/
def nameDef? (cs : List Char) : Option (List Char) :=
  let nm := cs.takeWhile isNameChar
  if !nm.isEmpty && (cs.dropWhile isNameChar).head? == some ':' then some nm else none

/-- Whether the characters start with the word `data`. -/
def isDataWord (cs : List Char) : Bool :=
  cs.take 4 == "data".toList && ((cs.drop 4).head?.all Char.isWhitespace)

/-- The bits of a data line `n`, from column `col`. A definition `name:` there ends the line, for
the error at it. -/
def lexData (n : Nat) : Nat → List Char → List Item
  | _, [] => []
  | col, ch :: cs =>
    if ch.isWhitespace then lexData n (col + 1) cs
    else if ch == '0' || ch == '1' then .bit (ch == '1') ⟨n, col⟩ :: lexData n (col + 1) cs
    else match nameDef? (ch :: cs) with
      | some nm => [.name (String.ofList nm) ⟨n, col⟩]
      | none => [.err ⟨⟨n, col⟩, .badDataChar ch⟩]

/-- `dropWhile` does not make a list longer. -/
theorem length_dropWhile_le (p : Char → Bool) : ∀ cs : List Char, (cs.dropWhile p).length ≤ cs.length
  | [] => by simp
  | c :: cs => by
    have := length_dropWhile_le p cs
    by_cases h : p c <;> simp [List.dropWhile, h] <;> omega

/-- Skipping a nonempty run and the character after it makes a list shorter. -/
theorem length_drop_dropWhile_lt {p : Char → Bool} {ch : Char} {cs : List Char} (h : p ch) :
    (((ch :: cs).dropWhile p).drop 1).length < (ch :: cs).length := by
  have := length_dropWhile_le p cs
  simp [List.dropWhile, h]
  omega

/-- The items of the text part of line `n`, from column `col`; `gap` when a space comes before,
`start` while only spaces and names come before, where a data line may still start. -/
def lexText (n : Nat) (col : Nat) (gap start : Bool) (cs : List Char) : List Item :=
  match cs with
  | [] => []
  | ch :: cs' =>
    if ch.isWhitespace then lexText n (col + 1) true start cs'
    else if start && isDataWord (ch :: cs') then
      .dataLine ⟨n, col⟩ :: lexData n (col + 4) ((ch :: cs').drop 4)
    else if ch == '@' then
      let nm := cs'.takeWhile isNameChar
      if isName nm then
        .ref (String.ofList nm) ⟨n, col⟩ ::
          lexText n (col + 1 + nm.length) false false (cs'.drop nm.length)
      else [.err ⟨⟨n, col⟩, .badName (String.ofList nm)⟩]
    else if h : isNameChar ch && (cs'.dropWhile isNameChar).head? == some ':' then
      let nm := (ch :: cs').takeWhile isNameChar
      if isName nm then
        have : (((ch :: cs').dropWhile isNameChar).drop 1).length < (ch :: cs').length :=
          length_drop_dropWhile_lt (by simp_all)
        .name (String.ofList nm) ⟨n, col⟩ ::
          lexText n (col + nm.length + 1) true start (((ch :: cs').dropWhile isNameChar).drop 1)
      else [.err ⟨⟨n, col⟩, .badName (String.ofList nm)⟩]
    else if ch == ':' then [.err ⟨⟨n, col⟩, .badName ""⟩]
    else if symbols.contains ch then
      .sym (Code.ofChar ch) ⟨n, col⟩ gap :: lexText n (col + 1) false false cs'
    else [.err ⟨⟨n, col⟩, .unknownChar ch⟩]
termination_by cs.length
decreasing_by all_goals first | assumption | (simp; omega) | simp

/-- The items of line `n` (its text without the comment). -/
def lexLine (n : Nat) (cs : List Char) : List Item := lexText n 1 true true (cs.takeWhile (· != ';'))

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
  /-- The names defined for it (`name:`), in source order. -/
  names : List String := []
  deriving DecidableEq, Repr, Inhabited

/-- The names of a label as a column of a listing: `loop:`, or `a: b:` for two. -/
def nameCol (names : List String) : String := " ".intercalate (names.map (· ++ ":"))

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

/-- A name, its label and where it is defined. -/
abbrev Names := List (String × Nat × Pos)

/-- The first pass: each name with its label (the number of instructions before its definition)
and its first definition, in source order. Errors are left to the second pass. -/
def nameTable : List Item → Nat → Names → Names
  | [], _, t => t
  | .sym c _ _ :: is, k, t => nameTable is (if startsInstr c then k + 1 else k) t
  | .name s p :: is, k, t => nameTable is k (if t.any (·.1 == s) then t else t ++ [(s, k, p)])
  | _ :: is, k, t => nameTable is k t

/-- The digits of a label as a constant: binary, without leading zeros. -/
def labelConst (k : Nat) : Text := (Nat.toDigits 2 k).map Code.ofChar

/-- Feed one text symbol at `p`; `gap` when a space, line break or comment comes before it. -/
def feedSym (st : St) (c : Code) (p : Pos) (gap : Bool) : Except AsmError St := do
  if gap then
    if let some prev := st.text.head? then
      if let some k := sameToken prev c then throw ⟨p, k⟩
  let some ps := feed st.ps c | throw ⟨p, explain st.ps c⟩
  let labels :=
    if startsInstr c then st.labels.push (String.singleton c.toChar, p, p)
    else st.labels.modify (st.labels.size - 1) fun (t, q, _) => (t.push c.toChar, q, p)
  return { st with ps := ps, text := c :: st.text, labels := labels }

/-- Whether the parser is between two instructions, where a name may be defined: at the start, or
after the last operand of an instruction. -/
def betweenInstrs : Mode → Bool
  | .idle => true
  | .ops op args tok => tok != .none && args.length + 1 == op.slots.length
  | .data _ => false

/-- The second pass: read the items in order, with the names of `t`, stopping at the first
error. -/
def feedItems (t : Names) : List Item → St → Except AsmError St
  | [], st => .ok st
  | .err e :: _, _ => .error e
  | .dataLine p :: is, st =>
    match st.ps.mode with
    | .data _ => feedItems t is st
    | _ => .error ⟨p, .dataBeforeHalt⟩
  | .bit b _ :: is, st => feedItems t is { st with data := st.data.push b }
  | .sym c p gap :: is, st => do feedItems t is (← feedSym st c p gap)
  | .name s p :: is, st => do
    if let .data _ := st.ps.mode then throw ⟨p, .nameAfterHalt s⟩
    unless betweenInstrs st.ps.mode do throw ⟨p, .nameInsideInstr s⟩
    if let some (_, _, q) := t.find? (·.1 == s) then
      if q != p then throw ⟨p, .nameTwice s q⟩
    feedItems t is st
  | .ref s p :: is, st => do
    let some (_, k, _) := t.find? (·.1 == s) | throw ⟨p, .undefinedName s⟩
    match st.ps.mode with
    | .data _ => throw ⟨p, .textAfterHalt⟩
    | .ops op args .none =>
      unless (op.slots[args.length]?).getD false do
        throw ⟨p, .nameAsRegister s op (args.length + 1)⟩
      let last : Pos := ⟨p.line, p.col + s.length⟩
      let st ← (labelConst k).foldlM (fun st c => feedSym st c last false) st
      feedItems t is st
    | _ => throw ⟨p, .misplacedRef s⟩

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
  let items := lex src
  let t := nameTable items 0 []
  let st ← feedItems t items ⟨PState.init, [], #[], #[]⟩
  let some (P, _) := st.ps.finish | throw ⟨endPos src, .missingHalt⟩
  let text := st.text.reverse
  let data := st.data.toList
  unless decode (Text.toBits text ++ data) == some (P, data) do throw ⟨endPos src, .notDecoded⟩
  let ls := (lines src).toArray
  let labels := st.labels.mapIdx fun i (s, p, q) =>
    ⟨s, p, q, snippet ls p.line q.line, (t.filter (·.2.1 == i)).map (·.1)⟩
  return ⟨text, data, P, labels⟩

end Chaitin.U2.Asm
