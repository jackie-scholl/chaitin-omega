import Chaitin.U2.Explore

/-!
# A potential bound on unfinished U2 text

A halting word finishes its program text: it continues with symbols the parser accepts and
eventually contains `%`. So the words extending a text prefix `p` weigh much less than
`2^{-|p|}`: after an opcode only a register name may follow, and only `nregs + 1` letters are
allowed there. A table with one entry per parser *key* captures this.

The key of a parser state (`PState.key`) drops the finished instructions, replaces finished
operands by placeholders and constants by `0` (keeping whether the constant is the single digit
`0`, which rejects further digits), and keeps the number of registers, the opcode, the slot and
the register name in progress exactly. `Chaitin.U2.feed_key` proves that whatever `feed`
accepts on a state it accepts on the key, with the same key afterwards. Keys with at most 8
registers, at most 2 finished operands and a name of rank at most 9 have an index
(`PState.kidx`); there are `9 · 157 = 1413` of them (`allKeys`, checked by `#guard` against
`PState.kidx`). A state without an index gets
the trivial bound.

`mkPotTable` computes by value iteration a table `T`, in units of `1 / potD`, and
`PotTable.ok` checks that it is a *super-solution*: for every key `k`,
`∑_c T(k after c) ≤ 16 · T(k)`, with `T = potD` after `%` (full weight in data mode) and for a
state without an index, and `0` for a rejected symbol. `Chaitin.U2.tailOf_le_potT` then proves
`tail p · potD ≤ 2^{-|p|} · T(key of p)` at a symbol boundary.

The combined explorer (`Chaitin.U2.Best`) charges open text prefixes with `u2Pot`
(`Chaitin.U2.Jobs`), which is `tb.potIf tb.ok` for this table.
-/

namespace Chaitin.U2

/-! ## Keys -/

/-- The key of an operand in progress: a constant becomes `0`, keeping whether it is the digit
`0`. -/
def Tok.key : Tok → Tok
  | .none => .none
  | .name v => .name v
  | .num _ z => .num 0 z

/-- The key of a parser mode: finished operands become placeholders and the data is dropped. -/
def Mode.key : Mode → Mode
  | .idle => .idle
  | .ops op args tok => .ops op (List.replicate args.length (.reg 0)) tok.key
  | .data _ => .data []

/-- The key of a parser state. -/
def PState.key (s : PState) : PState := ⟨[], s.nregs, s.mode.key⟩

/-- The position of an opcode in `allOps`. -/
def Op.idx : Op → Nat
  | .eq => 0 | .set => 1 | .add => 2 | .read => 3

/-- The position of a token's key in `allToks`, if it has one (names of rank at most 9). -/
def Tok.idx : Tok → Option Nat
  | .none => some 0
  | .name v => if v ≤ 9 then some (v + 1) else Option.none
  | .num _ z => some (if z then 12 else 11)

/-- The number of token keys in an operand slot, `allToks.length`. -/
def toksPerSlot : Nat := 13

/-- The position of a mode's key in `allModes`, if it has one. -/
def Mode.idx : Mode → Option Nat
  | .idle => some 0
  | .ops op args tok =>
    if args.length ≤ 2 then tok.idx.map fun t => 1 + (op.idx * 3 + args.length) * toksPerSlot + t
    else Option.none
  | .data _ => Option.none

/-- The number of keys per register count, `allModes.length`. -/
def modesPerRegs : Nat := 157

/-- The index of the key of `s`, if it has one. -/
def PState.kidx (s : PState) : Option Nat :=
  if s.nregs ≤ 8 then s.mode.idx.map (s.nregs * modesPerRegs + ·) else none

/-- Every token key with an index, in the order of `Tok.idx`. -/
def allToks : List Tok := .none :: (List.range 10).map .name ++ [.num 0 false, .num 0 true]

/-- Every mode key with an index, in the order of `Mode.idx`. -/
def allModes : List Mode :=
  .idle :: allOps.flatMap fun op => (List.range 3).flatMap fun n =>
    allToks.map (.ops op (List.replicate n (.reg 0)))

/-- Every key with an index, in the order of `PState.kidx`. -/
def allKeys : List PState := (List.range 9).flatMap fun n => allModes.map (⟨[], n, ·⟩)

#guard toksPerSlot == allToks.length
#guard modesPerRegs == allModes.length
#guard allKeys.length == 1413
#guard allKeys.zipIdx.all fun (k, i) => k.kidx == some i

/-! ## Tables -/

/-- The table's denominator. Not inlined, since compiled code builds a literal of `2^32` or more
from its decimal string at every use. -/
@[noinline] def potD : Nat := 2 ^ 32

/-- `T[i]`: the bound for key `i` at a symbol boundary, in units of `1 / potD`. -/
structure PotTable where
  /-- The bound for each key, by `PState.kidx`. -/
  T : Array Nat

/-- The bound for the words extending a text prefix at a symbol boundary with parser state
`s`, in units of `2^{-|p|} / potD`. -/
def PotTable.potT (tb : PotTable) (s : PState) : Nat :=
  match s.kidx with
  | some i => tb.T.getD i potD
  | none => potD

/-- The sum of the bounds after each symbol accepted at `s`. -/
def PotTable.next (tb : PotTable) (s : PState) : Nat :=
  (List.finRange 16).foldr (init := 0) fun c acc =>
    (match feed s c with
      | none => 0
      | some s' => tb.potT s') + acc

/-- The potential inequality at every key. -/
def PotTable.ok (tb : PotTable) : Bool := allKeys.all fun k => tb.next k ≤ 16 * tb.potT k

/-- Value iteration, starting from `potD` everywhere. Each round can only lower the entries,
so every iterate is a super-solution; the number of rounds only affects how tight it is. -/
def iterPot : Nat → PotTable → PotTable
  | 0, tb => tb
  | n + 1, tb => iterPot n ⟨(allKeys.map fun k => (tb.next k + 15) / 16).toArray⟩

/-- Rounds of value iteration. -/
def potRounds : Nat := 60

/-- The table after `rounds` rounds of `iterPot` (untrusted: `PotTable.ok` checks it). -/
def mkPotTable (rounds : Nat) : PotTable :=
  iterPot rounds ⟨Array.replicate allKeys.length potD⟩

/-- `potT` if `ok` (the result of `PotTable.ok`), and otherwise `potD`, the full weight. `ok`
is a separate argument so that the check runs once, not at every leaf. -/
def PotTable.potIf (tb : PotTable) (ok : Bool) (s : PState) : Nat :=
  if ok then tb.potT s else potD

end Chaitin.U2
