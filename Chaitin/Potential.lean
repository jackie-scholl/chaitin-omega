import Chaitin.Decide

/-!
# A potential bound on the halting mass of unfinished program text

A halting word must finish its program text: it continues with characters the parser accepts
and eventually contains `%`. So the words extending a prefix `p` in program mode weigh much
less than `2^{-|p|}`. For example, at most 47 characters other than `%` keep the text going,
so `tail p ≤ 2^{-|p|} / 81` at a character boundary. The grammar is much tighter than that in
most parser states (after `=` only a register may follow), and a table per parser state
captures this.

The parser state is abstracted to a *key* `PState.norm`: the mode, with the finished
instructions dropped, every register allowed, finished operands replaced by placeholders and
numbers capped at 13 (any number of at least 13 already rejects another digit in a constant
slot). There are 613 keys (`allKeys`). `Chaitin.feed_norm` proves that whenever `feed` accepts
a character, it also accepts it on the key, with the same key afterwards.

`mkTables` computes, by value iteration, a table `T` with one entry per key, in units of
`1 / tailDt`, and `Q`, the partial sums of `T` over the characters that start with given bits.
`Tables.ok` checks that `T` is a *super-solution*: for every key,
`∑_c T(key after c) ≤ 128 · T(key)`, with `T = tailDt` after `%` and `0` for a rejected
character, and that `Q` adds up. `Tables.pot s` is then the bound for a parser state `s`, in
units of `2^{-|p|} / tailE`; `Chaitin.tail_le_pot` proves `tail p · tailE ≤ 2^{-|p|} · pot s`.
-/

namespace Chaitin

/-! ## Keys -/

def Tok.norm : Tok → Tok
  | .none => .none
  | .reg _ => .reg 0
  | .num n z => if z then .num 0 true else .num (min n 13) false

def Mode.norm : Mode → Mode
  | .idle => .idle
  | .ops op args tok => .ops op (List.replicate (min args.length 3) (.reg 0)) tok.norm
  | .data _ => .data []

/-- The key of a parser state. -/
def PState.norm (s : PState) : PState := ⟨[], 26, s.mode.norm⟩

def Op.idx : Op → Nat
  | .goto => 0 | .jump => 1 | .goback => 2 | .eq => 3 | .neq => 4
  | .right => 5 | .left => 6 | .set => 7 | .read => 8

def Tok.idx : Tok → Nat
  | .none => 0
  | .reg _ => 1
  | .num n z => if z then 2 else 3 + min n 13

/-- The index of a key in `allKeys`. -/
def Mode.idx : Mode → Nat
  | .ops op args tok => 1 + (op.idx * 4 + min args.length 3) * 17 + tok.idx
  | _ => 0

def allOps : List Op := [.goto, .jump, .goback, .eq, .neq, .right, .left, .set, .read]

def allToks : List Tok :=
  .none :: .reg 0 :: .num 0 true :: (List.range 14).map (.num · false)

def allModes : List Mode :=
  .idle :: allOps.flatMap fun op => (List.range 4).flatMap fun n =>
    allToks.map (.ops op (List.replicate n (.reg 0)))

/-- Every key of a state in program mode, in the order of `Mode.idx`. -/
def allKeys : List PState := allModes.map (⟨[], 26, ·⟩)

/-! ## Tables -/

/-- The table's denominator. -/
def tailDt : Nat := 2 ^ 20

/-- The potential's denominator: `128 · tailDt`. -/
def tailE : Nat := 128 * tailDt

structure Tables where
  /-- `T[i]`: the bound at a character boundary for key `i`, in units of `1 / tailDt`. -/
  T : Array Nat
  /-- `Q[128 i + 2^n + acc]` for `1 ≤ n ≤ 6`: the sum of the table over the characters that
  start with the `n` bits `acc`, from key `i`. -/
  Q : Array Nat

namespace Tables

def t (tb : Tables) (i : Nat) : Nat := tb.T.getD i tailDt

def q (tb : Tables) (i n acc : Nat) : Nat :=
  if n = 0 then 128 * tb.t i else tb.Q.getD (128 * i + 2 ^ n + acc) 0

/-- The table entry for the state after reading character `c` from key `k`. -/
def tf (tb : Tables) (k : PState) (c : Nat) : Nat :=
  if h : c < 128 then
    match feed k ⟨c, h⟩ with
    | none => 0
    | some k' => match k'.mode with
      | .data _ => tailDt
      | _ => tb.t k'.mode.idx
  else 0

def keyOk (tb : Tables) (k : PState) : Bool :=
  let i := k.mode.idx
  ((List.range 6).all fun n => (List.range (2 ^ n)).all fun acc =>
    tb.q i (n + 1) (2 * acc) + tb.q i (n + 1) (2 * acc + 1) ≤ tb.q i n acc) &&
  ((List.range 64).all fun acc => tb.tf k (2 * acc) + tb.tf k (2 * acc + 1) ≤ tb.q i 6 acc)

/-- The tables satisfy the potential inequality at every key. -/
def ok (tb : Tables) : Bool := allKeys.all tb.keyOk

/-- The bound for the words extending a prefix whose parser state is `s`, in units of
`2^{-|p|} / tailE`. -/
def pot (tb : Tables) (s : BState) : Nat :=
  match s.ps.mode with
  | .data _ => tailE
  | m => 2 ^ s.n * tb.q m.idx s.n s.acc

end Tables

/-- What reading character `c` from key `k` gives: `0` rejected, `1` data mode, `i + 2` the
key with index `i`. -/
def succCode (k : PState) (c : Nat) : Nat :=
  if h : c < 128 then
    match feed k ⟨c, h⟩ with
    | none => 0
    | some k' => match k'.mode with
      | .data _ => 1
      | m => 2 + m.idx
  else 0

def succVal (T : Array Nat) (code : Nat) : Nat :=
  if code = 0 then 0 else if code = 1 then tailDt else T.getD (code - 2) tailDt

/-- Value iteration, starting from `tailDt` everywhere. Every iterate is a super-solution (the
sums only go down), so the number of rounds only affects how tight the table is. -/
def iterT (succ : Array (Array Nat)) : Nat → Array Nat → Array Nat
  | 0, T => T
  | n + 1, T => iterT succ n (succ.map fun row => (row.foldl (· + succVal T ·) 0 + 127) / 128)

def mkTables (rounds : Nat) : Tables :=
  let succ := (allKeys.map fun k => (Array.range 128).map (succCode k)).toArray
  let T := iterT succ rounds (Array.replicate succ.size tailDt)
  let Q := succ.flatMap fun row => (Array.range 128).map fun j =>
    let n := Nat.log2 j
    let w := 2 ^ (7 - n)
    if j < 2 then 0
    else (List.range w).foldl (fun a i => a + succVal T (row.getD ((j - 2 ^ n) * w + i) 0)) 0
  ⟨T, Q⟩

/-- `pot` if `ok` (the result of `Tables.ok`), and otherwise `tailE`, which says only
`tail p ≤ 2^{-|p|}`. `ok` is a separate argument so that the check runs once, not at every
leaf. -/
def Tables.potIf (tb : Tables) (ok : Bool) (s : BState) : Nat :=
  if ok then tb.pot s else tailE

/-- Rounds of value iteration. -/
def tailRounds : Nat := 20

set_option compiler.extract_closed false in
/-- The bounds that `omega_bounds` certifies: `(lo, hi)` with `lo / 2^r ≤ Ω ≤ hi / (tailE · 2^r)`.
The tables are built and checked once per call. -/
def tailBounds (C : List Bool → BState → Verdict) (r : Nat) : Nat × Nat :=
  let tb := mkTables tailRounds
  let ok := tb.ok
  let x := exploreS C (tb.potIf ok) r [] BState.init
  (x.1, x.1 * tailE + x.2)

end Chaitin
