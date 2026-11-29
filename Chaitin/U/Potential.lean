import Chaitin.U.Decide

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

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
slot). A state has at most 2 finished operands, since `,` follows at most two. There are 433
keys (`allKeys`). `Chaitin.U.feed_norm` proves that whenever `feed` accepts a character on a
state reached by parsing, it also accepts it on the key, with the same key afterwards.

`mkTables` computes, by value iteration, a table `T` with one entry per key, in units of
`1 / tailDt`, and `Q`, the partial sums of `T` over the characters that start with given bits.
`Tables.ok` checks that `T` is a *super-solution*: for every key,
`∑_c T(key after c) ≤ 128 · T(key)`, with `T = tailDt` after `%` and `0` for a rejected
character, and that `Q` adds up. `Tables.pot s` is then the bound for a parser state `s`, in
units of `2^{-|p|} / tailE`; `Chaitin.U.tail_le_pot` proves `tail p · tailE ≤ 2^{-|p|} · pot s`.
-/

namespace Chaitin.U

/-! ## Keys -/

def Tok.norm : Tok → Tok
  | .none => .none
  | .reg _ => .reg 0
  | .num n => .num (min n 13)

def Mode.norm : Mode → Mode
  | .idle => .idle
  | .ops op args tok => .ops op (List.replicate (min args.length 2) (.reg 0)) tok.norm
  | .data _ => .data []

/-- The key of a parser state. -/
def PState.norm (s : PState) : PState := ⟨[], 26, s.mode.norm⟩

def Op.idx : Op → Nat
  | .goto => 0 | .jump => 1 | .goback => 2 | .eq => 3 | .neq => 4
  | .right => 5 | .left => 6 | .set => 7 | .read => 8

def Tok.idx : Tok → Nat
  | .none => 0
  | .reg _ => 1
  | .num n => 2 + min n 13

/-- The index of a key in `allKeys`. -/
def Mode.idx : Mode → Nat
  | .ops op args tok => 1 + (op.idx * 3 + min args.length 2) * 16 + tok.idx
  -- `.data` shares idle's index, which is safe: `succCode`, `Tables.pot` and the explorer
  -- handle data mode before they look up a key.
  | _ => 0

def allOps : List Op := [.goto, .jump, .goback, .eq, .neq, .right, .left, .set, .read]

def allToks : List Tok := .none :: .reg 0 :: (List.range 14).map .num

def allModes : List Mode :=
  .idle :: allOps.flatMap fun op => (List.range 3).flatMap fun n =>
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

/-- `2 ^ n` by repeated doubling: the compiled `2 ^ n` goes through GMP even for small `n`. -/
def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

theorem pow2_eq (n : Nat) : pow2 n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow2, ih, Nat.pow_succ, Nat.mul_comm]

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

namespace Tables

def t (tb : Tables) (i : Nat) : Nat := tb.T.getD i tailDt

def q (tb : Tables) (i n acc : Nat) : Nat :=
  if n = 0 then 128 * tb.t i else tb.Q.getD (128 * i + pow2 n + acc) 0

/-- The table entry for the state after reading character `c` from key `k`. -/
def tf (tb : Tables) (k : PState) (c : Nat) : Nat := succVal tb.T (succCode k c)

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
  | m => pow2 s.n * tb.q m.idx s.n s.acc

end Tables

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

end Chaitin.U
