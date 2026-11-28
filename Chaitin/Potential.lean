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

/-- `2 ^ n` by repeated doubling: the compiled `2 ^ n` goes through GMP even for small `n`. -/
def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

theorem pow2_eq (n : Nat) : pow2 n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow2, ih, Nat.pow_succ, Nat.mul_comm]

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
  | m => pow2 s.n * tb.q m.idx s.n s.acc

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

/-! ## The per-character explorer

`exploreC C pot keep r rev s` explores the words extending `rev.reverse` (whose parser state is
`s`) down to `r` more bits, carrying the parser state down the tree instead of re-parsing.
`C rev s` is the verdict on the word `rev.reverse`; with `keep = false` the explorer doesn't
build the words and passes `rev` unchanged, which is only sound for a classifier that ignores
it. It returns `(h, q)`: `h` is the mass of the halting words found, in units of
`2^{-(|rev|+r)}`, and `q` bounds the mass of the words it could not settle, in units of
`2^{-(|rev|+r)} / E`, where `pot s` bounds the words extending a prefix with parser state `s`
in units of `2^{-|prefix|} / E`.

At a character boundary in program text with at least 7 bits of budget left it reads a whole
character: it feeds the candidate characters to `feed` one by one, instead of walking the 7
levels of partial characters below the boundary bit by bit. The candidates are the characters
that the state's key accepts (`charTable`), minus letters past the next new register, so by
`feed_norm` no other character can be accepted. In data mode, and in program text with fewer
than 7 bits left, it reads one bit at a time. The classifier is not asked about partial
characters at a boundary (none of them halts), so an override on a word that ends inside such
a character has no effect. `Chaitin.exploreC_sound` proves it sound.
-/

/-- Each alphabet character with its 7 bits, reversed, ready to put in front of a reversed
word. -/
def alphaBits : List (Code × List Bool) := alphabet.map fun c => (c, c.toBits.reverse)

/-- For the key with index `i`, the entries of `alphaBits` that the key accepts. -/
def charTable : Array (List (Code × List Bool)) :=
  (allModes.map fun m => alphaBits.filter fun cb => (feed ⟨[], 26, m⟩ cb.1).isSome).toArray

/-- The characters worth trying after a prefix whose parser state is `ps`. -/
def charsFor (ps : PState) : List (Code × List Bool) :=
  (charTable[ps.mode.idx]?).getD alphaBits

/-- A character boundary in program text. -/
def BState.atBoundary (s : BState) : Bool :=
  s.n == 0 && match s.ps.mode with
    | .data _ => false
    | _ => true

/-- `bits ++ rev`, without the tail-recursive `++` the compiler uses, which reverses twice. -/
def pushBits : List Bool → List Bool → List Bool
  | [], rev => rev
  | b :: bs, rev => b :: pushBits bs rev

/-- A letter that `feed ps` rejects because it is past the next new register. -/
def PState.badLetter (ps : PState) (c : Code) : Bool := c.isLetter && ps.nregs < c.val - 97

/-- The sum, over the characters `c` in `L` that `feed ps` accepts, of `k ps' (bits ++ rev)`
(or `k ps' rev` if not `keep`), where `ps'` is the state after `c` and `bits` the reversed bits
of `c`. -/
def sumChars (ps : PState) (keep : Bool) (rev : List Bool) (k : PState → List Bool → Nat × Nat) :
    List (Code × List Bool) → Nat × Nat
  | [] => (0, 0)
  | (c, bits) :: L =>
    if ps.badLetter c then sumChars ps keep rev k L
    else match feed ps c with
      | none => sumChars ps keep rev k L
      | some ps' =>
        addPair (k ps' (if keep then pushBits bits rev else rev)) (sumChars ps keep rev k L)

def exploreC (C : List Bool → BState → Verdict) (pot : BState → Nat) (keep : Bool) (r : Nat)
    (rev : List Bool) (s : BState) : Nat × Nat :=
  match r with
  | 0 =>
    match C rev s with
    | .halts => (1, 0)
    | .dead => (0, 0)
    | _ => (0, pot s)
  | r + 1 =>
    match C rev s with
    | .halts => (pow2 (r + 1), 0)
    | .dead => (0, 0)
    | .unknown => (0, pow2 (r + 1) * pot s)
    | .split =>
      if h : 6 ≤ r ∧ s.atBoundary = true then
        sumChars s.ps keep rev (fun ps' rev' => exploreC C pot keep (r - 6) rev' ⟨ps', 0, 0⟩)
          (charsFor s.ps)
      else
        addPair (((s.feedBit false).map
            (exploreC C pot keep r (if keep then false :: rev else rev))).getD (0, 0))
          (((s.feedBit true).map
            (exploreC C pot keep r (if keep then true :: rev else rev))).getD (0, 0))
termination_by r
decreasing_by all_goals omega

/-- `(lo, hi)` with `lo / 2^r ≤ Ω ≤ hi / (E · 2^r)`, if `pot` bounds `tail` in units of
`2^{-|p|} / E` (`Chaitin.omega_bounds_of`). With `pot = fun _ => 1` and `E = 1` this is the
plain bound, which counts the full weight `2^{-|p|}` of every prefix `p` left open. -/
def exploreBounds (C : List Bool → BState → Verdict) (pot : BState → Nat) (E : Nat) (keep : Bool)
    (r : Nat) : Nat × Nat :=
  let x := exploreC C pot keep r [] BState.init
  (x.1, x.1 * E + x.2)

set_option compiler.extract_closed false in
/-- The bounds that `omega_bounds_char` certifies: `(lo, hi)` with
`lo / 2^r ≤ Ω ≤ hi / (tailE · 2^r)`, from the potential. The tables are built and checked once
per call. -/
def tailBounds (C : List Bool → BState → Verdict) (keep : Bool) (r : Nat) : Nat × Nat :=
  let tb := mkTables tailRounds
  let ok := tb.ok
  exploreBounds C (tb.potIf ok) tailE keep r

end Chaitin
