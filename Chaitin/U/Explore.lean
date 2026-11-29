import Chaitin.U.Potential

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# The explorers

`exploreC` walks the tree of words below a prefix, reading a whole character at a time in program
text, and `tailBounds` turns its result into bounds on Ω with the potential of
`Chaitin.U.Potential`. `exploreF` is the same walk for the base classifier, with the last
character summed from tables. `frontier` and `sumPar` split the walk into jobs that run in
parallel (`tailBoundsBasePar`), and `baseJobs`, `chunkSum` and `jobsFrom` split it over the
modules of a chunked certificate. The soundness proofs are in `Chaitin.U.CharStep`, and the proof
that `exploreF` equals `exploreC` in `Chaitin.U.Fused`.
-/

namespace Chaitin.U

/-- Componentwise sum of the explorer's `(halting mass, open mass)` pairs. -/
def addPair (x y : Nat × Nat) : Nat × Nat := (x.1 + y.1, x.2 + y.2)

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
a character has no effect. `Chaitin.U.exploreC_sound` proves it sound.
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

/-- The sum, over the characters `c` in `L` that `feed ps` accepts, of `k ps' (bits ++ rev)`
(or `k ps' rev` if not `keep`), where `ps'` is the state after `c` and `bits` the reversed bits
of `c`. -/
@[specialize] def sumChars (ps : PState) (keep : Bool) (rev : List Bool) (k : PState → List Bool → Nat × Nat) :
    List (Code × List Bool) → Nat × Nat
  | [] => (0, 0)
  | (c, bits) :: L =>
    if ps.badLetter c then sumChars ps keep rev k L
    else match feed ps c with
      | none => sumChars ps keep rev k L
      | some ps' =>
        addPair (k ps' (if keep then pushBits bits rev else rev)) (sumChars ps keep rev k L)

@[specialize] def exploreC (C : List Bool → BState → Verdict) (pot : BState → Nat) (keep : Bool) (r : Nat)
    (rev : List Bool) (s : BState) : Nat × Nat :=
  match C rev s with
  | .halts => (pow2 r, 0)
  | .dead => (0, 0)
  | .unknown => (0, pow2 r * pot s)
  | .split =>
    match r with
    | 0 => (0, pot s)
    | r + 1 =>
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
`2^{-|p|} / E` (`Chaitin.U.omega_bounds_of`). With `pot = fun _ => 1` and `E = 1` this is the
plain bound, which counts the full weight `2^{-|p|}` of every prefix `p` left open. -/
def exploreBounds (C : List Bool → BState → Verdict) (pot : BState → Nat) (E : Nat) (keep : Bool)
    (r : Nat) : Nat × Nat :=
  let x := exploreC C pot keep r [] BState.init
  (x.1, x.1 * E + x.2)

-- Otherwise `mkTables tailRounds` becomes a closed constant, computed when the module is loaded.
set_option compiler.extract_closed false in
/-- The bounds that `omega_bounds_char` certifies: `(lo, hi)` with
`lo / 2^r ≤ Ω ≤ hi / (tailE · 2^r)`, from the potential. The tables are built and checked once
per call. -/
def tailBounds (C : List Bool → BState → Verdict) (keep : Bool) (r : Nat) : Nat × Nat :=
  let tb := mkTables tailRounds
  let ok := tb.ok
  exploreBounds C (tb.potIf ok) tailE keep r

/-! ## The fused explorer

`exploreF fuel fx` is `exploreC (baseVerdict fuel) (tb.potIf ok) false`, except one character
above the leaves: at a character boundary in program text with exactly 7 bits left, each child is
a leaf whose value, apart from `%` and `/`, is `(0, pot)` or `(0, 0)`, and its `pot` depends only
on the child's key. So `Fused.leaves` adds up those children from per-key tables (`mkFused`)
instead of feeding and classifying each one. A child that is not *closing* (`Mode.closing`) is
never dead in program mode, and every closing child other than `/` has the same finished
instructions (`closeDone`), so one call to `extraDead` settles all of them. `%` and `/` go through
`feed` and `exploreC`. `Chaitin.U.exploreF_eq` proves it equal to `exploreC` on parsed states.
-/

/-- The parser modes in which a character has just finished an instruction or started one. -/
def Mode.closing : Mode → Bool
  | .idle | .ops _ [] .none => true
  | _ => false

/-- The potential at a character boundary in mode `m`. -/
def leafPot (tb : Tables) (ok : Bool) (m : Mode) : Nat := tb.potIf ok ⟨⟨[], 0, m⟩, 0, 0⟩

/-- What character `c` adds to the plain (`cls = false`) or closing (`cls = true`) sum of key `k`
with `n` registers: the potential after it, if `feed k c` lands in that class, `c` is neither `%`
nor `/`, and `c` is not a letter past the next new register. -/
def classVal (tb : Tables) (ok : Bool) (k : PState) (n : Nat) (cls : Bool) (c : Code) : Nat :=
  if c.val == Code.percent || c.val == 47 || (⟨[], n, .idle⟩ : PState).badLetter c then 0
  else match feed k c with
    | some t => if t.mode.closing == cls then leafPot tb ok t.mode else 0
    | none => 0

def classSum (tb : Tables) (ok : Bool) (k : PState) (L : List (Code × List Bool)) (n : Nat)
    (cls : Bool) : Nat :=
  L.foldr (fun cb a => classVal tb ok k n cls cb.1 + a) 0

/-- `charTable`, restricted to `%` and `/`. -/
def exactTable : Array (List (Code × List Bool)) :=
  charTable.map (·.filter fun cb => cb.1.val == Code.percent || cb.1.val == 47)

structure Fused where
  tb : Tables
  ok : Bool
  /-- At `27 i + n`: the plain sum of the key with index `i` with `n` registers. -/
  plain : Array Nat
  /-- At `27 i + n`: the closing sum. -/
  close : Array Nat

def mkFused (tb : Tables) (ok : Bool) : Fused :=
  let row (cls : Bool) := (Array.range (27 * allModes.length)).map fun j =>
    classSum tb ok ⟨[], 26, allModes.getD (j / 27) .idle⟩ ((charTable[j / 27]?).getD alphaBits)
      (j % 27) cls
  ⟨tb, ok, row false, row true⟩

def Fused.pot (fx : Fused) : BState → Nat := fx.tb.potIf fx.ok

/-- The finished instructions after a character that closes the instruction in progress (or,
in `idle`, starts one). -/
def closeDone (ps : PState) : Option (List Instr) :=
  match ps.mode with
  | .idle => some ps.done
  | .ops .. => ps.close.map (·.done)
  | .data _ => none

/-- The closing children are not dead. -/
def closeLive (ps : PState) : Bool :=
  match closeDone ps with
  | some d => !extraDead ⟨⟨d, ps.nregs, .idle⟩, 0, 0⟩
  | none => false

/-- `sumChars` over the leaves below a character boundary in program text. -/
def Fused.leaves (fuel : Nat) (fx : Fused) (ps : PState) : Nat × Nat :=
  let i := 27 * ps.mode.idx + min ps.nregs 26
  let close := if closeLive ps then fx.close.getD i 0 else 0
  addPair
    (sumChars ps false [] (fun ps' rev' => exploreC (baseVerdict fuel) fx.pot false 0 rev' ⟨ps', 0, 0⟩)
      ((exactTable[ps.mode.idx]?).getD []))
    (0, fx.plain.getD i 0 + close)

def exploreF (fuel : Nat) (fx : Fused) (r : Nat) (s : BState) : Nat × Nat :=
  match stateVerdict fuel s with
  | .halts => (pow2 r, 0)
  | .dead => (0, 0)
  | .unknown => (0, pow2 r * fx.pot s)
  | .split =>
    match r with
    | 0 => (0, fx.pot s)
    | r + 1 =>
      if h : 6 ≤ r ∧ s.atBoundary = true then
        if r = 6 then fx.leaves fuel s.ps
        else sumChars s.ps false [] (fun ps' _ => exploreF fuel fx (r - 6) ⟨ps', 0, 0⟩)
          (charsFor s.ps)
      else
        addPair (((s.feedBit false).map (exploreF fuel fx r)).getD (0, 0))
          (((s.feedBit true).map (exploreF fuel fx r)).getD (0, 0))
termination_by r
decreasing_by all_goals omega

/-! ## The parallel explorer

`frontier C keep d r rev s` expands the first `d` characters of the tree that `exploreC` walks
from `(r, rev, s)`, the same way `exploreC` does, and returns the subtrees below them as jobs
`(r', rev', s')`. Nodes that `exploreC` would not split by characters stay jobs.
`sumJobs_frontier` proves that the sum of `exploreC` over the jobs is `exploreC` at the root.

`sumPar` runs each job in its own task, with the fused explorer `exploreF`. Objects shared
between tasks have atomic reference counts, and the explorer touches its classifier and tables
at every node, so `tailBoundsBasePar` builds a fresh classifier and a private copy of the
tables in each task instead of sharing them. `Chaitin.U.tailBoundsBasePar_eq` proves it equal to
`tailBounds`, so `omega_bounds_base` covers it.
-/

/-- A subtree for `exploreC`: the remaining bits, the reversed word and its parser state. -/
abbrev Job := Nat × List Bool × BState

/-- `sumChars`, collecting the jobs of each accepted character instead of adding results. -/
def frontierChars (ps : PState) (keep : Bool) (rev : List Bool)
    (k : PState → List Bool → List Job) : List (Code × List Bool) → List Job
  | [] => []
  | (c, bits) :: L =>
    if ps.badLetter c then frontierChars ps keep rev k L
    else match feed ps c with
      | none => frontierChars ps keep rev k L
      | some ps' => k ps' (if keep then pushBits bits rev else rev) ++ frontierChars ps keep rev k L

def frontier (C : List Bool → BState → Verdict) (keep : Bool) :
    Nat → Nat → List Bool → BState → List Job
  | 0, r, rev, s => [(r, rev, s)]
  | _ + 1, 0, rev, s => [(0, rev, s)]
  | d + 1, r + 1, rev, s =>
    match C rev s with
    | .split =>
      if 6 ≤ r ∧ s.atBoundary = true then
        frontierChars s.ps keep rev (fun ps' rev' => frontier C keep d (r - 6) rev' ⟨ps', 0, 0⟩)
          (charsFor s.ps)
      else [(r + 1, rev, s)]
    | _ => [(r + 1, rev, s)]

@[specialize] def sumJobs (C : List Bool → BState → Verdict) (pot : BState → Nat) (keep : Bool)
    (L : List Job) : Nat × Nat :=
  L.foldr (fun j acc => addPair (exploreC C pot keep j.1 j.2.1 j.2.2) acc) (0, 0)

/-- The sum of `run` over the jobs, with each job in its own task. -/
def sumPar (run : Job → Nat × Nat) (L : List Job) : Nat × Nat :=
  (L.map fun j => Task.spawn fun _ => run j).foldr (fun t acc => addPair t.get acc) (0, 0)

/-- A copy of the tables that no other task shares. -/
def Tables.copy (tb : Tables) : Tables := ⟨tb.T.map id, tb.Q.map id⟩

/-- A copy of the fused tables that no other task shares. -/
def Fused.copy (fx : Fused) : Fused := ⟨fx.tb.copy, fx.ok, fx.plain.map id, fx.close.map id⟩

/-- One job of `tailBoundsBasePar`, with its own classifier and tables. Not inlined, so that the
compiler doesn't merge its classifier with the one the caller shares. -/
@[noinline] def exploreJobBase (fuel : Nat) (fx : Fused) (j : Job) : Nat × Nat :=
  exploreF fuel fx.copy j.1 j.2.2

-- Otherwise `mkTables tailRounds` becomes a closed constant, computed when the module is loaded.
set_option compiler.extract_closed false in
/-- `tailBounds (baseVerdict fuel) false r`, with the subtrees below the first `d` characters
explored in parallel by the fused explorer. -/
def tailBoundsBasePar (fuel d r : Nat) : Nat × Nat :=
  let tb := mkTables tailRounds
  let fx := mkFused tb tb.ok
  let x := sumPar (exploreJobBase fuel fx) (frontier (baseVerdict fuel) false d r [] BState.init)
  (x.1, x.1 * tailE + x.2)

theorem addPair_zero_left (x : Nat × Nat) : addPair (0, 0) x = x := by
  simp [addPair]

theorem addPair_zero_right (x : Nat × Nat) : addPair x (0, 0) = x := by
  simp [addPair]

theorem addPair_assoc (x y z : Nat × Nat) : addPair (addPair x y) z = addPair x (addPair y z) := by
  simp [addPair, Nat.add_assoc]

theorem sumPar_eq (run : Job → Nat × Nat) (L : List Job) :
    sumPar run L = L.foldr (fun j acc => addPair (run j) acc) (0, 0) := by
  unfold sumPar
  rw [List.foldr_map]
  rfl

theorem Tables.copy_eq (tb : Tables) : tb.copy = tb := by
  simp [Tables.copy]

theorem sumJobs_append (C : List Bool → BState → Verdict) (pot : BState → Nat) (keep : Bool)
    (L M : List Job) :
    sumJobs C pot keep (L ++ M) = addPair (sumJobs C pot keep L) (sumJobs C pot keep M) := by
  induction L with
  | nil => simp [sumJobs, addPair_zero_left]
  | cons j L ih =>
    simp only [sumJobs, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, addPair_assoc]

theorem sumJobs_frontierChars (C : List Bool → BState → Verdict) (pot : BState → Nat)
    (ps : PState) (keep : Bool) (rev : List Bool) (k : PState → List Bool → List Job)
    (L : List (Code × List Bool)) :
    sumJobs C pot keep (frontierChars ps keep rev k L) =
      sumChars ps keep rev (fun ps' rev' => sumJobs C pot keep (k ps' rev')) L := by
  induction L with
  | nil => rfl
  | cons cb L ih =>
    obtain ⟨c, bits⟩ := cb
    simp only [frontierChars, sumChars]
    split
    · exact ih
    · split
      · exact ih
      · rw [sumJobs_append, ih]

theorem sumJobs_frontier (C : List Bool → BState → Verdict) (pot : BState → Nat) (keep : Bool)
    (d r : Nat) (rev : List Bool) (s : BState) :
    sumJobs C pot keep (frontier C keep d r rev s) = exploreC C pot keep r rev s := by
  induction d generalizing r rev s with
  | zero => simp [frontier, sumJobs, addPair_zero_right]
  | succ d ih =>
    cases r with
    | zero => simp [frontier, sumJobs, addPair_zero_right]
    | succ r =>
      simp only [frontier]
      cases hC : C rev s <;> simp only [sumJobs, List.foldr_cons, List.foldr_nil, addPair_zero_right]
      split
      · next h =>
        rw [← sumJobs, sumJobs_frontierChars]
        simp only [ih]
        rw [exploreC, hC]
        simp only [h, and_self, ↓reduceDIte]
      · simp only [List.foldr_cons, List.foldr_nil, addPair_zero_right]


theorem Fused.copy_eq (fx : Fused) : fx.copy = fx := by
  simp [Fused.copy, Tables.copy_eq]

/-! ## Chunked certificates

A certificate split over many modules (`Chaitin.U.Chunked`): each proves the sum over a slice of
the jobs `baseJobs fuel d r` (`chunkSum`), and `jobsFrom_step` chains the slices into the sum
over all of them, which `Chaitin.U.tailBounds_of_jobsFrom` turns into `tailBounds`.
-/

/-- The jobs below the first `d` characters of `tailBounds (baseVerdict fuel) false r`. -/
def baseJobs (fuel d r : Nat) : List Job := frontier (baseVerdict fuel) false d r [] BState.init

/-- The potential that `tailBounds` uses. -/
def basePot : BState → Nat := (mkTables tailRounds).potIf (mkTables tailRounds).ok

/-- The fused tables for `basePot`. -/
def baseFused : Fused := mkFused (mkTables tailRounds) (mkTables tailRounds).ok

/-- The sum of the fused explorer over the jobs. -/
def sumJobsF (fuel : Nat) (fx : Fused) (L : List Job) : Nat × Nat :=
  L.foldr (fun j acc => addPair (exploreF fuel fx j.1 j.2.2) acc) (0, 0)

/-- The sum over the jobs from index `a` on. -/
def jobsFrom (fuel d r a : Nat) : Nat × Nat :=
  sumJobsF fuel baseFused ((baseJobs fuel d r).drop a)

-- Otherwise `mkTables tailRounds` becomes a closed constant, computed when the module is loaded.
set_option compiler.extract_closed false in
/-- The sum over the `n` jobs from index `a` on, with the tables built and checked once. -/
def chunkSum (fuel d r a n : Nat) : Nat × Nat :=
  let tb := mkTables tailRounds
  sumJobsF fuel (mkFused tb tb.ok) (((baseJobs fuel d r).drop a).take n)

theorem sumJobsF_append (fuel : Nat) (fx : Fused) (L M : List Job) :
    sumJobsF fuel fx (L ++ M) = addPair (sumJobsF fuel fx L) (sumJobsF fuel fx M) := by
  induction L with
  | nil => simp [sumJobsF, addPair_zero_left]
  | cons j L ih =>
    simp only [sumJobsF, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, addPair_assoc]

theorem jobsFrom_step {fuel d r a n b : Nat} {x y : Nat × Nat} (hx : chunkSum fuel d r a n = x)
    (hab : a + n = b) (hy : jobsFrom fuel d r b = y) : jobsFrom fuel d r a = addPair x y := by
  subst hx hy hab
  have h := List.take_append_drop n ((baseJobs fuel d r).drop a)
  rw [List.drop_drop] at h
  rw [jobsFrom, ← h, sumJobsF_append]
  rfl

theorem jobsFrom_of_length {fuel d r a : Nat} (h : (baseJobs fuel d r).length ≤ a) :
    jobsFrom fuel d r a = (0, 0) := by
  simp [jobsFrom, List.drop_eq_nil_of_le h, sumJobsF]

end Chaitin.U
