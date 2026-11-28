import Chaitin.Machine

/-!
# Executable deciders

`classify` sorts a prefix `p` into one of:
* `halts`: `p` halts.
* `dead`: no word extending `p` (including `p`) halts.
* `split`: `p` itself does not halt; its extensions are undecided.
* `unknown`: nothing proved (for example, the run is longer than the fuel).

Proofs of these claims are in `Chaitin.Bounds`.
-/

namespace Chaitin

inductive Outcome where
  | halt
  | fatal
  | eof
  /-- A configuration repeated, so the run never stops. -/
  | loops
  | unknown
  deriving DecidableEq, Repr

/-- Run for at most `n` steps, remembering configurations to detect exact repeats. -/
def runCycle (P : Program) : Nat → List Config → Config → Outcome
  | 0, _, _ => .unknown
  | n + 1, seen, c =>
    if c ∈ seen then .loops
    else
      match step P c with
      | .next c' => runCycle P n (c :: seen) c'
      | .halt => .halt
      | .fatal => .fatal
      | .eof => .eof

inductive Verdict where
  | halts
  | dead
  | split
  | unknown
  deriving DecidableEq, Repr

def classifyState (fuel : Nat) (s : BState) : Verdict :=
  match s.ps.mode with
  | .data bits =>
    match buildProgram s.ps.done s.ps.nregs with
    | none => .dead
    | some P =>
      match runCycle P fuel [] (P.start bits) with
      | .halt => .halts
      | .fatal | .loops => .dead
      | .eof => .split
      | .unknown => .unknown
  | _ => .split

def classify (fuel : Nat) (p : Word) : Verdict :=
  match parse p with
  | none => .dead
  | some s => classifyState fuel s

/-! ## The fast explorer

`exploreS C r rev s` explores the words extending `rev.reverse`, whose parser state is `s`,
feeding one bit at a time instead of re-parsing each prefix. `C rev s` is the verdict on the
word `rev.reverse`. `Chaitin.exploreS_eq` proves it equal to `explore`.
-/

def addPair (x y : Nat × Nat) : Nat × Nat := (x.1 + y.1, x.2 + y.2)

def exploreS (C : List Bool → BState → Verdict) : Nat → List Bool → BState → Nat × Nat
  | 0, rev, s =>
    match C rev s with
    | .halts => (1, 1)
    | .dead => (0, 0)
    | _ => (0, 1)
  | r + 1, rev, s =>
    match C rev s with
    | .halts => (2 ^ (r + 1), 2 ^ (r + 1))
    | .dead => (0, 0)
    | .unknown => (0, 2 ^ (r + 1))
    | .split =>
      addPair (((s.feedBit false).map (exploreS C r (false :: rev))).getD (0, 0))
        (((s.feedBit true).map (exploreS C r (true :: rev))).getD (0, 0))

/-- The base verdict, which ignores the word and looks only at its parser state. -/
def baseVerdict (fuel : Nat) (_ : List Bool) (s : BState) : Verdict := classifyState fuel s

/-! ## Counting halting words -/

structure Counts where
  /-- `halts[k]`: words of `k` bits that halt within the fuel. -/
  halts : Array Nat
  /-- `unknown[k]`: words of `k` bits that `classifyState` can't settle. -/
  unknown : Array Nat
  /-- The first 20 unknown words, rendered by `Word.toString`. -/
  samples : Array String

def Counts.add (acc : Counts) (v : Verdict) (rev : List Bool) : Counts :=
  match v with
  | .halts => { acc with halts := acc.halts.modify rev.length (· + 1) }
  | .unknown =>
    { acc with unknown := acc.unknown.modify rev.length (· + 1),
               samples := if acc.samples.size < 20
                 then acc.samples.push (Word.toString rev.reverse) else acc.samples }
  | _ => acc

/-- Classify every word extending `rev.reverse` (parser state `s`) with at most `budget` more
bits, adding the halting and unknown ones to `acc`. -/
def countFrom (fuel : Nat) : Nat → List Bool → BState → Counts → Counts
  | budget, rev, s, acc =>
    let v := classifyState fuel s
    match v, budget with
    | .split, b + 1 =>
      let acc := match s.feedBit false with
        | some s' => countFrom fuel b (false :: rev) s' acc
        | none => acc
      match s.feedBit true with
      | some s' => countFrom fuel b (true :: rev) s' acc
      | none => acc
    | _, _ => acc.add v rev

/-- Halting and unknown counts for every bit length up to `maxLen`, with `fuel` steps per run. -/
def countWords (maxLen fuel : Nat) : Counts :=
  let z := Array.replicate (maxLen + 1) 0
  countFrom fuel maxLen [] BState.init ⟨z, z, #[]⟩

/-- The halting words of exactly `len` bits, rendered by `Word.toString`. -/
def haltingWords (len fuel : Nat) : List String :=
  go len [] BState.init
where
  go : Nat → List Bool → BState → List String
    | budget, rev, s =>
      match classifyState fuel s, budget with
      | .halts, 0 => [Word.toString rev.reverse]
      | .split, b + 1 =>
        ((s.feedBit false).map (go b (false :: rev))).getD [] ++
          ((s.feedBit true).map (go b (true :: rev))).getD []
      | _, _ => []

end Chaitin
