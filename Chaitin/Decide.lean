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

def classifyState (fuel : Nat) (s : PState) : Verdict :=
  match s.mode with
  | .data bits =>
    match buildProgram s.done s.nregs with
    | none => .dead
    | some P =>
      match runCycle P fuel [] (P.start bits) with
      | .halt => .halts
      | .fatal | .loops => .dead
      | .eof => .split
      | .unknown => .unknown
  | _ => .split

def classify (fuel : Nat) (p : Word) : Verdict :=
  match parseState p with
  | none => .dead
  | some s => classifyState fuel s

/-! ## The fast explorer

`exploreS C r rev s` explores the words extending `rev.reverse`, whose parser state is `s`,
feeding one character at a time instead of re-parsing each prefix. `C rev s` is the verdict on
the word `rev.reverse`. Only the 48 alphabet characters are tried: `feed` rejects the rest
(`feed_eq_none_of_not_isAlpha`). `Chaitin.exploreS_eq` proves it equal to `explore`.
-/

/-- The characters `feed` can accept. -/
def Code.isAlpha (c : Code) : Bool :=
  (opOf c).isSome || c.isDigit || c.isLetter || c.val == 44 || c.val == 37

def alphabet : List Code := (List.finRange 128).filter Code.isAlpha

def addPair (x y : Nat × Nat) : Nat × Nat := (x.1 + y.1, x.2 + y.2)

def exploreS (C : List Code → PState → Verdict) : Nat → List Code → PState → Nat × Nat
  | 0, rev, s =>
    match C rev s with
    | .halts => (1, 1)
    | .dead => (0, 0)
    | _ => (0, 1)
  | r + 1, rev, s =>
    match C rev s with
    | .halts => (128 ^ (r + 1), 128 ^ (r + 1))
    | .dead => (0, 0)
    | .unknown => (0, 128 ^ (r + 1))
    | .split => alphabet.foldl (init := (0, 0)) fun acc a =>
        match feed s a with
        | none => acc
        | some s' => addPair acc (exploreS C r (a :: rev) s')

/-- The base verdict, which ignores the word and looks only at its parser state. -/
def baseVerdict (fuel : Nat) (_ : List Code) (s : PState) : Verdict := classifyState fuel s

end Chaitin
