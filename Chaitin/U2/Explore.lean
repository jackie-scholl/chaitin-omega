import Chaitin.U2.Machine

/-!
# Plain bounds on Ω_U2

`exploreT fuel r PState.init` walks the words of U2 up to `r` bits and sums, in units of
`2^{-r}`, the weight of the halting ones (`Tally.halt`) and of the prefixes it leaves open. It
walks the program text symbol by symbol through `feed`, and below a complete program its data
bit by bit. At each data prefix `d` it runs the program on `d` from the start with `brent`:
* `%` with every bit read: the word halts, and it is the only halting word below it;
* an illegal branch, `%` with data left, or an exact repeat of the configuration: no extension
  of `d` halts, because the run reads nothing past `d`;
* a read past `d` (`eof`): the walk goes on to `d0` and `d1`;
* still running after `fuel` steps: the prefix is open (`Tally.undec`).

An open prefix of `k` bits adds its full weight `2^{r-k}` to the upper bound: text prefixes
with fewer than 4 bits left (`Tally.text`), and data prefixes of `r` bits whose run still
wants to read (`Tally.data`). The soundness proof is `Chaitin.U2.omega2_bounds`.
-/

namespace Chaitin.U2

/-- How a run ends, as far as `brent` follows it. -/
inductive Outcome where
  | halt
  | fatal
  | eof
  /-- The run came back to an earlier configuration. -/
  | loops
  | undecided
  deriving DecidableEq, Repr

/-- Run from `c` for at most `n` steps, with Brent's cycle detection: `sp` is the saved
configuration, compared with each new one; it is replaced after `pow` steps, and `pow`
doubles. -/
def brent (P : Program) : Nat → Config → Config → Nat → Nat → Outcome
  | 0, _, _, _, _ => .undecided
  | n + 1, sp, c, pow, lam =>
    match step P c with
    | .next c' =>
      if c' = sp then .loops
      else if lam + 1 = pow then brent P n c' c' (2 * pow) 0
      else brent P n sp c' pow (lam + 1)
    | .halt => .halt
    | .fatal => .fatal
    | .eof => .eof

/-- The run of `P` on the data `d`. -/
def outcome (P : Program) (fuel : Nat) (d : List Bool) : Outcome :=
  brent P fuel (P.start d) (P.start d) 1 0

/-- Weights in units of `2^{-r}`: of halting words, and of the open prefixes of each kind. -/
structure Tally where
  halt : Nat
  /-- Program text with fewer than 4 bits left. -/
  text : Nat
  /-- Complete programs that still read after `r` bits. -/
  data : Nat
  /-- Runs still going after `fuel` steps. -/
  undec : Nat
  deriving DecidableEq, Repr

instance : Add Tally := ⟨fun a b => ⟨a.halt + b.halt, a.text + b.text, a.data + b.data,
  a.undec + b.undec⟩⟩

instance : Zero Tally := ⟨⟨0, 0, 0, 0⟩⟩

/-- The upper bound. -/
def Tally.hi (t : Tally) : Nat := t.halt + t.text + t.data + t.undec

/-- The data prefixes `d` of a complete program `P`, with `b` more bits allowed. -/
def exploreD (P : Program) (fuel : Nat) : Nat → List Bool → Tally
  | b, d =>
    match outcome P fuel d with
    | .halt => ⟨2 ^ b, 0, 0, 0⟩
    | .fatal | .loops => 0
    | .undecided => ⟨0, 0, 0, 2 ^ b⟩
    | .eof =>
      match b with
      | 0 => ⟨0, 0, 1, 0⟩
      | b + 1 => exploreD P fuel b (d ++ [false]) + exploreD P fuel b (d ++ [true])

/-- The texts below the parser state `s`, at a symbol boundary, with `b` more bits allowed. -/
def exploreT (fuel : Nat) : Nat → PState → Tally
  | b + 4, s => (List.finRange 16).foldr (init := 0) fun c acc =>
      (match feed s c with
        | none => 0
        | some s' =>
          match s'.finish with
          | some (P, d) => exploreD P fuel b d
          | none => exploreT fuel b s') + acc
  | b, _ => ⟨0, 2 ^ b, 0, 0⟩

/-- The tally of every word of at most `r` bits. -/
def u2Tally (fuel r : Nat) : Tally := exploreT fuel r PState.init

/-- `(lo, hi)`: `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r` (`Chaitin.U2.omega2_bounds`). -/
def u2Bounds (fuel r : Nat) : Nat × Nat :=
  let t := u2Tally fuel r
  (t.halt, t.hi)

end Chaitin.U2
