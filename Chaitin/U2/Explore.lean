import Chaitin.U2.Dead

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

At a read past `d` and at a run still going, a check `dead` may show that the run never reaches
`%` from its current configuration, whatever data follows; the prefix then adds nothing.
`u2Tally` uses no check, and `u2TallyDead` uses `deadFrom` (`Chaitin.U2.Dead`).

An open prefix of `k` bits adds its full weight `2^{r-k}` to the upper bound: text prefixes
with fewer than 4 bits left (`Tally.text`), and data prefixes of `r` bits whose run still
wants to read (`Tally.data`). The soundness proof is `Chaitin.U2.omega2_bounds`.

`exploreTP` generalizes `exploreT`: it bounds open text by a potential instead of its full
weight, and walks the data of complete programs a margin of `k` bits past the text. One
soundness proof, `Chaitin.U2.exploreTP_sound`, serves both. `exploreT` stays a separate
definition, which the kernel evaluates for the certificates checked by `decide +kernel`.
-/

namespace Chaitin.U2

/-- How a run ends, as far as `brent` follows it. -/
inductive Outcome where
  | halt
  | fatal
  /-- `c` reads past the data. -/
  | eof (c : Config)
  /-- The run came back to an earlier configuration. -/
  | loops
  /-- Still running at `c`. -/
  | undecided (c : Config)
  deriving DecidableEq, Repr

/-- Run from `c` for at most `n` steps, with Brent's cycle detection (R. P. Brent, BIT 20
(1980), 176–184, doi:10.1007/BF01933190): `sp` is the saved
configuration, compared with each new one; it is replaced after `pow` steps, and `pow`
doubles. -/
def brent (P : Program) : Nat → Config → Config → Nat → Nat → Outcome
  | 0, _, c, _, _ => .undecided c
  | n + 1, sp, c, pow, lam =>
    match step P c with
    | .next c' =>
      if c' = sp then .loops
      else if lam + 1 = pow then brent P n c' c' (2 * pow) 0
      else brent P n sp c' pow (lam + 1)
    | .halt => .halt
    | .fatal => .fatal
    | .eof => .eof c

/-- The run of `P` on the data `d`. -/
def outcome (P : Program) (fuel : Nat) (d : List Bool) : Outcome :=
  brent P fuel (P.start d) (P.start d) 1 0

/-- `Outcome`, with the whole state of `brent` at a read past the data, so that the run can
resume there when the data grows. -/
inductive Stop where
  | halt
  | fatal
  /-- `brent P n sp c pow lam` is about to read past the data at `c`. -/
  | eof (n : Nat) (sp c : Config) (pow lam : Nat)
  | loops
  | undecided (c : Config)

/-- `brent`, keeping its state at a read past the data (`brent_eq_toOutcome`). -/
def brentS (P : Program) : Nat → Config → Config → Nat → Nat → Stop
  | 0, _, c, _, _ => .undecided c
  | n + 1, sp, c, pow, lam =>
    match step P c with
    | .next c' =>
      if c' = sp then .loops
      else if lam + 1 = pow then brentS P n c' c' (2 * pow) 0
      else brentS P n sp c' pow (lam + 1)
    | .halt => .halt
    | .fatal => .fatal
    | .eof => .eof (n + 1) sp c pow lam

/-- `c` with the bit `x` appended to its input. -/
def Config.push (c : Config) (x : Bool) : Config := { c with input := c.input ++ [x] }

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

/-- A check that no run of the program from `(pc, regs)` halts, for any data. -/
abbrev DeadCheck := Program → Nat → Array Nat → Bool

/-- The data prefixes `d` of a complete program `P`, with `b` more bits allowed. -/
def exploreD (dead : DeadCheck) (P : Program) (fuel : Nat) : Nat → List Bool → Tally
  | b, d =>
    match outcome P fuel d with
    | .halt => ⟨2 ^ b, 0, 0, 0⟩
    | .fatal | .loops => 0
    | .undecided c => if dead P c.pc c.regs then 0 else ⟨0, 0, 0, 2 ^ b⟩
    | .eof c =>
      if dead P c.pc c.regs then 0
      else match b with
        | 0 => ⟨0, 0, 1, 0⟩
        | b + 1 => exploreD dead P fuel b (d ++ [false]) + exploreD dead P fuel b (d ++ [true])

/-- `exploreD` that resumes each run where it read past the data, instead of running it again
from the start on the longer data: `brentS P n sp c pow lam` is the run on the current data
prefix, and `b` more bits are allowed. It gives the same tally (`exploreDR_eq`). -/
def exploreDR (dead : DeadCheck) (P : Program) :
    Nat → Nat → Config → Config → Nat → Nat → Tally
  | b, n, sp, c, pow, lam =>
    match brentS P n sp c pow lam with
    | .halt => ⟨2 ^ b, 0, 0, 0⟩
    | .fatal | .loops => 0
    | .undecided c => if dead P c.pc c.regs then 0 else ⟨0, 0, 0, 2 ^ b⟩
    | .eof m sp c pow lam =>
      if dead P c.pc c.regs then 0
      else match b with
        | 0 => ⟨0, 0, 1, 0⟩
        | b + 1 => exploreDR dead P b m (sp.push false) (c.push false) pow lam +
            exploreDR dead P b m (sp.push true) (c.push true) pow lam

/-- `exploreD dead P fuel b d`, by `exploreDR`. -/
def exploreDS (dead : DeadCheck) (P : Program) (fuel b : Nat) (d : List Bool) : Tally :=
  exploreDR dead P b fuel (P.start d) (P.start d) 1 0

/-- The texts below the parser state `s`, at a symbol boundary, with `b` more bits allowed. -/
def exploreT (dead : DeadCheck) (fuel : Nat) : Nat → PState → Tally
  | b + 4, s => (List.finRange 16).foldr (init := 0) fun c acc =>
      (match feed s c with
        | none => 0
        | some s' =>
          match s'.finish with
          | some (P, d) => exploreD dead P fuel b d
          | none => exploreT dead fuel b s') + acc
  | b, _ => ⟨0, 2 ^ b, 0, 0⟩

/-- `exploreT` with `pot s` (in units of `2^{-|p|} / D`, for a denominator `D` fixed by `pot`) at
the open text prefixes, and the data of complete programs walked `k` bits further than the text.
The `text` field of the result is in units of `2^{-(r+k)} / D`, the others in units of
`2^{-(r+k)}`. With `pot := fun _ => 1` and `k := 0` it is `exploreT` (`exploreT_eq`, with
`D = 1`); `Chaitin.U2.Potential` gives the potential table. -/
def exploreTP (dead : DeadCheck) (fuel : Nat) (pot : PState → Nat) (k : Nat) :
    Nat → PState → Tally
  | b + 4, s => (List.finRange 16).foldr (init := 0) fun c acc =>
      (match feed s c with
        | none => 0
        | some s' =>
          match s'.finish with
          | some (P, d) => exploreDS dead P fuel (b + k) d
          | none => exploreTP dead fuel pot k b s') + acc
  | b, s => ⟨0, 2 ^ (b + k) * pot s, 0, 0⟩

/-- The tally of every word of at most `r` bits, with no check for unreachable `%`. -/
def u2Tally (fuel r : Nat) : Tally := exploreT (fun _ _ _ => false) fuel r PState.init

/-- The cap on abstract values and the search budget of `deadFrom` in `u2TallyDead`. -/
def deadCap : Nat := 64

def deadBudget : Nat := 2000

/-- The tally of every word of at most `r` bits, with `deadFrom` capped at `T` and searching
for at most `budget` steps. -/
def u2TallyDeadWith (T budget fuel r : Nat) : Tally :=
  exploreT (fun P pc regs => deadFrom P T budget pc regs) fuel r PState.init

def u2TallyDead (fuel r : Nat) : Tally := u2TallyDeadWith deadCap deadBudget fuel r

/-- `(lo, hi)`: `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r` (`Chaitin.U2.omega2_bounds_dead_with`). -/
def u2BoundsDeadWith (T budget fuel r : Nat) : Nat × Nat :=
  let t := u2TallyDeadWith T budget fuel r
  (t.halt, t.hi)

/-- `(lo, hi)`: `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r` (`Chaitin.U2.omega2_bounds`). -/
def u2Bounds (fuel r : Nat) : Nat × Nat :=
  let t := u2Tally fuel r
  (t.halt, t.hi)

/-- `(lo, hi)`: `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r` (`Chaitin.U2.omega2_bounds_dead`). -/
def u2BoundsDead (fuel r : Nat) : Nat × Nat := u2BoundsDeadWith deadCap deadBudget fuel r

end Chaitin.U2
