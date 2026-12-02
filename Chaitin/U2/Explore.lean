module

public import Chaitin.U2.DeadFast
public import Chaitin.U2.Tally

/-!
# The walks of the explorers, and plain bounds on Ω_U2

The pieces that every explorer uses: the run with cycle detection `brentS`, the dead check type
`DeadCheck`, `Config.push`, and the walk of the program text `walkText`, which the combined
explorer (`Chaitin.U2.Best`) also takes.

The plain explorer: `exploreT fuel r PState.init` walks the words of U2 up to `r` bits and sums, in a `Tally` in units
of `2^{-r}` (so `D = 1`), the weight of the halting ones (`Tally.halt`) and of the prefixes it
leaves open. It walks the program text symbol by symbol through `feed`, and below a complete
program its data bit by bit. At each data prefix `d` it runs the program on `d` from the start
with `brentS`:
* `%` with every bit read: the word halts, and it is the only halting word below it;
* an illegal branch, `%` with data left, or an exact repeat of the configuration: no extension
  of `d` halts, because the run reads nothing past `d`;
* a read past `d` (`eof`): the walk goes on to `d0` and `d1`;
* still running after `fuel` steps: the prefix is open (`Tally.undec`).

At a read past `d` and at a run still going, a check `dead` may show that the run never reaches
`%` from its current configuration, whatever data follows; the prefix then adds nothing.
`u2TallyPlain` uses no check, and `u2TallyPlainDead` uses `deadFrom` (`Chaitin.U2.Dead`).

An open prefix of `k` bits adds its full weight `2^{r-k}` to the upper bound: text prefixes
with fewer than 4 bits left (`Tally.text`), and data prefixes of `r` bits whose run still
wants to read (`Tally.dhi`). The soundness proof is `Chaitin.U2.Ω_U2_bounds_plain`.

The kernel evaluates `exploreT` for the certificates checked by `decide +kernel`.
-/

@[expose] public section

namespace Chaitin.U2

/-- How a run ends, as far as `brentS` follows it. -/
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

/-- `Outcome`, with the whole state of `brentS` at a read past the data, so that the run can
resume there when the data grows. -/
inductive Stop where
  | halt
  | fatal
  /-- `brentS P n sp c pow lam` is about to read past the data at `c`. -/
  | eof (n : Nat) (sp c : Config) (pow lam : Nat)
  | loops
  | undecided (c : Config)

/-- Run from `c` for at most `n` steps, with Brent's cycle detection (R. P. Brent, BIT 20
(1980), 176–184, doi:10.1007/BF01933190): `sp` is the saved
configuration, compared with each new one; it is replaced after `pow` steps, and `pow`
doubles. -/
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

/-- Forget the state that `Stop` keeps for resuming. -/
def Stop.toOutcome : Stop → Outcome
  | .halt => .halt
  | .fatal => .fatal
  | .eof _ _ c _ _ => .eof c
  | .loops => .loops
  | .undecided c => .undecided c

/-- The run of `P` on the data `d`. -/
def outcome (P : Program) (fuel : Nat) (d : List Bool) : Outcome :=
  (brentS P fuel (P.start d) (P.start d) 1 0).toOutcome

/-- `c` with the bit `x` appended to its input. -/
def Config.push (c : Config) (x : Bool) : Config := { c with input := c.input ++ [x] }

/-- A check that no run of the program from `(pc, regs)` halts, for any data. -/
abbrev DeadCheck := Program → Nat → Array Nat → Bool

/-- The data prefixes `d` of a complete program `P`, with `b` more bits allowed. -/
def exploreD (dead : DeadCheck) (P : Program) (fuel : Nat) : Nat → List Bool → Tally
  | b, d =>
    match outcome P fuel d with
    | .halt => .ofHalt (2 ^ b)
    | .fatal | .loops => 0
    | .undecided c => if dead P c.pc c.regs then 0 else .ofUndec (2 ^ b)
    | .eof c =>
      if dead P c.pc c.regs then 0
      else match b with
        | 0 => .ofData 0 1
        | b + 1 => exploreD dead P fuel b (d ++ [false]) + exploreD dead P fuel b (d ++ [true])

/-- The walk of the program text below the parser state `s`, at a symbol boundary, with `n` bits
left and a state `x` carried down, valued in `M` (with `zero` and `add`). A node with at least 4
bits left where `expand n x s` holds is split into its 16 symbols, starting from `node`: a symbol
that `feed` rejects adds `zero`, one that completes a program `P` with data `d` adds
`prog b x c s' P d` (with `b` bits left), one after which `skip` holds adds `zero`, and any other
is walked with the state `next x c s'`. Every other node is `leaf n x s`. -/
@[specialize] def walkText {β M : Type} (zero : M) (add : M → M → M) (node : M)
    (skip : PState → Bool) (expand : Nat → β → PState → Bool) (leaf : Nat → β → PState → M)
    (prog : Nat → β → Code → PState → Program → List Bool → M) (next : β → Code → PState → β) :
    Nat → β → PState → M
  | b + 4, x, s =>
    if expand (b + 4) x s then
      (List.finRange 16).foldr (init := node) fun c acc =>
        add (match feed s c with
          | none => zero
          | some s' =>
            match s'.finish with
            | some (P, d) => prog b x c s' P d
            | none =>
              if skip s' then zero
              else walkText zero add node skip expand leaf prog next b (next x c s') s') acc
    else leaf (b + 4) x s
  | b, x, s => leaf b x s

/-- The texts below the parser state `s`, at a symbol boundary, with `b` more bits allowed. -/
def exploreT (dead : DeadCheck) (fuel : Nat) (b : Nat) (s : PState) : Tally :=
  walkText 0 (· + ·) 0 (fun _ => false) (fun _ _ _ => true) (fun b _ _ => .ofText 0 (2 ^ b))
    (fun b _ _ _ P d => exploreD dead P fuel b d) (fun _ _ _ => ()) b () s

/-- The tally of every word of at most `r` bits, with no check for unreachable `%`. -/
def u2TallyPlain (fuel r : Nat) : Tally := exploreT (fun _ _ _ => false) fuel r PState.init

/-- The tally of every word of at most `r` bits, with `deadFrom` capped at `T` and searching
for at most `budget` steps. -/
def u2TallyPlainDeadWith (T budget fuel r : Nat) : Tally :=
  exploreT (fun P pc regs => deadFrom P T budget pc regs) fuel r PState.init

/-- `u2TallyPlainDeadWith` with the default cap and budget of `deadFrom`. -/
def u2TallyPlainDead (fuel r : Nat) : Tally := u2TallyPlainDeadWith deadCap deadBudget fuel r

/-- `(lo, hi)`: `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r` (`Chaitin.U2.Ω_U2_bounds_plain_dead_with`). -/
def u2BoundsPlainDeadWith (T budget fuel r : Nat) : Nat × Nat :=
  let t := u2TallyPlainDeadWith T budget fuel r
  (t.lo 1, t.hi 1)

/-- `(lo, hi)`: `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r` (`Chaitin.U2.Ω_U2_bounds_plain`). -/
def u2BoundsPlain (fuel r : Nat) : Nat × Nat :=
  let t := u2TallyPlain fuel r
  (t.lo 1, t.hi 1)

/-- `(lo, hi)`: `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r` (`Chaitin.U2.Ω_U2_bounds_plain_dead`). -/
def u2BoundsPlainDead (fuel r : Nat) : Nat × Nat := u2BoundsPlainDeadWith deadCap deadBudget fuel r

end Chaitin.U2
