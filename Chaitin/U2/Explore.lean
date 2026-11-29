import Chaitin.U2.DeadFast
import Std.Data.HashMap.Lemmas

/-!
# Plain bounds on Ω_U2

`exploreT fuel r PState.init` walks the words of U2 up to `r` bits and sums, in a `Tally` in units
of `2^{-r}` (so `D = 1`), the weight of the halting ones (`Tally.halt`) and of the prefixes it
leaves open. It walks the program text symbol by symbol through `feed`, and below a complete
program its data bit by bit. At each data prefix `d` it runs the program on `d` from the start with `brent`:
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
wants to read (`Tally.dhi`). The soundness proof is `Chaitin.U2.omega2_bounds_plain`.

The kernel evaluates `exploreT` for the certificates checked by `decide +kernel`.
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

/-- Weights in units of `2^{-R}` (`halt`, `undec`) and of `2^{-R} / D` (`text`, `dlo`, `dhi`), and
the numbers of nodes visited. The plain explorer here uses `D = 1` and counts no nodes; the
combined explorer (`Chaitin.U2.exploreText`) uses `D = potD`. -/
structure Tally where
  halt : Nat
  /-- Runs still going after `fuel` steps. -/
  undec : Nat
  /-- Open text leaves. -/
  text : Nat
  /-- The lower charges of the data leaves (and, in `Chaitin.U2.exploreText`, of the open text
  leaves). -/
  dlo : Nat
  /-- The upper charges of the data leaves: here, complete programs that still read after `r`
  bits. -/
  dhi : Nat
  /-- Text nodes visited. -/
  tnodes : Nat
  /-- Data nodes visited. -/
  dnodes : Nat
  deriving DecidableEq, Repr, Inhabited

instance : Add Tally := ⟨fun a b => ⟨a.halt + b.halt, a.undec + b.undec, a.text + b.text,
  a.dlo + b.dlo, a.dhi + b.dhi, a.tnodes + b.tnodes, a.dnodes + b.dnodes⟩⟩

instance : Zero Tally := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

/-- The lower bound, in units of `2^{-R}`, rounding the data leaves down. -/
def Tally.lo (D : Nat) (t : Tally) : Nat := t.halt + t.dlo / D

/-- The upper bound, in units of `2^{-R}`, rounding the open text and the data leaves up. -/
def Tally.hi (D : Nat) (t : Tally) : Nat := t.halt + t.undec + (t.text + t.dhi + D - 1) / D

def Tally.sum : List Tally → Tally := List.foldr (· + ·) 0

theorem Tally.add_assoc (a b c : Tally) : a + b + c = a + (b + c) := by
  show Tally.mk _ _ _ _ _ _ _ = Tally.mk _ _ _ _ _ _ _
  simp only [Tally.mk.injEq]
  exact ⟨Nat.add_assoc .., Nat.add_assoc .., Nat.add_assoc .., Nat.add_assoc ..,
    Nat.add_assoc .., Nat.add_assoc .., Nat.add_assoc ..⟩

theorem Tally.zero_add (a : Tally) : 0 + a = a := by
  cases a
  show Tally.mk _ _ _ _ _ _ _ = _
  simp only [Tally.mk.injEq]
  exact ⟨Nat.zero_add _, Nat.zero_add _, Nat.zero_add _, Nat.zero_add _, Nat.zero_add _,
    Nat.zero_add _, Nat.zero_add _⟩

theorem Tally.add_zero (a : Tally) : a + 0 = a := by
  cases a
  show Tally.mk _ _ _ _ _ _ _ = _
  simp only [Tally.mk.injEq]
  exact ⟨Nat.add_zero _, Nat.add_zero _, Nat.add_zero _, Nat.add_zero _, Nat.add_zero _,
    Nat.add_zero _, Nat.add_zero _⟩

theorem Tally.sum_append (l₁ l₂ : List Tally) : Tally.sum (l₁ ++ l₂) = Tally.sum l₁ + Tally.sum l₂ := by
  induction l₁ with
  | nil => exact (Tally.zero_add _).symm
  | cons x l ih =>
    show x + Tally.sum (l ++ l₂) = x + Tally.sum l + Tally.sum l₂
    rw [ih, Tally.add_assoc]

/-- A check that no run of the program from `(pc, regs)` halts, for any data. -/
abbrev DeadCheck := Program → Nat → Array Nat → Bool

/-- The data prefixes `d` of a complete program `P`, with `b` more bits allowed. -/
def exploreD (dead : DeadCheck) (P : Program) (fuel : Nat) : Nat → List Bool → Tally
  | b, d =>
    match outcome P fuel d with
    | .halt => ⟨2 ^ b, 0, 0, 0, 0, 0, 0⟩
    | .fatal | .loops => 0
    | .undecided c => if dead P c.pc c.regs then 0 else ⟨0, 2 ^ b, 0, 0, 0, 0, 0⟩
    | .eof c =>
      if dead P c.pc c.regs then 0
      else match b with
        | 0 => ⟨0, 0, 0, 0, 1, 0, 0⟩
        | b + 1 => exploreD dead P fuel b (d ++ [false]) + exploreD dead P fuel b (d ++ [true])

/-- `exploreD` that resumes each run where it read past the data, instead of running it again
from the start on the longer data: `brentS P n sp c pow lam` is the run on the current data
prefix, and `b` more bits are allowed. It gives the same tally (`exploreDR_eq`). -/
def exploreDR (dead : DeadCheck) (P : Program) :
    Nat → Nat → Config → Config → Nat → Nat → Tally
  | b, n, sp, c, pow, lam =>
    match brentS P n sp c pow lam with
    | .halt => ⟨2 ^ b, 0, 0, 0, 0, 0, 0⟩
    | .fatal | .loops => 0
    | .undecided c => if dead P c.pc c.regs then 0 else ⟨0, 2 ^ b, 0, 0, 0, 0, 0⟩
    | .eof m sp c pow lam =>
      if dead P c.pc c.regs then 0
      else match b with
        | 0 => ⟨0, 0, 0, 0, 1, 0, 0⟩
        | b + 1 => exploreDR dead P b m (sp.push false) (c.push false) pow lam +
            exploreDR dead P b m (sp.push true) (c.push true) pow lam

/-- Verdicts of a `DeadCheck` on one program, by configuration. -/
abbrev DeadCache := Std.HashMap (Nat × Array Nat) Bool

/-- `dead P pc regs`, looked up in `m` or computed and added to it. -/
def DeadCache.check (dead : DeadCheck) (P : Program) (m : DeadCache) (pc : Nat)
    (regs : Array Nat) : Bool × DeadCache :=
  match m[(pc, regs)]? with
  | some v => (v, m)
  | none =>
    let v := dead P pc regs
    (v, m.insert (pc, regs) v)

/-- `exploreDR`, threading a cache of the verdicts of `dead`: the runs of one program on
different data prefixes often read past the data at the same configuration. -/
def exploreDRC (dead : DeadCheck) (P : Program) :
    Nat → Nat → Config → Config → Nat → Nat → DeadCache → Tally × DeadCache
  | b, n, sp, c, pow, lam, m =>
    match brentS P n sp c pow lam with
    | .halt => (⟨2 ^ b, 0, 0, 0, 0, 0, 0⟩, m)
    | .fatal | .loops => (0, m)
    | .undecided c =>
      let (v, m) := m.check dead P c.pc c.regs
      (if v then 0 else ⟨0, 2 ^ b, 0, 0, 0, 0, 0⟩, m)
    | .eof k sp c pow lam =>
      let (v, m) := m.check dead P c.pc c.regs
      if v then (0, m)
      else match b with
        | 0 => (⟨0, 0, 0, 0, 1, 0, 0⟩, m)
        | b + 1 =>
          let (x, m) := exploreDRC dead P b k (sp.push false) (c.push false) pow lam m
          let (y, m) := exploreDRC dead P b k (sp.push true) (c.push true) pow lam m
          (x + y, m)

/-- Every verdict in `m` is the one `dead` gives. -/
def DeadCache.Sound (dead : DeadCheck) (P : Program) (m : DeadCache) : Prop :=
  ∀ pc regs v, m[(pc, regs)]? = some v → dead P pc regs = v

theorem DeadCache.check_spec {dead : DeadCheck} {P : Program} {m : DeadCache} {pc : Nat}
    {regs : Array Nat} (hm : m.Sound dead P) :
    (m.check dead P pc regs).1 = dead P pc regs ∧ (m.check dead P pc regs).2.Sound dead P := by
  unfold DeadCache.check
  split
  · next v h => exact ⟨(hm _ _ _ h).symm, hm⟩
  · refine ⟨rfl, fun pc' regs' v' h' => ?_⟩
    rw [Std.HashMap.getElem?_insert] at h'
    split at h'
    · next he =>
      simp only [beq_iff_eq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [Option.some.injEq] at h'
      exact h'
    · exact hm _ _ _ h'

theorem exploreDRC_spec {dead : DeadCheck} {P : Program} : ∀ b n sp c pow lam (m : DeadCache),
    m.Sound dead P → (exploreDRC dead P b n sp c pow lam m).1 = exploreDR dead P b n sp c pow lam ∧
      (exploreDRC dead P b n sp c pow lam m).2.Sound dead P := by
  intro b
  induction b with
  | zero =>
    intro n sp c pow lam m hm
    rw [exploreDRC, exploreDR]
    cases brentS P n sp c pow lam with
    | halt => exact ⟨rfl, hm⟩
    | fatal => exact ⟨rfl, hm⟩
    | loops => exact ⟨rfl, hm⟩
    | undecided c =>
      obtain ⟨h1, h2⟩ := DeadCache.check_spec (pc := c.pc) (regs := c.regs) hm
      simp only [← h1]
      exact ⟨trivial, h2⟩
    | eof k sp c pow lam =>
      obtain ⟨h1, h2⟩ := DeadCache.check_spec (pc := c.pc) (regs := c.regs) hm
      simp only [← h1]
      split <;> exact ⟨rfl, h2⟩
  | succ b ih =>
    intro n sp c pow lam m hm
    rw [exploreDRC, exploreDR]
    cases brentS P n sp c pow lam with
    | halt => exact ⟨rfl, hm⟩
    | fatal => exact ⟨rfl, hm⟩
    | loops => exact ⟨rfl, hm⟩
    | undecided c =>
      obtain ⟨h1, h2⟩ := DeadCache.check_spec (pc := c.pc) (regs := c.regs) hm
      simp only [← h1]
      exact ⟨trivial, h2⟩
    | eof k sp c pow lam =>
      obtain ⟨h1, h2⟩ := DeadCache.check_spec (pc := c.pc) (regs := c.regs) hm
      simp only [← h1]
      split
      · exact ⟨rfl, h2⟩
      · obtain ⟨hx1, hx2⟩ := ih k (sp.push false) (c.push false) pow lam _ h2
        obtain ⟨hy1, hy2⟩ := ih k (sp.push true) (c.push true) pow lam _ hx2
        exact ⟨by simp only [hx1, hy1], hy2⟩

/-- `exploreDR` by `exploreDRC`, from an empty cache. -/
def exploreDRMemo (dead : DeadCheck) (P : Program) (b n : Nat) (sp c : Config) (pow lam : Nat) :
    Tally :=
  (exploreDRC dead P b n sp c pow lam ∅).1

/-- Compiled code runs `exploreDRMemo` for `exploreDR`. -/
@[csimp] theorem exploreDR_eq_memo : @exploreDR = @exploreDRMemo := by
  funext dead P b n sp c pow lam
  refine ((exploreDRC_spec b n sp c pow lam ∅ fun _ _ _ h => ?_).1).symm
  simp at h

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
  | b, _ => ⟨0, 0, 2 ^ b, 0, 0, 0, 0⟩

/-- The tally of every word of at most `r` bits, with no check for unreachable `%`. -/
def u2TallyPlain (fuel r : Nat) : Tally := exploreT (fun _ _ _ => false) fuel r PState.init

/-- The tally of every word of at most `r` bits, with `deadFrom` capped at `T` and searching
for at most `budget` steps. -/
def u2TallyPlainDeadWith (T budget fuel r : Nat) : Tally :=
  exploreT (fun P pc regs => deadFrom P T budget pc regs) fuel r PState.init

def u2TallyPlainDead (fuel r : Nat) : Tally := u2TallyPlainDeadWith deadCap deadBudget fuel r

/-- `(lo, hi)`: `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r` (`Chaitin.U2.omega2_bounds_plain_dead_with`). -/
def u2BoundsPlainDeadWith (T budget fuel r : Nat) : Nat × Nat :=
  let t := u2TallyPlainDeadWith T budget fuel r
  (t.lo 1, t.hi 1)

/-- `(lo, hi)`: `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r` (`Chaitin.U2.omega2_bounds_plain`). -/
def u2BoundsPlain (fuel r : Nat) : Nat × Nat :=
  let t := u2TallyPlain fuel r
  (t.lo 1, t.hi 1)

/-- `(lo, hi)`: `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r` (`Chaitin.U2.omega2_bounds_plain_dead`). -/
def u2BoundsPlainDead (fuel r : Nat) : Nat × Nat := u2BoundsPlainDeadWith deadCap deadBudget fuel r

end Chaitin.U2
