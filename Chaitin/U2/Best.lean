import Chaitin.U2.Jobs
import Chaitin.U2.DataBound
import Chaitin.U2.TextDead
import Chaitin.U2.LowPot

/-!
# One explorer with every bound

`exploreText` walks the text tree adaptively: everything is in units of `2^{-R}` for a hard
maximum depth `R`, so a node with `b` bits left weighs `2^b`. A text node at a symbol boundary
with parser state `s` is expanded into its 16 symbols when `b ≥ 4` and `E ≤ 2^b · pot s`, and is
otherwise an open leaf. A text child on which the dead check on unfinished text (`TextCheck`)
holds adds nothing and is not walked. Below each complete program `exploreData` walks the data
bits from the state of `brentS`, with a leaf charge that keeps a state per program
(`Charger`): the state is built at the program's first configuration with all its data read, and
passed down to the data bits below it, so that `dataBound`'s table (`BTable`) is built once per
program instead of at every node (`chargerTable`). A data node is expanded into its two bits when
its charge leaves at least `Ed` open. A charge may also say nothing (`none`): at a read past the
data that counts as the full weight `(0, D)`.

Where the run is still going after `fuel` steps with all its data read, the charge bounds it as
well. A data node is expanded only when its interval is wider than one unit
(`lo + 1 < hi`), since rounding down in a loop leaves `lo` one below `hi` for good.

An open text leaf `s` with `b` bits left is charged `2^b · pot s` from above and
`2^b · potL s` from below, both in units of `1 / D`; the lower charge goes to `dlo`, with the
lower charges of the data leaves. The potential `pot` is `u2Pot` by default, and the lower
potential `potL` is `potLo` of `Chaitin.U2.LowPot`, whose `qOf` depends only on the finished code
`s.done`: `exploreTextQ` keeps it down the tree (`Chaitin.U2.exploreTextQ_eq`).
Soundness: `Chaitin.U2.omega2_bounds_best_with`, `Chaitin.U2.omega2_bounds_best`.

The default instance is `u2TallyBest` (`deadFrom`, `textCheck`, `dataBound` with `dbDefault`,
`u2Pot`, `potLo`), and `u2JobValBest`, `u2ChunkSumBest`, `u2JobsFromBest` are the jobs of
`Chaitin.U2.Jobs` with it, for chunked certificates.
-/

namespace Chaitin.U2

/-! ## The tally -/

/-- Weights in units of `2^{-R}` (`halt`, `undec`) and of `2^{-R} / D` (`text`, `dlo`, `dhi`), and
the numbers of nodes visited. -/
structure ATally where
  halt : Nat
  /-- Runs still going after `fuel` steps. -/
  undec : Nat
  /-- Open text leaves. -/
  text : Nat
  /-- The lower charges of the data leaves (and, in `Chaitin.U2.exploreText`, of the open text
  leaves). -/
  dlo : Nat
  /-- The upper charges of the data leaves. -/
  dhi : Nat
  /-- Text nodes visited. -/
  tnodes : Nat
  /-- Data nodes visited. -/
  dnodes : Nat
  deriving DecidableEq, Repr

instance : Add ATally := ⟨fun a b => ⟨a.halt + b.halt, a.undec + b.undec, a.text + b.text,
  a.dlo + b.dlo, a.dhi + b.dhi, a.tnodes + b.tnodes, a.dnodes + b.dnodes⟩⟩

instance : Zero ATally := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

/-- The lower bound, in units of `2^{-R}`, rounding the data leaves down. -/
def ATally.lo (D : Nat) (t : ATally) : Nat := t.halt + t.dlo / D

/-- The upper bound, in units of `2^{-R}`, rounding the open text and the data leaves up. -/
def ATally.hi (D : Nat) (t : ATally) : Nat := t.halt + t.undec + (t.text + t.dhi + D - 1) / D

/-! ## Jobs -/

def sumTA : List ATally → ATally := List.foldr (· + ·) 0

theorem ATally.add_assoc (a b c : ATally) : a + b + c = a + (b + c) := by
  show ATally.mk _ _ _ _ _ _ _ = ATally.mk _ _ _ _ _ _ _
  simp only [ATally.mk.injEq]
  exact ⟨Nat.add_assoc .., Nat.add_assoc .., Nat.add_assoc .., Nat.add_assoc ..,
    Nat.add_assoc .., Nat.add_assoc .., Nat.add_assoc ..⟩

theorem ATally.zero_add (a : ATally) : 0 + a = a := by
  cases a
  show ATally.mk _ _ _ _ _ _ _ = _
  simp only [ATally.mk.injEq]
  exact ⟨Nat.zero_add _, Nat.zero_add _, Nat.zero_add _, Nat.zero_add _, Nat.zero_add _,
    Nat.zero_add _, Nat.zero_add _⟩

theorem ATally.add_zero (a : ATally) : a + 0 = a := by
  cases a
  show ATally.mk _ _ _ _ _ _ _ = _
  simp only [ATally.mk.injEq]
  exact ⟨Nat.add_zero _, Nat.add_zero _, Nat.add_zero _, Nat.add_zero _, Nat.add_zero _,
    Nat.add_zero _, Nat.add_zero _⟩

theorem sumTA_append (l₁ l₂ : List ATally) : sumTA (l₁ ++ l₂) = sumTA l₁ + sumTA l₂ := by
  induction l₁ with
  | nil => exact (ATally.zero_add _).symm
  | cons x l ih =>
    show x + sumTA (l ++ l₂) = x + sumTA l + sumTA l₂
    rw [ih, ATally.add_assoc]

/-! ## The explorer -/

/-- A leaf charge with a state `α` per program: `build P c` makes the state at the program's first
configuration `c` with all its data read; `charge P x c` gives the bounds `(lo, hi)` on `D` times
the halting mass at `c`, if it has them, and the state for the nodes below `c`. -/
structure Charger (α : Type) where
  build : Program → Config → α
  charge : Program → α → Config → α × Option (Nat × Nat)

/-- No charge: the full weight at every read past the data. -/
def Charger.none : Charger Unit := ⟨fun _ _ => (), fun _ _ _ => ((), Option.none)⟩

/-- `dataBound` with one table per program: the table built at the first read past the data,
and a new one (for the nodes below) where a configuration is not in it. -/
def chargerTable (prm : DBParams) : Charger BTable where
  build P c := mkTable P prm c.pc c.regs
  charge P tb c :=
    match tb.findC c.pc c.regs with
    | some q => (tb, some q)
    | Option.none =>
      let tb' := mkTable P prm c.pc c.regs
      (tb', tb'.findC c.pc c.regs)

/-- The state at `c`: the one so far, or a new one. -/
def Charger.state {α : Type} (ch : Charger α) (P : Program) (x : Option α) (c : Config) : α :=
  match x with
  | some x => x
  | Option.none => ch.build P c

/-- A data node, from the state of `brentS` on the current data, with `b` bits left and the
charger `ch` (state `x` so far, `none` before the first read past the data), in units of
`1 / D`. -/
def exploreData {α : Type} (dead : DeadCheck) (D : Nat) (ch : Charger α) (Ed : Nat) (P : Program) :
    Option α → Nat → Nat → Config → Config → Nat → Nat → ATally
  | x, b, n, sp, c, pow, lam =>
    match brentS P n sp c pow lam with
    | .halt => ⟨2 ^ b, 0, 0, 0, 0, 0, 1⟩
    | .fatal | .loops => ⟨0, 0, 0, 0, 0, 0, 1⟩
    | .undecided c =>
      if dead P c.pc c.regs then ⟨0, 0, 0, 0, 0, 0, 1⟩
      else if c.input.isEmpty then
        match (ch.charge P (ch.state P x c) c).2 with
        | some q => ⟨0, 0, 0, 2 ^ b * q.1, 2 ^ b * q.2, 0, 1⟩
        | Option.none => ⟨0, 2 ^ b, 0, 0, 0, 0, 1⟩
      else ⟨0, 2 ^ b, 0, 0, 0, 0, 1⟩
    | .eof m sp c pow lam =>
      if dead P c.pc c.regs then ⟨0, 0, 0, 0, 0, 0, 1⟩
      else
        let r := ch.charge P (ch.state P x c) c
        let q := r.2.getD (0, D)
        match b with
        | 0 => ⟨0, 0, 0, q.1, q.2, 0, 1⟩
        | b + 1 =>
          if q.1 + 1 < q.2 ∧ Ed ≤ 2 ^ (b + 1) * (q.2 - q.1) then
            ⟨0, 0, 0, 0, 0, 0, 1⟩ +
              (exploreData dead D ch Ed P (some r.1) b m (sp.push false) (c.push false) pow lam +
                exploreData dead D ch Ed P (some r.1) b m (sp.push true) (c.push true) pow lam)
          else ⟨0, 0, 0, 2 ^ (b + 1) * q.1, 2 ^ (b + 1) * q.2, 0, 1⟩

/-- A complete program with the data `d` and `b` bits left. -/
def exploreDataS {α : Type} (dead : DeadCheck) (D : Nat) (ch : Charger α) (Ed : Nat) (P : Program)
    (fuel b : Nat) (d : List Bool) : ATally :=
  exploreData dead D ch Ed P Option.none b fuel (P.start d) (P.start d) 1 0

/-- The texts below the parser state `s`, at a symbol boundary, with `b` bits left, the text
check `chk`, the charger `ch`, the potential `pot` and the lower potential `potL`. -/
def exploreText {α : Type} (dead : DeadCheck) (chk : TextCheck) (D : Nat) (ch : Charger α)
    (fuel : Nat) (pot potL : PState → Nat) (E Ed : Nat) : Nat → PState → ATally
  | b + 4, s =>
    if E ≤ 2 ^ (b + 4) * pot s then
      ⟨0, 0, 0, 0, 0, 1, 0⟩ + (List.finRange 16).foldr (init := 0) fun c acc =>
        (match feed s c with
          | Option.none => 0
          | some s' =>
            match s'.finish with
            | some (P, d) => exploreDataS dead D ch Ed P fuel b d
            | Option.none =>
              if chk s' then 0 else exploreText dead chk D ch fuel pot potL E Ed b s') + acc
    else ⟨0, 0, 2 ^ (b + 4) * pot s, 2 ^ (b + 4) * potL s, 0, 1, 0⟩
  | b, s => ⟨0, 0, 2 ^ b * pot s, 2 ^ b * potL s, 0, 1, 0⟩

/-- `exploreText` with `potLoWith F prm`, keeping `qOf` of the nearest ancestor's finished code
(`qc`, `Chaitin.U2.exploreTextQ_eq`). -/
def exploreTextQ {α : Type} (dead : DeadCheck) (chk : TextCheck) (D : Nat) (ch : Charger α)
    (fuel : Nat) (pot : PState → Nat) (F : Array Nat) (prm : DBParams) (E Ed : Nat) :
    Nat → List Instr × Nat → PState → ATally
  | b + 4, qc, s =>
    if E ≤ 2 ^ (b + 4) * pot s then
      ⟨0, 0, 0, 0, 0, 1, 0⟩ + (List.finRange 16).foldr (init := 0) fun c acc =>
        (match feed s c with
          | Option.none => 0
          | some s' =>
            match s'.finish with
            | some (P, d) => exploreDataS dead D ch Ed P fuel b d
            | Option.none =>
              if chk s' then 0
              else exploreTextQ dead chk D ch fuel pot F prm E Ed b (qCache prm qc s'.done) s') + acc
    else ⟨0, 0, 2 ^ (b + 4) * pot s, 2 ^ (b + 4) * potLoQ F s qc.2, 0, 1, 0⟩
  | b, qc, s => ⟨0, 0, 2 ^ b * pot s, 2 ^ b * potLoQ F s qc.2, 0, 1, 0⟩

/-- The combined tally of `Ω_U2` with depth at most `R`, for any text check, charger,
potential and lower potential, in units of `1 / potD`, with `deadFrom`. -/
def u2TallyBestWith {α : Type} (chk : TextCheck) (ch : Charger α) (pot potL : PState → Nat)
    (fuel R E Ed : Nat) : ATally :=
  exploreText u2Dead chk potD ch fuel pot potL E Ed R PState.init

/-- The default charger: `dataBound` with `dbDefault`, one table per program. -/
def u2Charger : Charger BTable := chargerTable dbDefault

/-- The default tally: `u2TallyBestWith textCheck u2Charger u2Pot potLo`, with `qOf` cached
(`Chaitin.U2.u2TallyBest_eq`). -/
def u2TallyBest (fuel R E Ed : Nat) : ATally :=
  exploreTextQ u2Dead textCheck potD u2Charger fuel u2Pot slTable dbDefault E Ed R
    ([], qOf dbDefault []) PState.init

/-- `(lo, hi)`: `lo / 2^R ≤ Ω_U2 ≤ hi / 2^R` (`Chaitin.U2.omega2_bounds_best`). -/
def u2BoundsBest (fuel R E Ed : Nat) : Nat × Nat :=
  let t := u2TallyBest fuel R E Ed
  (t.lo potD, t.hi potD)

/-! ## Jobs -/

/-- The combined tally below a job of `Chaitin.U2.Jobs`, whose bits left now count to `R`. -/
def jobValBest {α : Type} (chk : TextCheck) (ch : Charger α) (pot potL : PState → Nat)
    (fuel E Ed : Nat) (j : Job) : ATally :=
  match j.2.2.finish with
  | some (P, d) => exploreDataS u2Dead potD ch Ed P fuel j.2.1 d
  | Option.none =>
    if chk j.2.2 then 0 else exploreText u2Dead chk potD ch fuel pot potL E Ed j.2.1 j.2.2

/-- `jobValBest` with `potLoWith F prm`, `qOf` cached (`Chaitin.U2.jobValBestQ_eq`). -/
def jobValBestQ {α : Type} (chk : TextCheck) (ch : Charger α) (pot : PState → Nat)
    (F : Array Nat) (prm : DBParams) (fuel E Ed : Nat) (j : Job) : ATally :=
  match j.2.2.finish with
  | some (P, d) => exploreDataS u2Dead potD ch Ed P fuel j.2.1 d
  | Option.none =>
    if chk j.2.2 then 0
    else exploreTextQ u2Dead chk potD ch fuel pot F prm E Ed j.2.1
      (j.2.2.done, qOf prm j.2.2.done) j.2.2

def u2JobValBest (fuel E Ed : Nat) (j : Job) : ATally :=
  jobValBestQ textCheck u2Charger u2Pot slTable dbDefault fuel E Ed j

def u2ChunkSumBest (fuel E Ed R : Nat) (splits : List (List Nat)) (a n : Nat) : ATally :=
  sumTA ((((u2Jobs splits R).drop a).take n).map (u2JobValBest fuel E Ed))

def u2JobsFromBest (fuel E Ed R : Nat) (splits : List (List Nat)) (a : Nat) : ATally :=
  sumTA (((u2Jobs splits R).drop a).map (u2JobValBest fuel E Ed))

theorem u2JobsFromBest_step {fuel E Ed R : Nat} {splits : List (List Nat)} {a n b : Nat}
    {x y : ATally} (hx : u2ChunkSumBest fuel E Ed R splits a n = x)
    (hy : u2JobsFromBest fuel E Ed R splits b = y) (hab : a + n = b := by rfl) :
    u2JobsFromBest fuel E Ed R splits a = x + y := by
  subst hab hx hy
  unfold u2JobsFromBest u2ChunkSumBest
  calc _ = sumTA ((((u2Jobs splits R).drop a).take n ++
        ((u2Jobs splits R).drop a).drop n).map (u2JobValBest fuel E Ed)) := by
        rw [List.take_append_drop]
    _ = _ := by rw [List.map_append, sumTA_append, List.drop_drop]

theorem u2JobsFromBest_of_length {fuel E Ed R : Nat} {splits : List (List Nat)} {a : Nat}
    (h : (u2Jobs splits R).length ≤ a) : u2JobsFromBest fuel E Ed R splits a = 0 := by
  simp [u2JobsFromBest, List.drop_eq_nil_of_le h, sumTA]

/-- The threshold for open mass below `2^{-t}`, in the units `2^{-R} / potD` of `exploreText`
(`omega u2-best R t td` runs `u2TallyBest fuel R (u2Thresh R t) (u2Thresh R td)`). -/
def u2Thresh (R t : Nat) : Nat := 2 ^ (R + 32) / 2 ^ t

/-- The splits of `omega u2-run`: refine every unfinished job with at least 8 text bits left,
level by level, until there are at least `target` jobs. Any splits give sound bounds
(`omega2_bounds_jobsBest`), but a job does not apply the text check at its own root, so finer
splits lose a little. -/
def runSplits (R target : Nat) : List (List Nat) := Id.run do
  let mut splits : List (List Nat) := []
  for _ in [0:R / 4] do
    let jobs := u2Jobs splits R
    if jobs.length ≥ target then break
    let more := jobs.filter fun (_, b, s) => b ≥ 8 && s.finish.isNone
    if more.isEmpty then break
    splits := splits ++ more.map (·.1)
  return splits

end Chaitin.U2
