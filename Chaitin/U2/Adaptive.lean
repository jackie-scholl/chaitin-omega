import Chaitin.U2.Jobs

/-!
# Adaptive exploration: a threshold on the residual instead of a uniform depth

`exploreTP` cuts every text prefix at the same depth, although the mass a leaf leaves open
differs by orders of magnitude between parser states (after `=` the potential is below
`2^{-20}`, idle text far higher). `exploreTA` cuts by the open mass itself. Everything is in
units of `2^{-R}` for a hard maximum depth `R`, so a node with `b` bits left weighs `2^b`:

* a text node at a symbol boundary with parser state `s` is expanded into its 16 symbols when
  `b ≥ 4` and `E ≤ 2^b · pot s`, and is otherwise a leaf charged `2^b · pot s` (in units of
  `2^{-R} / D`, as in `exploreTP`);
* a data node (a complete program whose run reads past its data, and that `dead` does not show
  dead) gets a *leaf charge* `(lo, hi) := ch P c` at the configuration `c` of the read, in units
  of `1 / D` of its weight. It is expanded into its two data bits when `b > 0`, `lo < hi` and
  `Ed ≤ 2^b · (hi - lo)`, and is otherwise a leaf charged `2^b · lo` below and `2^b · hi` above.

The soundness of a leaf charge is `LeafCharge.Sound` (`Chaitin.U2.AdaptiveSound`): `lo ≤ D · h ≤
hi` for the halting mass `h` from every reachable configuration that reads past its data. The
trivial charge `(0, D)` (`chargeFull`) is the full weight of `exploreTP`; with both thresholds
`0` the adaptive tally is `exploreTP`'s with no data margin (`exploreTA_zero`).

`u2JobValA`, `u2ChunkSumA` and `u2JobsFromA` are the jobs of `Chaitin.U2.Jobs` with the adaptive
values, for chunked certificates over the same frontiers.
-/

namespace Chaitin.U2

/-- Weights in units of `2^{-R}` (`halt`, `undec`) and of `2^{-R} / D` (`text`, `dlo`, `dhi`), and
the numbers of nodes visited. -/
structure ATally where
  halt : Nat
  /-- Runs still going after `fuel` steps. -/
  undec : Nat
  /-- Open text leaves. -/
  text : Nat
  /-- The lower charges of the data leaves (and, in `Chaitin.U2.exploreTB`, of the open text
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

/-- The bounds `(lo, hi)` on the halting mass from the configuration `c` of `P` that reads past
its data, in units of `1 / D` of its weight. -/
abbrev LeafCharge := Program → Config → Nat × Nat

/-- The full weight: nothing below, everything above. -/
def chargeFull (D : Nat) : LeafCharge := fun _ _ => (0, D)

/-- Nothing at a configuration that `dead` shows dead, and the full weight otherwise. -/
def chargeDead (D : Nat) (dead : DeadCheck) : LeafCharge := fun P c =>
  if dead P c.pc c.regs then (0, 0) else (0, D)

/-- A data node: like `exploreDR`, from the state of `brentS` on the current data, with `b` bits
left, stopping early where the leaf charge leaves less than `Ed` open. -/
def exploreDA (dead : DeadCheck) (ch : LeafCharge) (Ed : Nat) (P : Program) :
    Nat → Nat → Config → Config → Nat → Nat → ATally
  | b, n, sp, c, pow, lam =>
    match brentS P n sp c pow lam with
    | .halt => ⟨2 ^ b, 0, 0, 0, 0, 0, 1⟩
    | .fatal | .loops => ⟨0, 0, 0, 0, 0, 0, 1⟩
    | .undecided c =>
      if dead P c.pc c.regs then ⟨0, 0, 0, 0, 0, 0, 1⟩ else ⟨0, 2 ^ b, 0, 0, 0, 0, 1⟩
    | .eof m sp c pow lam =>
      if dead P c.pc c.regs then ⟨0, 0, 0, 0, 0, 0, 1⟩
      else
        let q := ch P c
        match b with
        | 0 => ⟨0, 0, 0, q.1, q.2, 0, 1⟩
        | b + 1 =>
          if q.1 < q.2 ∧ Ed ≤ 2 ^ (b + 1) * (q.2 - q.1) then
            ⟨0, 0, 0, 0, 0, 0, 1⟩ + (exploreDA dead ch Ed P b m (sp.push false) (c.push false) pow lam +
              exploreDA dead ch Ed P b m (sp.push true) (c.push true) pow lam)
          else ⟨0, 0, 0, 2 ^ (b + 1) * q.1, 2 ^ (b + 1) * q.2, 0, 1⟩

/-- A complete program with the data `d` and `b` bits left. -/
def exploreDAS (dead : DeadCheck) (ch : LeafCharge) (Ed : Nat) (P : Program) (fuel b : Nat)
    (d : List Bool) : ATally :=
  exploreDA dead ch Ed P b fuel (P.start d) (P.start d) 1 0

/-- The texts below the parser state `s`, at a symbol boundary, with `b` bits left, stopping
early where the potential leaves less than `E` open. -/
def exploreTA (dead : DeadCheck) (ch : LeafCharge) (fuel : Nat) (pot : PState → Nat)
    (E Ed : Nat) : Nat → PState → ATally
  | b + 4, s =>
    if E ≤ 2 ^ (b + 4) * pot s then
      ⟨0, 0, 0, 0, 0, 1, 0⟩ + (List.finRange 16).foldr (init := 0) fun c acc =>
        (match feed s c with
          | none => 0
          | some s' =>
            match s'.finish with
            | some (P, d) => exploreDAS dead ch Ed P fuel b d
            | none => exploreTA dead ch fuel pot E Ed b s') + acc
    else ⟨0, 0, 2 ^ (b + 4) * pot s, 0, 0, 1, 0⟩
  | b, s => ⟨0, 0, 2 ^ b * pot s, 0, 0, 1, 0⟩

/-- The adaptive tally of `Ω_U2` with depth at most `R`, thresholds `E` (text) and `Ed` (data),
`deadFrom`, the potential, and the leaf charge `ch` in units of `1 / potD`. -/
def u2TallyAWith (ch : LeafCharge) (fuel R E Ed : Nat) : ATally :=
  exploreTA u2Dead ch fuel u2Pot E Ed R PState.init

def u2TallyA (fuel R E Ed : Nat) : ATally := u2TallyAWith (chargeFull potD) fuel R E Ed

/-- `(lo, hi)`: `lo / 2^R ≤ Ω_U2 ≤ hi / 2^R` (`Chaitin.U2.omega2_bounds_adaptive`). -/
def u2BoundsA (fuel R E Ed : Nat) : Nat × Nat :=
  let t := u2TallyA fuel R E Ed
  (t.lo potD, t.hi potD)

/-! ## Jobs -/

def sumTA : List ATally → ATally := List.foldr (· + ·) 0

/-- The adaptive tally below a job of `Chaitin.U2.Jobs`, whose bits left now count to `R`. -/
def u2JobValA (ch : LeafCharge) (fuel E Ed : Nat) (j : Job) : ATally :=
  match j.2.2.finish with
  | some (P, d) => exploreDAS u2Dead ch Ed P fuel j.2.1 d
  | none => exploreTA u2Dead ch fuel u2Pot E Ed j.2.1 j.2.2

def u2ChunkSumA (ch : LeafCharge) (fuel E Ed R : Nat) (splits : List (List Nat)) (a n : Nat) :
    ATally :=
  sumTA ((((u2Jobs splits R).drop a).take n).map (u2JobValA ch fuel E Ed))

def u2JobsFromA (ch : LeafCharge) (fuel E Ed R : Nat) (splits : List (List Nat)) (a : Nat) :
    ATally :=
  sumTA (((u2Jobs splits R).drop a).map (u2JobValA ch fuel E Ed))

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

theorem u2JobsFromA_step {ch : LeafCharge} {fuel E Ed R : Nat} {splits : List (List Nat)}
    {a n b : Nat} {x y : ATally}
    (hx : u2ChunkSumA ch fuel E Ed R splits a n = x) (hy : u2JobsFromA ch fuel E Ed R splits b = y)
    (hab : a + n = b := by rfl) : u2JobsFromA ch fuel E Ed R splits a = x + y := by
  subst hab hx hy
  unfold u2JobsFromA u2ChunkSumA
  calc _ = sumTA ((((u2Jobs splits R).drop a).take n ++
        ((u2Jobs splits R).drop a).drop n).map (u2JobValA ch fuel E Ed)) := by
        rw [List.take_append_drop]
    _ = _ := by rw [List.map_append, sumTA_append, List.drop_drop]

theorem u2JobsFromA_of_length {ch : LeafCharge} {fuel E Ed R : Nat} {splits : List (List Nat)}
    {a : Nat} (h : (u2Jobs splits R).length ≤ a) : u2JobsFromA ch fuel E Ed R splits a = 0 := by
  simp [u2JobsFromA, List.drop_eq_nil_of_le h, sumTA]

end Chaitin.U2
