module

public import Chaitin.U2.TextDead

/-!
# The relational dead check

`aDeadWith P T budget pc regs` tries to show that no run of `P` from label `pc` with registers
`regs` ever executes `%`, whatever data it reads, keeping the exact differences between
registers that `deadFrom` (`Chaitin.U2.Dead`) forgets. `aDead` is it at the cap `deadCap`.
`Chaitin.U2.aDeadWith_sound` (in `Chaitin.U2.RelDeadSound`) proves it.

An abstract register is `exact n` (`n < T`) or `ge n` (any value `≥ n`, `n ≤ T`), and a known
difference `x_j - x_i` of two registers has `|d| ≤ T`, so there are finitely many abstract
configurations. The abstract step covers the concrete one for every data bit: `!R` gives
`exact 0` and `exact 1`; `+` adds lower bounds; `=R1,X,R3` takes the equal branch unless the
values are provably different, refining both sides to their meet, and the unequal branch unless
they are provably equal (the same register, or equal exact values), refining `ge n ≠ exact n` to
`ge (n+1)`; the jump goes to every label the abstract `R3` allows. A worklist collects the
configurations reachable from the start. If it closes within the budget and none is at `%`, no
run from the start ever halts.
-/

@[expose] public section

namespace Chaitin.U2

/-- The code of a known difference in `AConf.rel`: `0` if it is unknown, `2k + 1` for `k`
(`relDec` reads it back), so that the array holds small integers rather than an object for each
known difference, which every copy of the array would count and free. -/
@[inline] def relEnc : Option Int → Int
  | none => 0
  | some k => 2 * k + 1

/-- The known difference of a code of `relEnc`. -/
@[inline] def relDec (x : Int) : Option Int := if x = 0 then none else some ((x - 1) / 2)

/-- The known difference at the index `k` of an array of codes (unknown out of range). -/
@[inline] def relGet (rel : Array Int) (k : Nat) : Option Int := relDec (rel.getD k 0)

/-- Record the difference `e` at the index `k` of an array of codes (no change out of range). -/
@[inline] def relSet (rel : Array Int) (k : Nat) (e : Option Int) : Array Int :=
  rel.setIfInBounds k (relEnc e)

/-- An abstract configuration, with values (`DVal`) capped at a cap `T`, as in `deadFrom`.
`relGet rel (i * n + j)`, when known, is the exact difference `x_j - x_i` of the registers `i`
and `j`, with `|d| ≤ T`. -/
structure AConf where
  /-- The label of the next instruction. -/
  pc : Nat
  /-- The abstract register values. -/
  regs : Array DVal
  /-- The codes (`relEnc`) of the known differences between registers, `n × n` row by row. -/
  rel : Array Int
  deriving DecidableEq, Repr

/-- Equality of abstract values, inlined where it is called. -/
@[inline] def DVal.eqF : DVal → DVal → Bool
  | .exact a, .exact b => a == b
  | .ge a, .ge b => a == b
  | _, _ => false

/-- Equality of abstract configurations, with the comparison of the values inlined in its loop
(`AConf.beq_iff`); the derived `DecidableEq` calls a function for each. The searches of
`aDeadWith` and `aDeadD` test it. -/
def AConf.beq (a b : AConf) : Bool :=
  a.pc == b.pc && a.regs.isEqv b.regs DVal.eqF && a.rel == b.rel

instance : BEq AConf := ⟨AConf.beq⟩

theorem DVal.eqF_eq : DVal.eqF = fun x y => x == y := by
  funext x y
  cases x <;> cases y <;> simp only [DVal.eqF] <;> rw [Bool.eq_iff_iff] <;> simp

theorem AConf.beq_iff {a b : AConf} : a.beq b = true ↔ a = b := by
  obtain ⟨p, r, d⟩ := a
  obtain ⟨p', r', d'⟩ := b
  simp only [AConf.beq, DVal.eqF_eq, Bool.and_eq_true, beq_iff_eq, AConf.mk.injEq]
  rw [show (r.isEqv r' fun x y => x == y) = (r == r') from rfl]
  simp [and_assoc]

instance : LawfulBEq AConf where
  eq_of_beq h := AConf.beq_iff.mp h
  rfl := AConf.beq_iff.mpr rfl

/-- The code of an abstract value for a hash. -/
@[inline] def DVal.code64 : DVal → UInt64
  | .exact n => n.toUInt64 <<< 1
  | .ge n => (n.toUInt64 <<< 1) ||| 1

/-- A hash of the label, the values and the codes of the differences, in one loop over each
array with the codes inlined (a derived instance calls the instances of `DVal` and `Int` for
each entry). The codes of the differences, the most entries, are combined by a multiplication
each (as FNV-1a does with bytes), and mixed once at the end. -/
instance : Hashable AConf where
  hash a :=
    let h := a.regs.foldl (init := a.pc.toUInt64) fun h v => mixHash h v.code64
    mixHash (a.rel.foldl (init := h) fun h e => (h ^^^ e.toInt64.toUInt64) * 0x100000001b3) 0

/-- The abstract value of register `r` (exactly `0` if out of range). -/
@[inline] def AConf.get (a : AConf) (r : Nat) : DVal := a.regs.getD r (.exact 0)

/-- The known difference `x_j - x_i`. -/
@[inline] def AConf.d (a : AConf) (i j : Nat) : Option Int :=
  if i = j then some 0 else relGet a.rel (i * a.regs.size + j)

/-- The abstract value of an operand, a constant widened to the cap `T`. -/
def AConf.val (T : Nat) (a : AConf) : Arg → DVal
  | .reg r => a.get r
  | .const k => (DVal.exact k).norm T

/-- Move to the next instruction. -/
@[inline] def AConf.adv (a : AConf) : AConf := { a with pc := a.pc + 1 }

/-- Forget a difference larger than the cap `T`. -/
@[inline] def capDiff (T : Nat) (e : Option Int) : Option Int :=
  match e with
  | some k => if k.natAbs ≤ T then some k else none
  | none => none

/-- Give register `r` the value `v`, with `row j` the known differences `x_j - x_r` after the
assignment. Differences between exact values are filled in. Inlined, so that each call in `asucc`
runs the loop with its own `row` in place, not as a closure. -/
@[inline] def AConf.assign (T : Nat) (a : AConf) (r : Nat) (v : DVal) (row : Nat → Option Int) :
    AConf := Id.run do
  let n := a.regs.size
  let v := v.norm T
  let regs := a.regs.setIfInBounds r v
  let mut rel := a.rel
  for j in [0:n] do
    if j ≠ r then
      let e := match row j, v, regs.getD j (.exact 0) with
        | some k, _, _ => some k
        | none, .exact p, .exact q => some ((q : Int) - p)
        | none, _, _ => none
      let e := capDiff T e
      rel := relSet (relSet rel (r * n + j) e) (j * n + r) (e.map (- ·))
  return { a with regs := regs, rel := rel }

/-- The known facts when `x_r = x_s`: both get the differences either one has. -/
def AConf.unify (a : AConf) (r s : Nat) : AConf := Id.run do
  let n := a.regs.size
  let mut rel := a.rel
  for j in [0:n] do
    let e := match a.d r j with
      | some k => some k
      | none => a.d s j
    if r ≠ j then
      rel := relSet (relSet rel (r * n + j) e) (j * n + r) (e.map (- ·))
    if s ≠ j then
      rel := relSet (relSet rel (s * n + j) e) (j * n + s) (e.map (- ·))
  return { a with rel := rel }

/-- The configurations at every label that an abstract `R3` value allows. -/
def AConf.jumps (a : AConf) (size : Nat) : DVal → List AConf
  | .exact l => if l < size then [{ a with pc := l }] else []
  | .ge l => (List.range' l (size - l)).map fun l => { a with pc := l }

/-- The value, if it is exact. -/
def DVal.exactVal? : DVal → Option Nat
  | .exact p => some p
  | .ge _ => none

/-- The abstract successors at the cap `T`, or `none` at `%`. -/
def asucc (T : Nat) (P : Program) (a : AConf) : Option (List AConf) :=
  match P.body[a.pc]? with
  | none => some []
  | some .halt => none
  | some (.read r) =>
    some [(a.assign T r (.exact 0) fun _ => none).adv,
      (a.assign T r (.exact 1) fun _ => none).adv]
  | some (.set r x) =>
    match x with
    | .const k => some [(a.assign T r (.exact k) fun _ => none).adv]
    | .reg s =>
      if s = r then some [a.adv]
      else some [(a.assign T r (a.get s) fun j => a.d s j).adv]
  | some (.add r x) =>
    let A := a.get r
    match x with
    | .const k => some [(a.assign T r (A.add (.exact k)) fun j => (a.d r j).map (· - k)).adv]
    | .reg s =>
      let B := a.get s
      if s = r then
        some [(a.assign T r (A.add A) fun j =>
          match a.d r j, A.exactVal? with
          | some e, some p => some (e - p)
          | _, _ => none).adv]
      else
        -- `x_j - (x_r + x_s)`, from `x_j - x_r` and `x_s`, or from `x_j - x_s` and `x_r`.
        some [(a.assign T r (A.add B) fun j =>
          if j = s then (A.exactVal?).map fun p => -(p : Int)
          else match a.d r j, B.exactVal?, a.d s j, A.exactVal? with
            | some e, some q, _, _ => some (e - q)
            | _, _, some e, some p => some (e - p)
            | _, _, _, _ => none).adv]
  | some (.eq r x t) =>
    let A := a.get r
    let B := a.val T x
    let known : Option Bool := match x with
      | .reg s => (a.d r s).map (· == 0)
      | .const _ => none
    let canEq := known.getD (A.canEq B)
    let canNeq := match known with
      | some k => !k
      | none => match A, B with
        | .exact p, .exact q => p != q
        | _, _ => true
    let eqs :=
      if canEq then
        let m := A.meet B
        let a1 := match x with
          | .reg s => ((a.unify r s).assign T r m fun j => a.d r j |>.orElse fun _ => a.d s j)
          | .const _ => a.assign T r m fun j => a.d r j
        let a1 := match x with
          | .reg s => { a1 with regs := a1.regs.setIfInBounds s (a1.get r) }
          | .const _ => a1
        a1.jumps P.body.size (a1.get t)
      else []
    let neqs :=
      if !canNeq then []
      else match A, B, x with
        | .ge p, .exact q, _ =>
          if p = q then [(a.assign T r (.ge (p + 1)) fun j => a.d r j).adv] else [a.adv]
        | .exact p, .ge q, .reg s =>
          if p = q then [(a.assign T s (.ge (q + 1)) fun j => a.d s j).adv] else [a.adv]
        | _, _, _ => [a.adv]
    some (eqs ++ neqs)

/-- The abstract configuration of concrete registers at label `pc`, at the cap `T`, with every
difference that is within the cap. -/
def AConf.ofConcrete (T pc : Nat) (regs : Array Nat) : AConf :=
  let n := regs.size
  ⟨pc, regs.map fun v => (DVal.exact v).norm T,
    (Array.range (n * n)).map fun k =>
      relEnc (capDiff T (some ((regs.getD (k % n) 0 : Int) - regs.getD (k / n) 0)))⟩

/-- No run from `(pc, regs)` halts, for any data (`Chaitin.U2.aDeadWith_sound`): every register
`P` names is in `regs`, and the configurations reachable under `asucc T` close within `budget`
steps (`closedFromHFWith`, which is `closedFromH` by `closedFromHFWith_eq`), none at `%`. The
set starts with room for `budgetCapacity budget` configurations. -/
def aDeadWith (P : Program) (T budget pc : Nat) (regs : Array Nat) : Bool :=
  P.body.all (·.regsBelow regs.size) &&
    closedFromHFWith (budgetCapacity budget) (asucc T P) budget (AConf.ofConcrete T pc regs)

/-- `aDeadWith` at the cap `deadCap`. -/
def aDead (P : Program) (budget pc : Nat) (regs : Array Nat) : Bool :=
  aDeadWith P deadCap budget pc regs

/-- The abstract configuration of `a`, with the difference of every two exact values that is
within the cap `T`. -/
def AConf.ofD (T : Nat) (a : DConf) : AConf :=
  let n := a.regs.size
  ⟨a.pc, a.regs, (Array.range (n * n)).map fun k =>
    relEnc (match a.get (k / n), a.get (k % n) with
      | .exact p, .exact q => capDiff T (some ((q : Int) - p))
      | _, _ => none)⟩

/-- `aDeadWith` from an abstract configuration of `deadFrom`: no run from a configuration that
`a` describes halts, for any data (`Chaitin.U2.aDeadD_sound`). -/
def aDeadD (P : Program) (T budget : Nat) (a : DConf) : Bool :=
  P.body.all (·.regsBelow a.regs.size) && closedFromHF (asucc T P) budget (AConf.ofD T a)

end Chaitin.U2
