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

/-- An abstract configuration, with values (`DVal`) capped at a cap `T`, as in `deadFrom`.
`rel[i * n + j]`, when known, is the exact difference `x_j - x_i` of the registers `i` and `j`,
with `|d| ≤ T`. -/
structure AConf where
  /-- The label of the next instruction. -/
  pc : Nat
  /-- The abstract register values. -/
  regs : Array DVal
  /-- The known differences between registers, `n × n` row by row. -/
  rel : Array (Option Int)
  deriving DecidableEq, Hashable, Repr

/-- The abstract value of register `r` (exactly `0` if out of range). -/
def AConf.get (a : AConf) (r : Nat) : DVal := a.regs.getD r (.exact 0)

/-- The known difference `x_j - x_i`. -/
def AConf.d (a : AConf) (i j : Nat) : Option Int :=
  if i = j then some 0 else (a.rel.getD (i * a.regs.size + j) none)

/-- The abstract value of an operand, a constant widened to the cap `T`. -/
def AConf.val (T : Nat) (a : AConf) : Arg → DVal
  | .reg r => a.get r
  | .const k => (DVal.exact k).norm T

/-- Move to the next instruction. -/
def AConf.adv (a : AConf) : AConf := { a with pc := a.pc + 1 }

/-- Forget a difference larger than the cap `T`. -/
def capDiff (T : Nat) (e : Option Int) : Option Int :=
  match e with
  | some k => if k.natAbs ≤ T then some k else none
  | none => none

/-- Give register `r` the value `v`, with `row j` the known differences `x_j - x_r` after the
assignment. Differences between exact values are filled in. -/
def AConf.assign (T : Nat) (a : AConf) (r : Nat) (v : DVal) (row : Nat → Option Int) :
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
      rel := (rel.setIfInBounds (r * n + j) e).setIfInBounds (j * n + r) (e.map (- ·))
  return { a with regs := regs, rel := rel }

/-- The known facts when `x_r = x_s`: both get the differences either one has. -/
def AConf.unify (a : AConf) (r s : Nat) : AConf := Id.run do
  let n := a.regs.size
  let mut rel := a.rel
  for j in [0:n] do
    let e := match a.d r j with
      | some k => some k
      | none => a.d s j
    for i in [r, s] do
      if i ≠ j then
        rel := (rel.setIfInBounds (i * n + j) e).setIfInBounds (j * n + i) (e.map (- ·))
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
      capDiff T (some ((regs.getD (k % n) 0 : Int) - regs.getD (k / n) 0))⟩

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
    match a.get (k / n), a.get (k % n) with
    | .exact p, .exact q => capDiff T (some ((q : Int) - p))
    | _, _ => none⟩

/-- `aDeadWith` from an abstract configuration of `deadFrom`: no run from a configuration that
`a` describes halts, for any data (`Chaitin.U2.aDeadD_sound`). -/
def aDeadD (P : Program) (T budget : Nat) (a : DConf) : Bool :=
  P.body.all (·.regsBelow a.regs.size) && closedFromHF (asucc T P) budget (AConf.ofD T a)

end Chaitin.U2
