module

public import Chaitin.U2.Best

/-!
# The relational dead check by its earlier code, for measuring

A copy of `Chaitin.U2.aDeadWith` and the definitions it runs as they were before their
representation, hash, equality and loops were made cheaper: the known differences as an array of
`Option Int` (an object for each known one, which every copy of the array counts and frees), the
derived `Hashable` and `DecidableEq` of the abstract configuration, which call the instances of
`DVal`, `Option` and `Int` for each entry, `AConf.assign`, `AConf.d` and `capDiff` compiled once,
with the row of differences of `assign` as a closure, and `AConf.unify` looping over the list
`[r, s]`. They compute the same values. `omega u2-compare` runs them as the variant
`oldrel` (`Chaitin.U2.Compare`), to measure the new code against them on the same jobs.
Untrusted: nothing here is proved, and no certificate runs it.
-/

@[expose] public section

namespace Chaitin.U2.Old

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

/-- `Chaitin.U2.aDeadWith` by this module's copies: whether every register `P` names is in `regs`
and the configurations reachable under `asucc T` close within `budget` steps, none at `%`. -/
def aDeadWith (P : Program) (T budget pc : Nat) (regs : Array Nat) : Bool :=
  P.body.all (·.regsBelow regs.size) &&
    closedFromHFWith (budgetCapacity budget) (asucc T P) budget (AConf.ofConcrete T pc regs)

/-- `Chaitin.U2.deadWith` with the relational check `aDeadWith` of this module, the caps in the
order that compiled code runs them (`Chaitin.U2.deadWithF`). -/
def deadWith (cap budget : Nat) (rel : Bool) (rcap rbudget : Nat) : DeadCheck :=
  fun P pc regs =>
    deadFrom P deadRetryCap budget pc regs || deadFrom P cap budget pc regs ||
      (rel && aDeadWith P rcap rbudget pc regs)

end Chaitin.U2.Old
