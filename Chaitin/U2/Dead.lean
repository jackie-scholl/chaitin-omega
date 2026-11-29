import Chaitin.U2.Machine
import Std.Data.TreeMap

/-!
# A proved check that `%` is unreachable in U2

`deadFrom P T budget pc regs` tries to show that no run of `P` from label `pc` with registers
`regs` ever executes `%`, whatever data it reads. `Chaitin.U2.deadFrom_sound` proves it.

An abstract register is `exact n` or `ge n` (any value `≥ n`). Values are capped at `T`
(`DVal.norm`), so there are finitely many abstract configurations. The abstract step `dsucc`
covers the concrete one for every data bit:
* `!R` gives `exact 0` and `exact 1`, and `+` adds lower bounds;
* `=R1,X,R3` takes the equal branch unless the two values are provably different, with both
  sides refined to their meet, and jumps to every label the refined `R3` allows; it takes the
  unequal branch unless the two sides are the same register or equal exact values, refining
  `ge n` against `exact n` to `ge (n+1)`;
* `%` might halt, so `dsucc` gives `none` there.

`deadFrom` is `closedFrom` at `dsucc`: a worklist (`wSearch`) collects the configurations
reachable from the start, in a tree map keyed by `DConf.key`, so that the kernel can evaluate it
(a hash set's hash is opaque to the kernel). The proof does not rely on the search: `closedFrom`
checks that the set it returns contains the start and is closed under the step. The dead check
on unfinished text (`Chaitin.U2.TextDead`) is `closedFrom` at another step: the same
instruction step `DConf.istep`, with a jump that fails where `dsucc` lists every label.
-/

namespace Chaitin.U2

/-- An abstract register value: exactly `n`, or any value `≥ n`. -/
inductive DVal where
  | exact (n : Nat)
  | ge (n : Nat)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Widen to the cap `T`: an exact value from `T` on, or a lower bound above `T`, becomes
`≥ T`. -/
def DVal.norm (T : Nat) : DVal → DVal
  | .exact n => if n < T then .exact n else .ge T
  | .ge n => .ge (min n T)

/-- The least value allowed. -/
def DVal.lo : DVal → Nat
  | .exact n | .ge n => n

/-- The abstract sum: exact if both are, otherwise at least the sum of the lower bounds. -/
def DVal.add : DVal → DVal → DVal
  | .exact a, .exact b => .exact (a + b)
  | a, b => .ge (a.lo + b.lo)

/-- Some value is in both. -/
def DVal.canEq : DVal → DVal → Bool
  | .exact a, .exact b => a == b
  | .exact a, .ge b => b ≤ a
  | .ge a, .exact b => a ≤ b
  | .ge _, .ge _ => true

/-- The intersection, when it is nonempty. -/
def DVal.meet : DVal → DVal → DVal
  | .exact a, _ => .exact a
  | .ge _, .exact b => .exact b
  | .ge a, .ge b => .ge (max a b)

/-- Every value of the first equals every value of the second. -/
def DVal.surelyEq : DVal → DVal → Bool
  | .exact a, .exact b => a == b
  | _, _ => false

/-- The values of the first that differ from some value of the second, when the second is
exact. -/
def DVal.avoid : DVal → DVal → DVal
  | .ge p, .exact q => if p = q then .ge (p + 1) else .ge p
  | a, _ => a

/-- An abstract configuration: a label and abstract register values, for any data. -/
structure DConf where
  /-- The label of the next instruction. -/
  pc : Nat
  /-- The abstract register values. -/
  regs : Array DVal
  deriving DecidableEq, Repr

/-- An injective code of a value as a number, for `DConf.key`. -/
def DVal.code : DVal → Nat
  | .exact n => 2 * n
  | .ge n => 2 * n + 1

/-- An injective key, for `DSet`. -/
def DConf.key (a : DConf) : List Nat := a.pc :: a.regs.toList.map DVal.code

/-- A set of abstract configurations, each stored under its key. -/
abbrev DSet := Std.TreeMap (List Nat) DConf

/-- `a` is in `H`. Unlike `H.contains a.key`, this does not rely on the key being injective. -/
def DSet.has (H : DSet) (a : DConf) : Bool := H[a.key]? == some a

/-- The abstract value of register `r` (exactly `0` if out of range, as in `Config.get`). -/
def DConf.get (a : DConf) (r : Nat) : DVal := a.regs.getD r (.exact 0)

/-- Set register `r` to `v` (no change if out of range). -/
def DConf.put (a : DConf) (r : Nat) (v : DVal) : DConf := { a with regs := a.regs.setIfInBounds r v }

/-- Move to the next instruction. -/
def DConf.adv (a : DConf) : DConf := { a with pc := a.pc + 1 }

/-- The abstract value of an operand. -/
def DConf.val (a : DConf) : Arg → DVal
  | .reg r => a.get r
  | .const k => .exact k

/-- The configurations at every label below `size` that `v` allows. -/
def DConf.jumps (a : DConf) (size : Nat) : DVal → List DConf
  | .exact l => if l < size then [{ a with pc := l }] else []
  | .ge l => (List.range' l (size - l)).map fun l => { a with pc := l }

/-- The abstract successors of `i` at `a`, or `none` at `%`. A jump to a label that `v` allows
goes to `J b v` for the refined configuration `b`, or fails if that is `none`. -/
@[inline] def DConf.istep (T : Nat) (J : DConf → DVal → Option (List DConf)) (a : DConf) :
    Instr → Option (List DConf)
  | .halt => none
  | .read r => some [(a.put r (.exact 0)).adv, (a.put r (.exact 1)).adv]
  | .set r x => some [(a.put r ((a.val x).norm T)).adv]
  | .add r x => some [(a.put r (((a.get r).add (a.val x)).norm T)).adv]
  | .eq r x t =>
    let A := a.get r
    let B := a.val x
    let same : Bool := match x with
      | .reg s => s == r
      | .const _ => false
    let eqs :=
      if A.canEq B then
        let m := A.meet B
        let a1 := a.put r m
        let a1 := match x with
          | .reg s => a1.put s m
          | .const _ => a1
        J a1 (a1.get t)
      else some []
    let neqs :=
      if same || A.surelyEq B then []
      else
        let a1 := a.put r (A.avoid B)
        let a1 := match x with
          | .reg s => a1.put s (B.avoid A)
          | .const _ => a1
        [a1.adv]
    eqs.map (· ++ neqs)

/-- The abstract successors, or `none` if the configuration might halt. -/
def dsucc (P : Program) (T : Nat) (a : DConf) : Option (List DConf) :=
  match P.body[a.pc]? with
  | none => some []
  | some i => a.istep T (fun b v => some (b.jumps P.body.size v)) i

/-! ## Closure under an abstract step -/

/-- Worklist search under the abstract step `succ` from `stack`; `seen` holds every
configuration found so far. `none` if `succ` fails somewhere, or the search runs out of `n`
steps. -/
def wSearch (succ : DConf → Option (List DConf)) : Nat → List DConf → DSet → Option DSet
  | 0, _, _ => none
  | _ + 1, [], seen => some seen
  | n + 1, a :: stack, seen =>
    match succ a with
    | none => none
    | some next =>
      let (stack, seen) := next.foldl (init := (stack, seen)) fun (st, sn) b =>
        let k := b.key
        if sn.contains k then (st, sn) else (b :: st, sn.insert k b)
      wSearch succ n stack seen

/-- Every configuration of `H` has successors, all in `H`. -/
def wClosed (succ : DConf → Option (List DConf)) (H : DSet) : Bool :=
  H.toList.all fun (_, a) =>
    match succ a with
    | none => false
    | some L => L.all H.has

/-- A set that contains `a0` and is closed under `succ` was found within `budget` steps
(`Chaitin.U2.closedFrom_sound`; compiled code runs `Chaitin.U2.closedFromFast`). -/
def closedFrom (succ : DConf → Option (List DConf)) (budget : Nat) (a0 : DConf) : Bool :=
  match wSearch succ budget [a0] ((∅ : DSet).insert a0.key a0) with
  | none => false
  | some H => H.has a0 && wClosed succ H

/-- The abstract configuration of concrete registers at label `pc`, widened to the cap `T`. -/
def DConf.ofConcrete (T pc : Nat) (regs : Array Nat) : DConf :=
  ⟨pc, regs.map fun v => (DVal.exact v).norm T⟩

/-- The cap on abstract values of `deadFrom` in the explorers. -/
def deadCap : Nat := 64

/-- The search budget of `deadFrom` in the explorers. -/
def deadBudget : Nat := 2000

/-- No run from `(pc, regs)` halts, for any data (`Chaitin.U2.deadFrom_sound`). -/
def deadFrom (P : Program) (T budget pc : Nat) (regs : Array Nat) : Bool :=
  closedFrom (dsucc P T) budget (DConf.ofConcrete T pc regs)

end Chaitin.U2
