import Chaitin.U2.Potential

/-!
# A dead check on unfinished U2 text

At a text prefix cut inside the program, the finished instructions (`PState.done`, reversed)
are a prefix of the body of every program that completes it (`Chaitin.U2.done_prefix_body`).
Every run starts at label 0 with every register `0`, so if the finished code, run abstractly
from there, can never leave the finished code, no completion halts, for any data: the whole
subtree below the prefix has halting mass 0.

`tsucc B T a` is the abstract step of `Chaitin.U2.Dead` (`dsucc`) on the finished body `B`,
except that it fails (`none`) where the run might escape `B`: at a label `≥ B.size` (code not
written yet), at `%`, and at a jump whose target could be `≥ B.size` (any `ge` target: in the
final program it is a legal label or an illegal branch, and the final size is unknown). It also
fails at an instruction that names a register outside the abstract configuration, which never
happens on a parser's finished code. The abstract start has `s.nregs` registers; registers that
later instructions introduce start at `0` too and the finished code never touches them, so the
proof pads the abstract configuration with `exact 0` up to the final register count.

`textDead T budget s` runs the worklist search of `Chaitin.U2.Dead` with `tsucc` and checks the
closure; `Chaitin.U2.textDead_sound` proves it. The result depends only on the finished code,
which changes only when an instruction is finished, that is when `feed` enters `ops op [] none`
or `data` (`PState.atBoundary`). An explorer that checks every child therefore loses nothing by
checking only there (`textCheck`).

`exploreTPX` is `exploreTP` with a text check: a child whose check holds adds nothing, and its
subtree is not walked. `Chaitin.U2.omega2_bounds_potX` proves `u2BoundsPotX`.
-/

namespace Chaitin.U2

/-! ## The abstract step on finished code -/

def Arg.regBelow (n : Nat) : Arg → Bool
  | .reg r => decide (r < n)
  | .const _ => true

/-- Every register the instruction names is below `n`. -/
def Instr.regsBelow (n : Nat) : Instr → Bool
  | .eq r x t => decide (r < n) && x.regBelow n && decide (t < n)
  | .set r x | .add r x => decide (r < n) && x.regBelow n
  | .read r => decide (r < n)
  | .halt => true

/-- The jump to the label `v` allows, if it is certainly below `size`. -/
def DConf.tjumps (a : DConf) (size : Nat) : DVal → Option (List DConf)
  | .exact l => if l < size then some [{ a with pc := l }] else none
  | .ge _ => none

/-- `dsucc` on the finished body `B`, or `none` if the configuration might halt or leave `B`. -/
def tsucc (B : Array Instr) (T : Nat) (a : DConf) : Option (List DConf) :=
  match B[a.pc]? with
  | none => none
  | some i =>
    if !i.regsBelow a.regs.size then none else
    match i with
    | .halt => none
    | .read r => some [(a.put r (.exact 0)).adv, (a.put r (.exact 1)).adv]
    | .set r x => some [(a.put r ((a.val x).norm T)).adv]
    | .add r x => some [(a.put r (((a.get r).add (a.val x)).norm T)).adv]
    | .eq r x t =>
      let A := a.get r
      let V := a.val x
      let same : Bool := match x with
        | .reg s => s == r
        | .const _ => false
      let eqs : Option (List DConf) :=
        if A.canEq V then
          let m := A.meet V
          let a1 := a.put r m
          let a1 := match x with
            | .reg s => a1.put s m
            | .const _ => a1
          a1.tjumps B.size (a1.get t)
        else some []
      let neqs :=
        if same || A.surelyEq V then []
        else
          let a1 := a.put r (A.avoid V)
          let a1 := match x with
            | .reg s => a1.put s (V.avoid A)
            | .const _ => a1
          [a1.adv]
      eqs.map (· ++ neqs)

/-! ## Closure under a step -/

/-- `dSearch` for any abstract step. -/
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

/-- A set that contains `a0` and is closed under `succ` was found within `budget` steps. -/
def closedFrom (succ : DConf → Option (List DConf)) (budget : Nat) (a0 : DConf) : Bool :=
  match wSearch succ budget [a0] ((∅ : DSet).insert a0.key a0) with
  | none => false
  | some H => H.has a0 && wClosed succ H

/-! ## The check -/

/-- Label 0, `n` registers at `0`. -/
def textStart (n : Nat) : DConf := ⟨0, Array.replicate n (.exact 0)⟩

/-- No run of a program whose body starts with `B` and that has at least `n` registers halts
from its start (`Chaitin.U2.textDeadBody_sound`). -/
def textDeadBody (B : Array Instr) (n T budget : Nat) : Bool :=
  closedFrom (tsucc B T) budget (textStart n)

/-- The concrete run of the finished code `B` from its start on the data `d` leaves `B` (an
illegal branch or a label past `B` in the program `⟨B, n⟩`) or halts within `fuel` steps. -/
def runEscapes (B : Array Instr) (n fuel : Nat) (d : List Bool) : Bool :=
  match run ⟨B, n⟩ fuel ⟨0, Array.replicate n 0, d⟩ with
  | .fatal | .halt => true
  | _ => false

/-- The concrete run of `B` on all-zero or all-one data leaves `B` within a few steps. Then
`textDeadBody` fails too, since its abstract configurations cover both runs; this rules out
most bodies more cheaply. -/
def textEscapes (B : Array Instr) (n : Nat) : Bool :=
  let fuel := 2 * B.size + 2
  runEscapes B n fuel (List.replicate fuel false) || runEscapes B n fuel (List.replicate fuel true)

/-- No word that extends a text prefix with parser state `s` halts (`Chaitin.U2.textDead_sound`). -/
def textDead (T budget : Nat) (s : PState) : Bool :=
  let B := s.done.reverse.toArray
  !textEscapes B s.nregs && textDeadBody B s.nregs T budget

/-- `feed` just finished an instruction: the finished code differs from the parent state's. -/
def PState.atBoundary (s : PState) : Bool :=
  match s.mode with
  | .ops _ [] .none => true
  | .data _ => true
  | _ => false

/-! ## The explorer with a text check -/

/-- A check that no word extending a text prefix with this parser state halts. -/
abbrev TextCheck := PState → Bool

/-- `textDead` at the states where an instruction was just finished, with `deadFrom`'s cap and
budget. -/
def textCheckWith (T budget : Nat) : TextCheck := fun s => s.atBoundary && textDead T budget s

/-- The cap on abstract values and the search budget of `textCheck`. Bodies that need a larger
cap are rare: up to 60 bits of text a cap of 8 proves as much as 64, and searches with it are
smaller. -/
def textCap : Nat := 8

def textBudget : Nat := 2000

def textCheck : TextCheck := textCheckWith textCap textBudget

/-- `textDead` at every state. -/
def textCheckAll : TextCheck := textDead textCap textBudget

/-- `exploreTP`, except that a text child on which `chk` holds adds nothing and is not walked. -/
def exploreTPX (dead : DeadCheck) (chk : TextCheck) (fuel : Nat) (pot : PState → Nat) (k : Nat) :
    Nat → PState → Tally
  | b + 4, s => (List.finRange 16).foldr (init := 0) fun c acc =>
      (match feed s c with
        | none => 0
        | some s' =>
          match s'.finish with
          | some (P, d) => exploreDS dead P fuel (b + k) d
          | none => if chk s' then 0 else exploreTPX dead chk fuel pot k b s') + acc
  | b, s => ⟨0, 2 ^ (b + k) * pot s, 0, 0⟩

/-- The text states `exploreTPX` visits (with the root) and the complete programs it reaches. -/
def textNodesX (chk : TextCheck) : Nat → PState → Nat × Nat
  | b + 4, s => (List.finRange 16).foldl (init := (1, 0)) fun (nt, np) c =>
      match feed s c with
      | none => (nt, np)
      | some s' =>
        match s'.finish with
        | some _ => (nt, np + 1)
        | none =>
          if chk s' then (nt, np) else
          let (a, b) := textNodesX chk b s'
          (nt + a, np + b)
  | _, _ => (1, 0)

/-- `u2TallyPotWith` with the text check `chk`. -/
def u2TallyPotXWith (chk : TextCheck) (T budget fuel r k : Nat) : Tally :=
  let tb := mkPotTable potRounds
  let ok := tb.ok
  exploreTPX (fun P pc regs => deadFrom P T budget pc regs) chk fuel (tb.potIf ok) k r PState.init

def u2TallyPotX (fuel r k : Nat) : Tally := u2TallyPotXWith textCheck deadCap deadBudget fuel r k

/-- `(lo, hi)`: `lo / 2^(r+k) ≤ Ω_U2 ≤ hi / 2^(r+k)` (`Chaitin.U2.omega2_bounds_potX`). -/
def u2BoundsPotX (fuel r k : Nat) : Nat × Nat :=
  let t := u2TallyPotX fuel r k
  (t.halt, t.hiPot)

end Chaitin.U2
