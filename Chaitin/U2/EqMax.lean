module

public import Chaitin.U2.Best

/-!
# Keeping the lower bound of an expanded node

Where the combined explorer expands a text node, the lower charges of its children may sum to
less than the node's own lower charge: inside `=`, a child whose upper charge is below `E / 2^min`
gets no bound over the completions of the `=` (`EqLook.leafLo`), and the children's own bounds
round down. Both are sound lower bounds on the mass below the node, so their maximum is too.
`exploreTextSM` is `exploreTextS` with the lower bound of each expanded node raised to its own
leaf charge (`Tally.raiseLo`), inside `=` only (`MaxAt.eq`) or at every node (`MaxAt.all`).
-/

@[expose] public section

namespace Chaitin.U2

/-- `t` with its lower bound raised to `x`, in units of `1 / potD`. -/
def Tally.raiseLo (x : Nat) (t : Tally) : Tally :=
  if t.loS potD < x then { t with dlo := t.dlo + (x - t.loS potD) } else t

/-- Where an expanded node keeps its own lower charge `potLoE` over completions of `d` symbols. -/
inductive MaxAt where
  /-- Inside `=`. -/
  | eq (d : Nat)
  /-- At every expanded node. -/
  | all (d : Nat)
  deriving DecidableEq, Repr

/-- The most symbols of the completions. -/
def MaxAt.depth : MaxAt → Nat
  | .eq d | .all d => d

/-- Whether an expanded node with parser state `s` keeps its own lower charge. -/
def MaxAt.test : MaxAt → PState → Bool
  | .all _, _ => true
  | .eq _, s => match s.mode with
    | .ops .eq _ _ => true
    | _ => false

/-- `exploreTextS`, with the lower bound of each expanded node where `mx` holds raised to its own
lower charge `EqLook.leafLo`. -/
def exploreTextSM (mx : MaxAt) (K : Parts BTable) (fuel : Nat) (F : Array Nat) (prm : DBParams)
    (e : EqLook) (E Ed : Nat) : Nat → List Instr × Nat → Thunk (Option DGraph) → PState → Tally
  | b + 4, qc, g, s =>
    let hi := K.pot s
    let lo := potLoQ F s qc.2
    if K.expand.test E (b + 4) hi lo then
      let m : Thunk (Option Memo) := Thunk.mk fun _ => memoAt K.chk prm s
      let t := (List.finRange 16).foldr (init := .tnode) fun c acc =>
        (match feed s c with
          | none => 0
          | some s' =>
            match s'.finish with
            | some (P, d) => exploreDataM K fuel Ed m.get P b d
            | none =>
              match (if s'.atBoundary then Memo.for m.get s' else none) with
              | some mm =>
                if mm.dead then 0
                else exploreTextSM mx K fuel F prm e E Ed b (mm.key.1, mm.q.get.1) mm.g s'
              | none =>
                if K.chk s' then 0
                else exploreTextSM mx K fuel F prm e E Ed b (qCache prm qc s'.done)
                  (gCache prm qc g s'.done) s') + acc
      if mx.test s then t.raiseLo (2 ^ (b + 4) * potLoE F prm mx.depth g s qc.2) else t
    else .tnode + .ofText (2 ^ (b + 4) * e.leafLo F prm E (b + 4) hi g s qc.2) (2 ^ (b + 4) * hi)
  | b, qc, g, s =>
    .tnode + .ofText (2 ^ b * e.leafLo F prm E b (K.pot s) g s qc.2) (2 ^ b * K.pot s)

/-- `jobValS` with `exploreTextSM`. -/
def jobValSM (mx : MaxAt) (K : Parts BTable) (F : Array Nat) (prm : DBParams) (e : EqLook)
    (fuel E Ed : Nat) (j : Job) : Tally :=
  match j.state.finish with
  | some (P, d) => exploreDataS K.dead potD K.ch Ed P fuel j.bits d
  | none =>
    if K.chk j.state then 0
    else exploreTextSM mx K fuel F prm e E Ed j.bits (j.state.done, qOf prm j.state.done)
      (Thunk.mk fun _ => eqGraph prm j.state.done) j.state

end Chaitin.U2
