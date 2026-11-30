module

public import Chaitin.U2.Dead
public import Chaitin.U2.Tally

/-!
# Bounds on the halting mass in data mode

At a configuration `(pc, regs)` whose next input bits are fair coin flips, the *halting mass*
`h(pc, regs)` is the probability that the run halts: the sum of `2^{-|x|}` over the bit strings
`x` with which the run from `⟨pc, regs, x⟩` halts (`Chaitin.U2.hmass`). A data prefix `p` whose
run reads past its data at `c` has `tail p = 2^{-|p|} · h(c.pc, c.regs)`
(`Chaitin.U2.tailOf_eq_hmass`). `deadFrom` (`Chaitin.U2.Dead`) proves `h = 0`; `dataBound`
gives an interval `lo ≤ potD · h ≤ hi`, sound by `Chaitin.U2.dataBound_sound`.

The nodes are the abstract configurations of `deadFrom` (`DConf`, values capped at `T`). With
a cap above every value the run reaches they are the concrete configurations. `bstep` sorts a
node by its instruction:
* `!R` is a *read*: the value is the average over the next bit of the two successors;
* `%` halts with value `1`, since the word may end there;
* every other node is a *choice* among the successors of `dsucc`, one of which is the concrete
  successor. `fail` is set when the concrete step might be an illegal branch (value `0`).

`bBuild` collects up to `budget` nodes reachable from the start into a `DGraph`, in breadth-first
order, with each node's successors as indices; a successor that did not fit gets an index past
the end and counts as unknown (value in `[0, 1]`). `DGraph.ok` checks the graph against `bstep`,
so the proof does not rely on the search.

* **lo** (`loIter`): starting from `0`, update nodes in place by the Bellman operator rounding
  down, taking the minimum at a choice (`0` if it may fail). Every update keeps
  `lo ≤ potD · h`, since `h` satisfies the same equations; no fixed point is needed.
* **hi** (`hiIter`): `0` at the nodes that cannot reach `%` or an unknown node, `potD`
  elsewhere, then updates rounding up, taking the maximum at a choice. `hiOk` checks that the
  result is a *super-solution*; then `hi ≥ potD · h`, by induction on the number of steps.

The combined explorer (`Chaitin.U2.Best`) charges its data leaves with these bounds, building
one `BTable` per program (`Chaitin.U2.chargerTable`).
-/

@[expose] public section

namespace Chaitin.U2

/-! ## The graph -/

/-- A node of the data-mode graph, with its successors. -/
inductive BStep where
  | halt
  | read (a0 a1 : DConf)
  /-- One of `L` is the concrete successor, unless `fail` and the step is an illegal branch. -/
  | choice (L : List DConf) (fail : Bool)

/-- The kind of node `a` and its successors, by the instruction at its `pc`; values are capped
at `T`. -/
def bstep (P : Program) (T : Nat) (a : DConf) : BStep :=
  match P.body[a.pc]? with
  | none => .choice [] true
  | some .halt => .halt
  | some (.read r) => .read (a.put r (.exact 0)).adv (a.put r (.exact 1)).adv
  | some (.eq r x t) => .choice ((dsucc P T a).getD [])
      ((a.get r).canEq (a.val x) && match a.get t with
        | .exact l => decide (P.body.size ≤ l)
        | .ge _ => true)
  | some (.set _ _) | some (.add _ _) => .choice ((dsucc P T a).getD []) false

/-- `BStep` with successors as indices into `DGraph.nodes`. -/
inductive GKind where
  | halt
  | read (i j : Nat)
  | choice (js : List Nat) (fail : Bool)
  deriving Inhabited

/-- A finite part of the data-mode graph, as parallel arrays indexed by node. -/
structure DGraph where
  /-- The abstract configuration of each node; node `0` is the start. -/
  nodes : Array DConf
  /-- Each node's kind, with its successors as indices into `nodes`. -/
  kinds : Array GKind

/-- Index `j` stands for `b`, or for an unknown node (past the end). -/
def DGraph.edgeOk (G : DGraph) (b : DConf) (j : Nat) : Bool :=
  decide (G.nodes.size ≤ j) || G.nodes[j]? == some b

/-- `edgeOk` for each successor and its index, the two lists of the same length. -/
def DGraph.edgesOk (G : DGraph) : List DConf → List Nat → Bool
  | [], [] => true
  | b :: L, j :: js => G.edgeOk b j && G.edgesOk L js
  | _, _ => false

/-- `k` is `bstep` of `a`, with indices that stand for its successors. -/
def DGraph.kindOk (P : Program) (T : Nat) (G : DGraph) (a : DConf) (k : GKind) : Bool :=
  match bstep P T a, k with
  | .halt, .halt => true
  | .read a0 a1, .read i j => G.edgeOk a0 i && G.edgeOk a1 j
  | .choice L f, .choice js f' => f == f' && G.edgesOk L js
  | _, _ => false

/-- Every node's kind is `bstep` of the node, with the right indices. -/
def DGraph.ok (P : Program) (T : Nat) (G : DGraph) : Bool :=
  G.kinds.size == G.nodes.size &&
    (List.range G.nodes.size).all fun i =>
      match G.nodes[i]?, G.kinds[i]? with
      | some a, some k => G.kindOk P T a k
      | _, _ => false

/-- The index of `b`, adding it if it is new and there is room for it. -/
def bIntern (budget : Nat) (b : DConf) (st : Array DConf × Std.TreeMap (List Nat) Nat) :
    Nat × (Array DConf × Std.TreeMap (List Nat) Nat) :=
  match st.2[b.key]? with
  | some j => (j, st)
  | none =>
    if st.1.size < budget then
      (st.1.size, (st.1.push b, st.2.insert b.key st.1.size))
    else (budget, st)

/-- `bIntern` of each configuration of the list in turn, with their indices. -/
def bInternAll (budget : Nat) :
    List DConf → Array DConf × Std.TreeMap (List Nat) Nat →
      List Nat × (Array DConf × Std.TreeMap (List Nat) Nat)
  | [], st => ([], st)
  | b :: L, st =>
    let (j, st) := bIntern budget b st
    let (js, st) := bInternAll budget L st
    (j :: js, st)

/-- Breadth-first: node `kinds.size` is the next one to expand. -/
def bBuildGo (P : Program) (T budget : Nat) :
    Nat → Array DConf → Array GKind → Std.TreeMap (List Nat) Nat →
      DGraph × Std.TreeMap (List Nat) Nat
  | 0, nodes, kinds, idx => (⟨nodes, kinds⟩, idx)
  | f + 1, nodes, kinds, idx =>
    match nodes[kinds.size]? with
    | none => (⟨nodes, kinds⟩, idx)
    | some a =>
      match bstep P T a with
      | .halt => bBuildGo P T budget f nodes (kinds.push .halt) idx
      | .read a0 a1 =>
        let (i, st) := bIntern budget a0 (nodes, idx)
        let (j, st) := bIntern budget a1 st
        bBuildGo P T budget f st.1 (kinds.push (.read i j)) st.2
      | .choice L fl =>
        let (js, st) := bInternAll budget L (nodes, idx)
        bBuildGo P T budget f st.1 (kinds.push (.choice js fl)) st.2

/-- The graph of up to `budget` nodes reachable from `a0`, and the index of each node's key. -/
def bBuild (P : Program) (T budget : Nat) (a0 : DConf) : DGraph × Std.TreeMap (List Nat) Nat :=
  bBuildGo P T budget (budget + 1) #[a0] #[] ((∅ : Std.TreeMap (List Nat) Nat).insert a0.key 0)

/-! ## The lower bound -/

/-- The minimum of a list, `0` for the empty list. -/
def minL : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: l => min x (minL (y :: l))

/-- The maximum of a list, `0` for the empty list. -/
def maxL : List Nat → Nat
  | [] => 0
  | x :: l => max x (maxL l)

/-- The Bellman operator at node `i`, rounding down, with unknown nodes at `0`. -/
def DGraph.loAt (G : DGraph) (v : Array Nat) (i : Nat) : Nat :=
  match G.kinds[i]? with
  | some .halt => potD
  | some (.read j0 j1) => (v.getD j0 0 + v.getD j1 0) / 2
  | some (.choice js f) => if f then 0 else minL (js.map (v.getD · 0))
  | none => 0

/-- Update nodes `i - 1, …, 0` in place. -/
def DGraph.loSweep (G : DGraph) : Nat → Array Nat → Array Nat
  | 0, v => v
  | i + 1, v => G.loSweep i (v.setIfInBounds i (G.loAt v i))

/-- At most `n` sweeps, stopping when one changes nothing. -/
def DGraph.loIter (G : DGraph) : Nat → Array Nat → Array Nat
  | 0, v => v
  | n + 1, v =>
    let v' := G.loSweep G.nodes.size v
    if v' == v then v else G.loIter n v'

/-! ## The upper bound -/

/-- The Bellman operator at node `i`, rounding up, with unknown nodes at `potD`. -/
def DGraph.hiAt (G : DGraph) (v : Array Nat) (i : Nat) : Nat :=
  match G.kinds[i]? with
  | some .halt => potD
  | some (.read j0 j1) => (v.getD j0 potD + v.getD j1 potD + 1) / 2
  | some (.choice js _) => maxL (js.map (v.getD · potD))
  | none => potD

/-- Update nodes `i - 1, …, 0` in place by `hiAt`. -/
def DGraph.hiSweep (G : DGraph) : Nat → Array Nat → Array Nat
  | 0, v => v
  | i + 1, v => G.hiSweep i (v.setIfInBounds i (G.hiAt v i))

/-- At most `n` sweeps of `hiSweep`, stopping when one changes nothing. -/
def DGraph.hiIter (G : DGraph) : Nat → Array Nat → Array Nat
  | 0, v => v
  | n + 1, v =>
    let v' := G.hiSweep G.nodes.size v
    if v' == v then v else G.hiIter n v'

/-- The successor indices of a node. -/
def GKind.succs : GKind → List Nat
  | .halt => []
  | .read i j => [i, j]
  | .choice js _ => js

/-- The nodes that can reach `%` or an unknown node (untrusted: `hiOk` checks the result). -/
def DGraph.reach (G : DGraph) : Array Bool := Id.run do
  let N := G.nodes.size
  let mut preds : Array (List Nat) := Array.replicate N []
  let mut mark : Array Bool := Array.replicate N false
  let mut stack : List Nat := []
  for i in [0:N] do
    let k := G.kinds.getD i .halt
    let seed := match k with
      | .halt => true
      | _ => k.succs.any (N ≤ ·)
    if seed then
      mark := mark.set! i true
      stack := i :: stack
    for j in k.succs do
      if j < N then preds := preds.modify j (i :: ·)
  for _ in [0:N + 1] do
    match stack with
    | [] => break
    | j :: rest =>
      stack := rest
      for i in preds.getD j [] do
        if !mark.getD i true then
          mark := mark.set! i true
          stack := i :: stack
  return mark

/-- The super-solution check: `hi ≥ potD` at `%`, `≥` each successor at a choice, and
`2 · hi ≥` the sum of the two successors at a read, with unknown nodes at `potD`. -/
def DGraph.hiOk (G : DGraph) (v : Array Nat) : Bool :=
  v.size == G.nodes.size &&
    (List.range G.nodes.size).all fun i =>
      match G.kinds[i]? with
      | some .halt => decide (potD ≤ v.getD i potD)
      | some (.read j0 j1) => decide (v.getD j0 potD + v.getD j1 potD ≤ 2 * v.getD i potD)
      | some (.choice js _) => js.all fun j => decide (v.getD j potD ≤ v.getD i potD)
      | none => false

/-! ## Tables -/

/-- The knobs of `dataBound`: the cap on abstract values, the node budget, and the most sweeps
for each bound. -/
structure DBParams where
  /-- The cap `T` on abstract register values. -/
  cap : Nat
  /-- The most nodes in the graph. -/
  budget : Nat
  /-- The most sweeps for the lower bound. -/
  loRounds : Nat
  /-- The most sweeps for the upper bound. -/
  hiRounds : Nat
  deriving Repr

/-- The parameters the explorers use unless told otherwise: the cap and budget of `deadFrom`. -/
def dbDefault : DBParams := ⟨deadCap, deadBudget, 200, 200⟩

/-- Bounds at every node of a graph: `lo[i] ≤ potD · h ≤ hi[i]` for every configuration that
`nodes[i]` describes, with `0` and `potD` past the ends of the arrays. -/
structure BTable where
  /-- The cap on abstract values that the nodes were built with. -/
  cap : Nat
  /-- The index of each node, by its key (untrusted: `find` checks the node). -/
  idx : Std.TreeMap (List Nat) Nat
  /-- The abstract configuration of each node. -/
  nodes : Array DConf
  /-- The lower bound at each node. -/
  lo : Array Nat
  /-- The upper bound at each node, empty if `hiOk` failed. -/
  hi : Array Nat

/-- The bounds `(lo, hi)` at node `a`, if the table has it. -/
def BTable.find (tb : BTable) (a : DConf) : Option (Nat × Nat) :=
  match tb.idx[a.key]? with
  | some i => if tb.nodes[i]? == some a then some (tb.lo.getD i 0, tb.hi.getD i potD) else none
  | none => none

/-- The bounds for the concrete `(pc, regs)`, if the table has its node. -/
def BTable.findC (tb : BTable) (pc : Nat) (regs : Array Nat) : Option (Nat × Nat) :=
  tb.find (DConf.ofConcrete tb.cap pc regs)

/-- The table of the graph reachable from the concrete `(pc, regs)`, empty if the graph fails
`DGraph.ok`. -/
def mkTable (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) : BTable :=
  let a0 := DConf.ofConcrete prm.cap pc regs
  let (G, idx) := bBuild P prm.cap prm.budget a0
  if G.ok P prm.cap then
    let lo := G.loIter prm.loRounds (Array.replicate G.nodes.size 0)
    let r := G.reach
    let hi0 := r.map fun b => if b then potD else 0
    let hi := G.hiIter prm.hiRounds hi0
    ⟨prm.cap, idx, G.nodes, lo, if G.hiOk hi then hi else #[]⟩
  else ⟨prm.cap, ∅, #[], #[], #[]⟩

/-- `(lo, hi)` with `lo ≤ potD · h(pc, regs) ≤ hi` (`Chaitin.U2.dataBound_sound`), and
`(0, potD)` when the graph is not usable. -/
def dataBound (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) : Nat × Nat :=
  ((mkTable P prm pc regs).findC pc regs).getD (0, potD)

end Chaitin.U2
