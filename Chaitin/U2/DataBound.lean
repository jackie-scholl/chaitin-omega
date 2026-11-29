import Chaitin.U2.Potential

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

`exploreDB` is `exploreDR` with these bounds at the runs still reading at the data cutoff (and at
runs still going after `fuel` steps with all data read): `lo` goes to the lower bound and `hi`
to the upper one. It builds one `BTable` per program when `lazy` or fewer data bits are left
and looks up later configurations in it; a node whose interval is exact up to rounding
(`hi ≤ lo + 1`; rounding down in a loop leaves `lo` one below `hi`) ends the walk below it. `exploreTPB` and `u2TallyPotB` are `exploreTP` and `u2TallyPotWith` with it.
Soundness: `Chaitin.U2.omega2_bounds_potB`.
-/

namespace Chaitin.U2

/-! ## The graph -/

/-- A node of the data-mode graph, with its successors. -/
inductive BStep where
  | halt
  | read (a0 a1 : DConf)
  /-- One of `L` is the concrete successor, unless `fail` and the step is an illegal branch. -/
  | choice (L : List DConf) (fail : Bool)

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

structure DGraph where
  nodes : Array DConf
  kinds : Array GKind

/-- Index `j` stands for `b`, or for an unknown node (past the end). -/
def DGraph.edgeOk (G : DGraph) (b : DConf) (j : Nat) : Bool :=
  decide (G.nodes.size ≤ j) || G.nodes[j]? == some b

def DGraph.edgesOk (G : DGraph) : List DConf → List Nat → Bool
  | [], [] => true
  | b :: L, j :: js => G.edgeOk b j && G.edgesOk L js
  | _, _ => false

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

def minL : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: l => min x (minL (y :: l))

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

def DGraph.hiSweep (G : DGraph) : Nat → Array Nat → Array Nat
  | 0, v => v
  | i + 1, v => G.hiSweep i (v.setIfInBounds i (G.hiAt v i))

def DGraph.hiIter (G : DGraph) : Nat → Array Nat → Array Nat
  | 0, v => v
  | n + 1, v =>
    let v' := G.hiSweep G.nodes.size v
    if v' == v then v else G.hiIter n v'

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
  cap : Nat
  budget : Nat
  loRounds : Nat
  hiRounds : Nat
  deriving Repr

def dbDefault : DBParams := ⟨64, 2000, 200, 200⟩

/-- Bounds at every node of a graph: `lo[i] ≤ potD · h ≤ hi[i]` for every configuration that
`nodes[i]` describes, with `0` and `potD` past the ends of the arrays. -/
structure BTable where
  cap : Nat
  idx : Std.TreeMap (List Nat) Nat
  nodes : Array DConf
  lo : Array Nat
  hi : Array Nat

def BTable.find (tb : BTable) (a : DConf) : Option (Nat × Nat) :=
  match tb.idx[a.key]? with
  | some i => if tb.nodes[i]? == some a then some (tb.lo.getD i 0, tb.hi.getD i potD) else none
  | none => none

/-- The bounds for the concrete `(pc, regs)`, if the table has its node. -/
def BTable.findC (tb : BTable) (pc : Nat) (regs : Array Nat) : Option (Nat × Nat) :=
  tb.find (DConf.ofConcrete tb.cap pc regs)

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

/-! ## The explorer -/

/-- Weights in units of `2^{-R}` (`halt`, `data`, `undec`) and of `2^{-R} / potD` (`text`, and
the bounds `blo`, `bhi` on the runs that `dataBound` bounds). -/
structure TallyB where
  halt : Nat
  text : Nat
  data : Nat
  undec : Nat
  blo : Nat
  bhi : Nat
  deriving DecidableEq, Repr

instance : Add TallyB := ⟨fun a b => ⟨a.halt + b.halt, a.text + b.text, a.data + b.data,
  a.undec + b.undec, a.blo + b.blo, a.bhi + b.bhi⟩⟩

instance : Zero TallyB := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

/-- The lower bound, in units of `2^{-R}`, rounded down. -/
def TallyB.lo (t : TallyB) : Nat := t.halt + t.blo / potD

/-- The upper bound, in units of `2^{-R}`, rounded up. -/
def TallyB.hi (t : TallyB) : Nat := t.halt + t.data + t.undec + (t.text + t.bhi + potD - 1) / potD

/-- A table for the program `P`, built at `(pc, regs)`. -/
abbrev TableMaker := Program → Nat → Array Nat → BTable

/-- The bounds for `(pc, regs)`: from the table `tb` if it has them, else from a new table. -/
def boundOf (mk : TableMaker) (P : Program) (tb : Option BTable) (pc : Nat) (regs : Array Nat) :
    Option (Nat × Nat) :=
  match tb.bind (·.findC pc regs) with
  | some lh => some lh
  | none => (mk P pc regs).findC pc regs

/-- `exploreDR` with `dataBound` at the runs still reading at the cutoff, at runs still going
with all data read, and at reads past the data whose interval is exact up to rounding. `tb` is the table built
for this program so far; one is built at the first read past the data with at most `lazy` bits
left. -/
def exploreDB (dead : DeadCheck) (mk : TableMaker) (lazy : Nat) (P : Program) :
    Option BTable → Nat → Nat → Config → Config → Nat → Nat → TallyB
  | tb, b, n, sp, c, pow, lam =>
    match brentS P n sp c pow lam with
    | .halt => ⟨2 ^ b, 0, 0, 0, 0, 0⟩
    | .fatal | .loops => 0
    | .undecided c =>
      if dead P c.pc c.regs then 0
      else if c.input = [] then
        match boundOf mk P tb c.pc c.regs with
        | some (lo, hi) => ⟨0, 0, 0, 0, 2 ^ b * lo, 2 ^ b * hi⟩
        | none => ⟨0, 0, 0, 2 ^ b, 0, 0⟩
      else ⟨0, 0, 0, 2 ^ b, 0, 0⟩
    | .eof m sp c pow lam =>
      if dead P c.pc c.regs then 0
      else
        let tb := if tb.isNone && b ≤ lazy then some (mk P c.pc c.regs) else tb
        match b with
        | 0 =>
          match boundOf mk P tb c.pc c.regs with
          | some (lo, hi) => ⟨0, 0, 0, 0, lo, hi⟩
          | none => ⟨0, 0, 1, 0, 0, 0⟩
        | b + 1 =>
          match tb.bind (·.findC c.pc c.regs) with
          | some (lo, hi) =>
            if hi ≤ lo + 1 then ⟨0, 0, 0, 0, 2 ^ (b + 1) * lo, 2 ^ (b + 1) * hi⟩
            else exploreDB dead mk lazy P tb b m (sp.push false) (c.push false) pow lam +
              exploreDB dead mk lazy P tb b m (sp.push true) (c.push true) pow lam
          | none =>
            exploreDB dead mk lazy P tb b m (sp.push false) (c.push false) pow lam +
              exploreDB dead mk lazy P tb b m (sp.push true) (c.push true) pow lam

/-- `exploreDB` from the start of the run on `d`, with `b` more bits allowed. -/
def exploreDBS (dead : DeadCheck) (mk : TableMaker) (lazy : Nat) (P : Program) (fuel b : Nat)
    (d : List Bool) : TallyB :=
  exploreDB dead mk lazy P none b fuel (P.start d) (P.start d) 1 0

/-- `exploreTP` with `exploreDB` below each complete program. -/
def exploreTPB (dead : DeadCheck) (mk : TableMaker) (lazy fuel : Nat) (pot : PState → Nat)
    (k : Nat) : Nat → PState → TallyB
  | b + 4, s => (List.finRange 16).foldr (init := 0) fun c acc =>
      (match feed s c with
        | none => 0
        | some s' =>
          match s'.finish with
          | some (P, d) => exploreDBS dead mk lazy P fuel (b + k) d
          | none => exploreTPB dead mk lazy fuel pot k b s') + acc
  | b, s => ⟨0, 2 ^ (b + k) * pot s, 0, 0, 0, 0⟩

/-- The tally of every word with at most `r` bits of text and `r + k` bits in all, with
`deadFrom`, the potential and `dataBound`, in units of `2^{-(r+k)}` (and `/ potD`). -/
def u2TallyPotB (T budget : Nat) (prm : DBParams) (lazy fuel r k : Nat) : TallyB :=
  let tb := mkPotTable potRounds
  let ok := tb.ok
  exploreTPB (fun P pc regs => deadFrom P T budget pc regs) (fun P pc regs => mkTable P prm pc regs)
    lazy fuel (tb.potIf ok) k r PState.init

/-- `(lo, hi)`: `lo / 2^(r+k) ≤ Ω_U2 ≤ hi / 2^(r+k)` (`Chaitin.U2.omega2_bounds_potB_with`). -/
def u2BoundsPotBWith (T budget : Nat) (prm : DBParams) (lazy fuel r k : Nat) : Nat × Nat :=
  let t := u2TallyPotB T budget prm lazy fuel r k
  (t.lo, t.hi)

/-- The table is built at the first read past the data with at most this many bits left. -/
def dbLazy : Nat := 4

/-- `(lo, hi)`: `lo / 2^(r+k) ≤ Ω_U2 ≤ hi / 2^(r+k)` (`Chaitin.U2.omega2_bounds_potB`). -/
def u2BoundsPotB (fuel r k : Nat) : Nat × Nat :=
  u2BoundsPotBWith deadCap deadBudget dbDefault dbLazy fuel r k

end Chaitin.U2
