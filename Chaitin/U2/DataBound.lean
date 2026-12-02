module

public import Chaitin.U2.DeadFast
public import Std.Data.HashMap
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
  `lo ≤ potD · h`, since `h` satisfies the same equations; no fixed point is needed. Compiled
  code runs `loIterF`, the same sweeps without copying the array (`DGraph.loIter_eq_fast`).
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
  match G.nodes[j]? with
  | some c => c == b
  | none => true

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
    G.nodes.size.all fun i _ =>
      match G.nodes[i]?, G.kinds[i]? with
      | some a, some k => G.kindOk P T a k
      | _, _ => false

/-- The initial capacity of the index of `bBuild`, which holds most graphs. -/
def bCapacity : Nat := 32

/-- The index of `nodes`, with room for `budget` of them. -/
def bRegrow (budget : Nat) (nodes : Array DConf) : Std.HashMap DConf Nat :=
  (nodes.foldl (init := ((Std.HashMap.emptyWithCapacity budget : Std.HashMap DConf Nat), 0))
    fun (m, i) a => (m.insert a i, i + 1)).1

/-- The index of `b`, adding it if it is new and there is room for it, with one lookup. An index
that would grow past `bCapacity` is made at once with room for `budget` nodes. -/
@[inline] def bIntern (budget : Nat) (b : DConf) (nodes : Array DConf)
    (idx : Std.HashMap DConf Nat) : Nat × Array DConf × Std.HashMap DConf Nat :=
  let n := nodes.size
  if n < budget then
    match idx.getThenInsertIfNew? b n with
    | (some j, idx) => (j, nodes, idx)
    | (none, idx) =>
      let nodes := nodes.push b
      (n, nodes, if n + 1 = bCapacity * 3 / 2 then bRegrow budget nodes else idx)
  else (idx.getD b budget, nodes, idx)

/-- `bIntern` of each configuration of the list in turn, with their indices. -/
def bInternAll (budget : Nat) :
    List DConf → Array DConf → Std.HashMap DConf Nat →
      List Nat × Array DConf × Std.HashMap DConf Nat
  | [], nodes, idx => ([], nodes, idx)
  | b :: L, nodes, idx =>
    let (j, nodes, idx) := bIntern budget b nodes idx
    let (js, nodes, idx) := bInternAll budget L nodes idx
    (j :: js, nodes, idx)

/-- Breadth-first: node `kinds.size` is the next one to expand. -/
def bBuildGo (P : Program) (T budget : Nat) :
    Nat → Array DConf → Array GKind → Std.HashMap DConf Nat →
      DGraph × Std.HashMap DConf Nat
  | 0, nodes, kinds, idx => (⟨nodes, kinds⟩, idx)
  | f + 1, nodes, kinds, idx =>
    match nodes[kinds.size]? with
    | none => (⟨nodes, kinds⟩, idx)
    | some a =>
      match bstep P T a with
      | .halt => bBuildGo P T budget f nodes (kinds.push .halt) idx
      | .read a0 a1 =>
        let (i, nodes, idx) := bIntern budget a0 nodes idx
        let (j, nodes, idx) := bIntern budget a1 nodes idx
        bBuildGo P T budget f nodes (kinds.push (.read i j)) idx
      | .choice L fl =>
        let (js, nodes, idx) := bInternAll budget L nodes idx
        bBuildGo P T budget f nodes (kinds.push (.choice js fl)) idx

/-- The graph of up to `budget` nodes reachable from `a0`, and the index of each node. -/
def bBuild (P : Program) (T budget : Nat) (a0 : DConf) : DGraph × Std.HashMap DConf Nat :=
  bBuildGo P T budget (budget + 1) #[a0] #[]
    ((Std.HashMap.emptyWithCapacity bCapacity : Std.HashMap DConf Nat).insert a0 0)

/-! ## One `bstep` per node

`bBuild` runs `bstep` at every node it expands and `DGraph.ok` runs it again. Compiled code keeps
the first results (`bBuildS`) and checks the graph against them (`DGraph.okS`), which is `ok`
since they are `bstep` of the nodes (`bBuildS_spec`); `mkTable`, `dataLo` and `eqGraph` run so
(`mkTable_eq_fast`, `Chaitin.U2.dataLo_eq_fast`, `Chaitin.U2.eqGraph_eq_fast`). -/

/-- `bBuildGo`, also keeping `bstep` of each node it expands. -/
def bBuildGoS (P : Program) (T budget : Nat) :
    Nat → Array DConf → Array GKind → Array BStep → Std.HashMap DConf Nat →
      DGraph × Std.HashMap DConf Nat × Array BStep
  | 0, nodes, kinds, st, idx => (⟨nodes, kinds⟩, idx, st)
  | f + 1, nodes, kinds, st, idx =>
    match nodes[kinds.size]? with
    | none => (⟨nodes, kinds⟩, idx, st)
    | some a =>
      let b := bstep P T a
      match b with
      | .halt => bBuildGoS P T budget f nodes (kinds.push .halt) (st.push b) idx
      | .read a0 a1 =>
        let (i, nodes, idx) := bIntern budget a0 nodes idx
        let (j, nodes, idx) := bIntern budget a1 nodes idx
        bBuildGoS P T budget f nodes (kinds.push (.read i j)) (st.push b) idx
      | .choice L fl =>
        let (js, nodes, idx) := bInternAll budget L nodes idx
        bBuildGoS P T budget f nodes (kinds.push (.choice js fl)) (st.push b) idx

/-- `bBuild`, also keeping `bstep` of each node. -/
def bBuildS (P : Program) (T budget : Nat) (a0 : DConf) :
    DGraph × Std.HashMap DConf Nat × Array BStep :=
  bBuildGoS P T budget (budget + 1) #[a0] #[] #[]
    ((Std.HashMap.emptyWithCapacity bCapacity : Std.HashMap DConf Nat).insert a0 0)

/-- `edgeOk`, first comparing pointers: a new node is the very successor that `bBuildS` kept. -/
def DGraph.edgeOkP (G : DGraph) (b : DConf) (j : Nat) : Bool :=
  match G.nodes[j]? with
  | some c => withPtrEq c b (fun _ => c == b) fun h => by simp [h]
  | none => true

/-- `edgesOk` by `edgeOkP`. -/
def DGraph.edgesOkP (G : DGraph) : List DConf → List Nat → Bool
  | [], [] => true
  | b :: L, j :: js => G.edgeOkP b j && G.edgesOkP L js
  | _, _ => false

theorem DGraph.edgeOkP_eq (G : DGraph) (b : DConf) (j : Nat) : G.edgeOkP b j = G.edgeOk b j := by
  unfold edgeOkP edgeOk
  split <;> rfl

theorem DGraph.edgesOkP_eq (G : DGraph) : ∀ L js, G.edgesOkP L js = G.edgesOk L js
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | b :: L, j :: js => by rw [edgesOkP, edgesOk, edgeOkP_eq, edgesOkP_eq G L js]

/-- `kindOk` with the step `b` of the node. -/
def DGraph.kindOkB (G : DGraph) (b : BStep) (k : GKind) : Bool :=
  match b, k with
  | .halt, .halt => true
  | .read a0 a1, .read i j => G.edgeOkP a0 i && G.edgeOkP a1 j
  | .choice L f, .choice js f' => f == f' && G.edgesOkP L js
  | _, _ => false

theorem DGraph.kindOk_eq (P : Program) (T : Nat) (G : DGraph) (a : DConf) (k : GKind) :
    G.kindOk P T a k = G.kindOkB (bstep P T a) k := by
  unfold kindOk kindOkB
  split <;> simp [edgeOkP_eq, edgesOkP_eq]

/-- `ok` with the steps `st` of the nodes. -/
def DGraph.okS (G : DGraph) (st : Array BStep) : Bool :=
  G.kinds.size == G.nodes.size &&
    G.nodes.size.all fun i _ =>
      match st[i]?, G.kinds[i]? with
      | some b, some k => G.kindOkB b k
      | _, _ => false

theorem DGraph.okS_eq (P : Program) (T : Nat) (G : DGraph) (st : Array BStep)
    (hs : st.size = G.kinds.size)
    (hst : ∀ i < st.size, st[i]? = G.nodes[i]?.map (bstep P T)) :
    G.okS st = G.ok P T := by
  unfold okS ok
  by_cases hk : G.kinds.size = G.nodes.size
  · rw [hk]
    congr 2
    funext i hi
    rw [hst i (by omega), Array.getElem?_eq_getElem hi]
    cases G.kinds[i]? <;> simp [DGraph.kindOk_eq]
  · have : (G.kinds.size == G.nodes.size) = false := by simpa using hk
    simp [this]

theorem bIntern_prefix (budget : Nat) (b : DConf) (nodes : Array DConf)
    (idx : Std.HashMap DConf Nat) :
    nodes.size ≤ (bIntern budget b nodes idx).2.1.size ∧
      ∀ i < nodes.size, (bIntern budget b nodes idx).2.1[i]? = nodes[i]? := by
  simp only [bIntern]
  split
  · split
    · exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
    · exact ⟨by simp, fun i hi => by simp [Array.getElem?_push, Nat.ne_of_lt hi]⟩
  · exact ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem bInternAll_prefix (budget : Nat) :
    ∀ (L : List DConf) (nodes : Array DConf) (idx : Std.HashMap DConf Nat),
      nodes.size ≤ (bInternAll budget L nodes idx).2.1.size ∧
        ∀ i < nodes.size, (bInternAll budget L nodes idx).2.1[i]? = nodes[i]?
  | [], _, _ => ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | b :: L, nodes, idx => by
    obtain ⟨h1, h2⟩ := bIntern_prefix budget b nodes idx
    obtain ⟨h3, h4⟩ := bInternAll_prefix budget L (bIntern budget b nodes idx).2.1
      (bIntern budget b nodes idx).2.2
    exact ⟨Nat.le_trans h1 h3, fun i hi => (h4 i (by omega)).trans (h2 i hi)⟩

theorem bBuildGoS_spec (P : Program) (T budget : Nat) :
    ∀ (f : Nat) (nodes : Array DConf) (kinds : Array GKind) (st : Array BStep)
      (idx : Std.HashMap DConf Nat), st.size = kinds.size → kinds.size ≤ nodes.size →
      (∀ i < st.size, st[i]? = nodes[i]?.map (bstep P T)) →
      ((bBuildGoS P T budget f nodes kinds st idx).1,
          (bBuildGoS P T budget f nodes kinds st idx).2.1) =
        bBuildGo P T budget f nodes kinds idx ∧
      (bBuildGoS P T budget f nodes kinds st idx).2.2.size =
        (bBuildGoS P T budget f nodes kinds st idx).1.kinds.size ∧
      ∀ i < (bBuildGoS P T budget f nodes kinds st idx).2.2.size,
        (bBuildGoS P T budget f nodes kinds st idx).2.2[i]? =
          (bBuildGoS P T budget f nodes kinds st idx).1.nodes[i]?.map (bstep P T)
  | 0, _, _, _, _, hs, _, hst => ⟨rfl, hs, hst⟩
  | f + 1, nodes, kinds, st, idx, hs, hk, hst => by
    have push : ∀ (a : DConf) (nodes' : Array DConf) (k : GKind),
        nodes[kinds.size]? = some a → nodes.size ≤ nodes'.size →
        (∀ i < nodes.size, nodes'[i]? = nodes[i]?) →
        (st.push (bstep P T a)).size = (kinds.push k).size ∧
          (kinds.push k).size ≤ nodes'.size ∧
          ∀ i < (st.push (bstep P T a)).size,
            (st.push (bstep P T a))[i]? = nodes'[i]?.map (bstep P T) := by
      intro a nodes' k ha h1 h2
      have hlt : kinds.size < nodes.size := by
        rcases Nat.lt_or_ge kinds.size nodes.size with h | h
        · exact h
        · simp [Array.getElem?_eq_none h] at ha
      refine ⟨by simp [hs], by simp; omega, fun i hi => ?_⟩
      rw [Array.getElem?_push]
      split
      · next he => subst he; rw [hs, h2 _ hlt, ha]; rfl
      · have : i < st.size := by simp at hi; omega
        rw [hst i this, h2 i (by omega)]
    simp only [bBuildGoS, bBuildGo]
    split
    · exact ⟨rfl, hs, hst⟩
    · next a ha =>
      split
      · next hb =>
        obtain ⟨p1, p2, p3⟩ := push a nodes .halt ha (Nat.le_refl _) (fun _ _ => rfl)
        exact bBuildGoS_spec P T budget f nodes _ _ idx p1 p2 p3
      · next a0 a1 hb =>
        obtain ⟨q1, q2⟩ := bIntern_prefix budget a0 nodes idx
        obtain ⟨q3, q4⟩ := bIntern_prefix budget a1 (bIntern budget a0 nodes idx).2.1
          (bIntern budget a0 nodes idx).2.2
        obtain ⟨p1, p2, p3⟩ := push a _ (.read (bIntern budget a0 nodes idx).1
          (bIntern budget a1 (bIntern budget a0 nodes idx).2.1 (bIntern budget a0 nodes idx).2.2).1)
          ha (Nat.le_trans q1 q3) (fun i hi => (q4 i (by omega)).trans (q2 i hi))
        exact bBuildGoS_spec P T budget f _ _ _ _ p1 p2 p3
      · next L fl hb =>
        obtain ⟨q1, q2⟩ := bInternAll_prefix budget L nodes idx
        obtain ⟨p1, p2, p3⟩ := push a _ (.choice (bInternAll budget L nodes idx).1 fl) ha q1 q2
        exact bBuildGoS_spec P T budget f _ _ _ _ p1 p2 p3

/-- `bBuildS` is `bBuild` and its steps check as `ok` does. -/
theorem bBuildS_spec (P : Program) (T budget : Nat) (a0 : DConf) :
    ((bBuildS P T budget a0).1, (bBuildS P T budget a0).2.1) = bBuild P T budget a0 ∧
      (bBuildS P T budget a0).1.okS (bBuildS P T budget a0).2.2 =
        (bBuildS P T budget a0).1.ok P T := by
  obtain ⟨h1, h2, h3⟩ := bBuildGoS_spec P T budget (budget + 1) #[a0] #[] #[]
    ((Std.HashMap.emptyWithCapacity bCapacity : Std.HashMap DConf Nat).insert a0 0) rfl
    (by simp) (fun i h => by simp at h)
  exact ⟨h1, DGraph.okS_eq P T _ _ h2 h3⟩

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

/-- `minL` of the values `v.getD j 0` at the indices `js`, without building their list. -/
def DGraph.minAt (v : Array Nat) : List Nat → Nat
  | [] => 0
  | [j] => v.getD j 0
  | j :: k :: js => min (v.getD j 0) (minAt v (k :: js))

/-- `loAt` with `minAt`. -/
def DGraph.loAtF (G : DGraph) (v : Array Nat) (i : Nat) : Nat :=
  match G.kinds[i]? with
  | some .halt => potD
  | some (.read j0 j1) => (v.getD j0 0 + v.getD j1 0) / 2
  | some (.choice js f) => if f then 0 else minAt v js
  | none => 0

/-- `loSweep` by `loAtF`, also telling whether it changed an entry (or `ch` held). -/
def DGraph.loSweepF (G : DGraph) : Nat → Array Nat → Bool → Array Nat × Bool
  | 0, v, ch => (v, ch)
  | i + 1, v, ch =>
    let x := G.loAtF v i
    let ch := ch || match v[i]? with
      | some y => y != x
      | none => false
    G.loSweepF i (v.setIfInBounds i x) ch

/-- `loIter` by `loSweepF`, which updates the array in place (`DGraph.loIter_eq_fast`): after a
sweep that changes nothing it returns the swept array, equal to the old one, so that the old one
is not kept alive and copied. -/
def DGraph.loIterF (G : DGraph) : Nat → Array Nat → Array Nat
  | 0, v => v
  | n + 1, v =>
    match G.loSweepF G.nodes.size v false with
    | (v', true) => G.loIterF n v'
    | (v', false) => v'

theorem DGraph.minAt_eq (v : Array Nat) : ∀ js, minAt v js = minL (js.map (v.getD · 0))
  | [] => rfl
  | [_] => rfl
  | j :: k :: js => by
    rw [minAt, minAt_eq v (k :: js)]
    rfl

theorem DGraph.loAtF_eq (G : DGraph) (v : Array Nat) (i : Nat) : G.loAtF v i = G.loAt v i := by
  unfold loAtF loAt
  split <;> simp only [minAt_eq]

theorem DGraph.loSweep_getElem?_of_le (G : DGraph) :
    ∀ (i : Nat) (w : Array Nat) (j : Nat), i ≤ j → (G.loSweep i w)[j]? = w[j]?
  | 0, _, _, _ => rfl
  | i + 1, w, j, h => by
    rw [loSweep, loSweep_getElem?_of_le G i _ j (by omega),
      Array.getElem?_setIfInBounds_ne (by omega)]

theorem DGraph.loSweepF_eq (G : DGraph) :
    ∀ (i : Nat) (v : Array Nat) (ch : Bool),
      G.loSweepF i v ch = (G.loSweep i v, ch || !(G.loSweep i v == v))
  | 0, v, ch => by simp [loSweepF, loSweep]
  | i + 1, v, ch => by
    rw [loSweepF, loSweepF_eq G i, loSweep, loAtF_eq]
    simp only [Prod.mk.injEq, true_and]
    cases hv : v[i]? with
    | none =>
      have hs : v.size ≤ i := by simpa using hv
      rw [Array.setIfInBounds_eq_of_size_le hs]
      simp
    | some y =>
      obtain ⟨hi, hy⟩ := Array.getElem?_eq_some_iff.mp hv
      by_cases hx : y = G.loAt v i
      · have hw : v.setIfInBounds i (G.loAt v i) = v := by
          rw [← hx, ← hy, Array.setIfInBounds_def, dite_eq_left hi, Array.set_getElem_self]
        rw [hw, hx]
        simp only [bne_self_eq_false, Bool.or_false]
      · have hne : G.loSweep i (v.setIfInBounds i (G.loAt v i)) ≠ v := by
          intro h
          have := congrArg (·[i]?) h
          rw [loSweep_getElem?_of_le G i _ i (Nat.le_refl i),
            Array.getElem?_setIfInBounds_self_of_lt hi, hv] at this
          exact hx (Option.some.inj this).symm
        have hb : (y != G.loAt v i) = true := bne_iff_ne.mpr hx
        simp only [hb, beq_eq_false_iff_ne.mpr hne, Bool.or_true, Bool.true_or, Bool.not_false]

theorem DGraph.loIter_eq_loIterF (G : DGraph) : ∀ n v, G.loIter n v = G.loIterF n v
  | 0, _ => rfl
  | n + 1, v => by
    rw [loIter, loIterF, loSweepF_eq]
    by_cases h : G.loSweep G.nodes.size v == v
    · simp [eq_of_beq h]
    · simp [h, loIter_eq_loIterF G n]

@[csimp] theorem DGraph.loIter_eq_fast : @DGraph.loIter = @DGraph.loIterF := by
  funext G n v
  exact G.loIter_eq_loIterF n v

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

/-- The maximum of the values `v.getD j potD` at the indices `js`, `0` for none. -/
def DGraph.maxAt (v : Array Nat) : List Nat → Nat
  | [] => 0
  | j :: js => max (v.getD j potD) (maxAt v js)

/-- `hiSweep` without lists, also telling whether it changed an entry (or `ch` held). -/
def DGraph.hiSweepF (G : DGraph) : Nat → Array Nat → Bool → Array Nat × Bool
  | 0, v, ch => (v, ch)
  | i + 1, v, ch =>
    let x := match G.kinds[i]? with
      | some .halt => potD
      | some (.read j0 j1) => (v.getD j0 potD + v.getD j1 potD + 1) / 2
      | some (.choice js _) => maxAt v js
      | none => potD
    let ch := ch || match v[i]? with
      | some y => y != x
      | none => false
    G.hiSweepF i (v.setIfInBounds i x) ch

/-- At most `n` sweeps of `hiSweep`, stopping when one changes nothing (untrusted: `hiOk` checks
the result). -/
def DGraph.hiIter (G : DGraph) : Nat → Array Nat → Array Nat
  | 0, v => v
  | n + 1, v =>
    match G.hiSweepF G.nodes.size v false with
    | (v', true) => G.hiIter n v'
    | (v', false) => v'

/-- Count each index below `N` among the successors of a node in `c`. -/
@[inline] def GKind.countIn (N : Nat) (c : Array Nat) : GKind → Array Nat
  | .halt => c
  | .read i j =>
    let c := if i < N then c.modify i (· + 1) else c
    if j < N then c.modify j (· + 1) else c
  | .choice js _ => js.foldl (init := c) fun c j => if j < N then c.modify j (· + 1) else c

/-- Count in `e` the edges into each node below `N` from the nodes `i, …, i + n - 1`. -/
def DGraph.countGo (G : DGraph) (N : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, e => e
  | n + 1, i, e => G.countGo N n (i + 1) ((G.kinds.getD i .halt).countIn N e)

/-- Running sums: add `e[j - 1]` to `e[j]` for `j = i, …, i + n - 1`. -/
def sumsGo : Nat → Nat → Array Nat → Array Nat
  | 0, _, e => e
  | n + 1, j, e => sumsGo n (j + 1) (e.set! j (e.getD (j - 1) 0 + e.getD j 0))

/-- Place `i` among the predecessors `p` of `j` (if `j < N`), just below `e[j]`, which moves
down. -/
@[inline] def placeOne (N i j : Nat) (e p : Array Nat) : Array Nat × Array Nat :=
  if j < N then
    let q := e.getD j 0 - 1
    (e.set! j q, p.set! q i)
  else (e, p)

/-- `placeOne` at each node of a list. -/
def placeList (N i : Nat) : List Nat → Array Nat → Array Nat → Array Nat × Array Nat
  | [], e, p => (e, p)
  | j :: js, e, p =>
    let (e, p) := placeOne N i j e p
    placeList N i js e p

/-- `placeOne` at each successor of the nodes `i, …, i + n - 1`. -/
def DGraph.placeGo (G : DGraph) (N : Nat) : Nat → Nat → Array Nat → Array Nat →
    Array Nat × Array Nat
  | 0, _, e, p => (e, p)
  | n + 1, i, e, p =>
    match G.kinds[i]? with
    | some (.read j0 j1) =>
      let (e, p) := placeOne N i j0 e p
      let (e, p) := placeOne N i j1 e p
      G.placeGo N n (i + 1) e p
    | some (.choice js _) =>
      let (e, p) := placeList N i js e p
      G.placeGo N n (i + 1) e p
    | _ => G.placeGo N n (i + 1) e p

/-- Whether a node is `%` or has a successor past the end. -/
def GKind.seed (N : Nat) : GKind → Bool
  | .halt => true
  | .read i j => N ≤ i || N ≤ j
  | .choice js _ => js.any (N ≤ ·)

/-- Mark and push the nodes `i, …, i + n - 1` that are `GKind.seed`. -/
def DGraph.seedGo (G : DGraph) (N : Nat) : Nat → Nat → Array Bool → Array Nat →
    Array Bool × Array Nat
  | 0, _, mark, stack => (mark, stack)
  | n + 1, i, mark, stack =>
    if (G.kinds.getD i .halt).seed N then G.seedGo N n (i + 1) (mark.set! i true) (stack.push i)
    else G.seedGo N n (i + 1) mark stack

/-- Depth first: mark and push the unmarked `preds[k]` for `k < hi`, then pop the next node `j`
and go on with its predecessors, `preds[e[j]], …, preds[e[j + 1] - 1]` (up to `E` for the last
node). -/
def DGraph.reachGo (e preds : Array Nat) (E : Nat) :
    Nat → Nat → Nat → Array Bool → Array Nat → Array Bool
  | 0, _, _, mark, _ => mark
  | f + 1, k, hi, mark, stack =>
    if k < hi then
      let i := preds.getD k 0
      if mark.getD i true then reachGo e preds E f (k + 1) hi mark stack
      else reachGo e preds E f (k + 1) hi (mark.set! i true) (stack.push i)
    else if stack.size = 0 then mark
    else
      let j := stack.getD (stack.size - 1) 0
      reachGo e preds E f (e.getD j 0) (e.getD (j + 1) E) mark stack.pop

/-- The nodes that can reach `%` or an unknown node (untrusted: `hiOk` checks the result). The
predecessors of all nodes are in one array, those of `j` from `e[j]` on. -/
def DGraph.reach (G : DGraph) : Array Bool :=
  let N := G.nodes.size
  let e := sumsGo (N - 1) 1 (G.countGo N N 0 (Array.replicate N 0))
  let E := e.getD (N - 1) 0
  let (e, preds) := G.placeGo N N 0 e (Array.replicate E 0)
  let (mark, stack) := G.seedGo N N 0 (Array.replicate N false) (Array.emptyWithCapacity N)
  reachGo e preds E (N + E + 2) 0 0 mark stack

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
  /-- The index of each node (untrusted: `find` checks the node). -/
  idx : Std.HashMap DConf Nat
  /-- The abstract configuration of each node. -/
  nodes : Array DConf
  /-- The lower bound at each node. -/
  lo : Array Nat
  /-- The upper bound at each node, empty if `hiOk` failed. -/
  hi : Array Nat

/-- The bounds `(lo, hi)` at node `a`, if the table has it. -/
def BTable.find (tb : BTable) (a : DConf) : Option (Nat × Nat) :=
  match tb.idx[a]? with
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

/-- `mkTable` with one `bstep` per node (`mkTable_eq_fast`). -/
def mkTableF (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) : BTable :=
  let a0 := DConf.ofConcrete prm.cap pc regs
  let (G, idx, st) := bBuildS P prm.cap prm.budget a0
  if G.okS st then
    let lo := G.loIter prm.loRounds (Array.replicate G.nodes.size 0)
    let r := G.reach
    let hi0 := r.map fun b => if b then potD else 0
    let hi := G.hiIter prm.hiRounds hi0
    ⟨prm.cap, idx, G.nodes, lo, if G.hiOk hi then hi else #[]⟩
  else ⟨prm.cap, ∅, #[], #[], #[]⟩

@[csimp] theorem mkTable_eq_fast : @mkTable = @mkTableF := by
  funext P prm pc regs
  obtain ⟨h1, h2⟩ := bBuildS_spec P prm.cap prm.budget (DConf.ofConcrete prm.cap pc regs)
  unfold mkTable mkTableF
  simp only []
  rw [← h1]
  generalize bBuildS P prm.cap prm.budget (DConf.ofConcrete prm.cap pc regs) = r at h2
  obtain ⟨G, idx, st⟩ := r
  simp only at h2 ⊢
  rw [h2]

/-- `(lo, hi)` with `lo ≤ potD · h(pc, regs) ≤ hi` (`Chaitin.U2.dataBound_sound`), and
`(0, potD)` when the graph is not usable. -/
def dataBound (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) : Nat × Nat :=
  ((mkTable P prm pc regs).findC pc regs).getD (0, potD)

end Chaitin.U2
