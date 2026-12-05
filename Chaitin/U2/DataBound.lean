module

public import Chaitin.U2.DeadFast
public import Chaitin.U2.RelDead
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
so the soundness proof does not rely on the search; compiled code skips the check, which the
search passes whenever `0 < budget` (`bBuild_ok`).

* **lo** (`loIter`): starting from `0`, update nodes in place by the Bellman operator rounding
  down, taking the minimum at a choice (`0` if it may fail). Every update keeps
  `lo ≤ potD · h`, since `h` satisfies the same equations; no fixed point is needed.
* **hi** (`hiIter`): `0` at the nodes that cannot reach `%` or an unknown node, `potD`
  elsewhere, then updates rounding up, taking the maximum at a choice. `hiOk` checks that the
  result is a *super-solution*; then `hi ≥ potD · h`, by induction on the number of steps.
* **dead nodes** (`DGraph.relHi`, off in `dbDefault`, on in `dbAt R`): where the relational dead check `aDeadD`
  proves a node dead, the node loses its successors (`DGraph.kill`) and `hi` is computed again.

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

/-! The index of the nodes is a table of slots, open addressed: a power of two of them, at most
half full, slot `s` holding `(i + 1) · 2^31 + h` for node `i` with the low 31 bits `h` of its hash
(`bHash`), and `0` when empty; a node goes in the first empty slot from slot `h` (modulo the number of
slots) on. The slots grow
from the hashes they keep, without the nodes. The index is untrusted: whoever uses an index it
gives checks the node. -/

/-- The initial number of slots of `bBuild`'s index. -/
def bSlots : Nat := 64

/-- The low 31 bits of the hash of `a`. -/
@[inline] def bHash (a : DConf) : Nat :=
  let h := hash a
  let h := h ^^^ (h >>> 32)
  ((h ^^^ (h >>> 16)) &&& 0x7FFFFFFF).toNat

/-- Look for `a`, of `bHash` `h`, from slot `s` on, for at most `f` slots: `2 j + 1` if node `j`
is `a`, else `2 s` for the empty slot `s` where it would go (or `2 sl.size` if there is none). -/
def bProbe (nodes : Array DConf) (sl : Array Nat) (a : DConf) (h : Nat) : Nat → Nat → Nat
  | 0, _ => 2 * sl.size
  | f + 1, s =>
    let v := sl.getD s 0
    if v == 0 then 2 * s
    else
      let s' := (s + 1) &&& (sl.size - 1)
      if v % 2147483648 == h then
        let k := v / 2147483648 - 1
        match nodes[k]? with
        | some c => if c == a then 2 * k + 1 else bProbe nodes sl a h f s'
        | none => bProbe nodes sl a h f s'
      else bProbe nodes sl a h f s'

/-- `bProbe` from the slot of `a`, over all the slots. -/
@[inline] def bFind (nodes : Array DConf) (sl : Array Nat) (a : DConf) (h : Nat) : Nat :=
  bProbe nodes sl a h sl.size (h &&& (sl.size - 1))

/-- The first empty slot from `s` on, looking at most at `f` slots (`sl.size` if none). -/
def bEmpty (sl : Array Nat) : Nat → Nat → Nat
  | 0, _ => sl.size
  | f + 1, s => if sl.getD s 0 == 0 then s else bEmpty sl f ((s + 1) &&& (sl.size - 1))

/-- The entries of the slots `old` in `m` slots. -/
def bRegrow (m : Nat) (old : Array Nat) : Array Nat :=
  old.foldl (init := Array.replicate m 0) fun sl v =>
    if v == 0 then sl else sl.set! (bEmpty sl m (v &&& (m - 1))) v

/-- The index of `b`, adding it if it is new and there is room for it, with one lookup. An index
that would be more than half full is made again with eight times the slots. -/
@[inline] def bIntern (budget : Nat) (b : DConf) (nodes : Array DConf)
    (idx : Array Nat) : Nat × Array DConf × Array Nat :=
  let n := nodes.size
  let h := bHash b
  let r := bFind nodes idx b h
  if r % 2 = 1 then (r / 2, nodes, idx)
  else if n < budget then
    let nodes := nodes.push b
    let idx := idx.set! (r / 2) ((n + 1) * 2147483648 + h)
    (n, nodes, if idx.size < 2 * (n + 1) then bRegrow (8 * idx.size) idx else idx)
  else (budget, nodes, idx)

/-- The index of the start `a0` alone. -/
def bIdx0 (a0 : DConf) : Array Nat := bRegrow bSlots #[2147483648 + bHash a0]

/-- `bIntern` of each configuration of the list in turn, with their indices. -/
def bInternAll (budget : Nat) :
    List DConf → Array DConf → Array Nat →
      List Nat × Array DConf × Array Nat
  | [], nodes, idx => ([], nodes, idx)
  | b :: L, nodes, idx =>
    let (j, nodes, idx) := bIntern budget b nodes idx
    let (js, nodes, idx) := bInternAll budget L nodes idx
    (j :: js, nodes, idx)

/-- Breadth-first: node `kinds.size` is the next one to expand. -/
def bBuildGo (P : Program) (T budget : Nat) :
    Nat → Array DConf → Array GKind → Array Nat →
      DGraph × Array Nat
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
def bBuild (P : Program) (T budget : Nat) (a0 : DConf) : DGraph × Array Nat :=
  bBuildGo P T budget (budget + 1) #[a0] #[]
    (bIdx0 a0)

theorem bIntern_prefix (budget : Nat) (b : DConf) (nodes : Array DConf)
    (idx : Array Nat) :
    nodes.size ≤ (bIntern budget b nodes idx).2.1.size ∧
      ∀ i < nodes.size, (bIntern budget b nodes idx).2.1[i]? = nodes[i]? := by
  simp only [bIntern]
  split
  · exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  · split
    · exact ⟨by simp, fun i hi => by simp [Array.getElem?_push, Nat.ne_of_lt hi]⟩
    · exact ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem bInternAll_prefix (budget : Nat) :
    ∀ (L : List DConf) (nodes : Array DConf) (idx : Array Nat),
      nodes.size ≤ (bInternAll budget L nodes idx).2.1.size ∧
        ∀ i < nodes.size, (bInternAll budget L nodes idx).2.1[i]? = nodes[i]?
  | [], _, _ => ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | b :: L, nodes, idx => by
    obtain ⟨h1, h2⟩ := bIntern_prefix budget b nodes idx
    obtain ⟨h3, h4⟩ := bInternAll_prefix budget L (bIntern budget b nodes idx).2.1
      (bIntern budget b nodes idx).2.2
    exact ⟨Nat.le_trans h1 h3, fun i hi => (h4 i (by omega)).trans (h2 i hi)⟩

/-! ## The graph passes `DGraph.ok` by construction

`bBuild` gives each successor the index of a node that equals it (the index checks the node it
finds) or the index `budget`, past the end of a graph of at most `budget` nodes. So its graph
passes `DGraph.ok` whenever `0 < budget` (`bBuild_ok`), and compiled code skips the check
(`mkTable_eq_fast`, `Chaitin.U2.dataLo_eq_fast`, `Chaitin.U2.eqGraph_eq_fast`). -/

/-- Index `j` stands for `b` in every extension of `nodes` with at most `budget` nodes. -/
def EdgeS (budget : Nat) (nodes : Array DConf) (b : DConf) (j : Nat) : Prop :=
  nodes[j]? = some b ∨ budget ≤ j

/-- `EdgeS` for each successor and its index. -/
def EdgesS (budget : Nat) (nodes : Array DConf) : List DConf → List Nat → Prop
  | [], [] => True
  | b :: L, j :: js => EdgeS budget nodes b j ∧ EdgesS budget nodes L js
  | _, _ => False

/-- `k` is `bstep` of `a`, with indices that stand for its successors in every extension of
`nodes`. -/
def KindS (P : Program) (T budget : Nat) (nodes : Array DConf) (a : DConf) (k : GKind) : Prop :=
  match bstep P T a, k with
  | .halt, .halt => True
  | .read a0 a1, .read i j => EdgeS budget nodes a0 i ∧ EdgeS budget nodes a1 j
  | .choice L f, .choice js f' => f = f' ∧ EdgesS budget nodes L js
  | _, _ => False

/-- `nodes'` extends `nodes`. -/
def BExt (nodes nodes' : Array DConf) : Prop :=
  nodes.size ≤ nodes'.size ∧ ∀ i < nodes.size, nodes'[i]? = nodes[i]?

theorem BExt.refl (nodes : Array DConf) : BExt nodes nodes := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem BExt.trans {n1 n2 n3 : Array DConf} (h1 : BExt n1 n2) (h2 : BExt n2 n3) : BExt n1 n3 :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi => (h2.2 i (by have := h1.1; omega)).trans (h1.2 i hi)⟩

theorem lt_of_getElem?_some {nodes : Array DConf} {j : Nat} {b : DConf}
    (h : nodes[j]? = some b) : j < nodes.size := by
  rcases Nat.lt_or_ge j nodes.size with hj | hj
  · exact hj
  · simp [Array.getElem?_eq_none hj] at h

theorem EdgeS.mono {budget : Nat} {nodes nodes' : Array DConf} (he : BExt nodes nodes')
    {b : DConf} {j : Nat} : EdgeS budget nodes b j → EdgeS budget nodes' b j
  | .inl h => .inl ((he.2 j (lt_of_getElem?_some h)).trans h)
  | .inr h => .inr h

theorem EdgesS.mono {budget : Nat} {nodes nodes' : Array DConf} (he : BExt nodes nodes') :
    ∀ {L : List DConf} {js : List Nat}, EdgesS budget nodes L js → EdgesS budget nodes' L js
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1.mono he, EdgesS.mono he h2⟩

theorem KindS.mono {P : Program} {T budget : Nat} {nodes nodes' : Array DConf}
    (he : BExt nodes nodes') {a : DConf} {k : GKind} (h : KindS P T budget nodes a k) :
    KindS P T budget nodes' a k := by
  unfold KindS at h ⊢
  split at h
  · trivial
  · exact ⟨h.1.mono he, h.2.mono he⟩
  · exact ⟨h.1, h.2.mono he⟩
  · exact h.elim

theorem EdgeS.ok {budget : Nat} {G : DGraph} (hs : G.nodes.size ≤ budget) {b : DConf} {j : Nat}
    (h : EdgeS budget G.nodes b j) : G.edgeOk b j = true := by
  unfold DGraph.edgeOk
  rcases h with h | h
  · simp [h]
  · simp [Array.getElem?_eq_none (Nat.le_trans hs h)]

theorem EdgesS.ok {budget : Nat} {G : DGraph} (hs : G.nodes.size ≤ budget) :
    ∀ {L : List DConf} {js : List Nat}, EdgesS budget G.nodes L js → G.edgesOk L js = true
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h1, h2⟩ => by
    rw [DGraph.edgesOk, h1.ok hs, EdgesS.ok hs h2]; rfl

theorem KindS.ok {P : Program} {T budget : Nat} {G : DGraph} (hs : G.nodes.size ≤ budget)
    {a : DConf} {k : GKind} (h : KindS P T budget G.nodes a k) : G.kindOk P T a k = true := by
  unfold KindS at h
  unfold DGraph.kindOk
  split at h
  · rfl
  · rw [h.1.ok hs, h.2.ok hs]; rfl
  · rw [h.1, h.2.ok hs]; simp
  · exact h.elim

theorem bProbe_found (nodes : Array DConf) (sl : Array Nat) (a : DConf) (h : Nat) :
    ∀ f s, bProbe nodes sl a h f s % 2 = 1 →
      ∃ k, bProbe nodes sl a h f s = 2 * k + 1 ∧ nodes[k]? = some a
  | 0, s, hr => by simp only [bProbe] at hr; omega
  | f + 1, s, hr => by
    revert hr
    rw [bProbe]
    dsimp only
    split
    · intro hr; omega
    · split
      · split
        · next c hc =>
          split
          · next he => intro _; exact ⟨_, rfl, by rw [hc, beq_iff_eq.mp he]⟩
          · exact bProbe_found nodes sl a h f _
        · exact bProbe_found nodes sl a h f _
      · exact bProbe_found nodes sl a h f _

theorem bIntern_spec (budget : Nat) (b : DConf) (nodes : Array DConf) (idx : Array Nat)
    (hs : nodes.size ≤ budget) :
    BExt nodes (bIntern budget b nodes idx).2.1 ∧ (bIntern budget b nodes idx).2.1.size ≤ budget ∧
      EdgeS budget (bIntern budget b nodes idx).2.1 b (bIntern budget b nodes idx).1 := by
  have hp := bIntern_prefix budget b nodes idx
  refine ⟨hp, ?_⟩
  simp only [bIntern] at hp ⊢
  split
  · next hr =>
    obtain ⟨k, hk, hk'⟩ := bProbe_found nodes idx b _ _ _ hr
    exact ⟨hs, .inl (by unfold bFind; rw [hk, show (2 * k + 1) / 2 = k by omega]; exact hk')⟩
  · split
    · next hn => exact ⟨by simp; omega, .inl (by simp)⟩
    · exact ⟨hs, .inr (Nat.le_refl _)⟩

theorem bInternAll_spec (budget : Nat) :
    ∀ (L : List DConf) (nodes : Array DConf) (idx : Array Nat), nodes.size ≤ budget →
      BExt nodes (bInternAll budget L nodes idx).2.1 ∧
        (bInternAll budget L nodes idx).2.1.size ≤ budget ∧
        EdgesS budget (bInternAll budget L nodes idx).2.1 L (bInternAll budget L nodes idx).1
  | [], nodes, _, hs => ⟨BExt.refl _, hs, trivial⟩
  | b :: L, nodes, idx, hs => by
    obtain ⟨e1, s1, h1⟩ := bIntern_spec budget b nodes idx hs
    obtain ⟨e2, s2, h2⟩ := bInternAll_spec budget L _ (bIntern budget b nodes idx).2.2 s1
    exact ⟨e1.trans e2, s2, h1.mono e2, h2⟩

/-- The invariant of `bBuildGo`: the expanded nodes come first, there are at most `budget`
nodes, and each expanded node's kind is right. -/
def BInv (P : Program) (T budget : Nat) (nodes : Array DConf) (kinds : Array GKind) : Prop :=
  kinds.size ≤ nodes.size ∧ nodes.size ≤ budget ∧
    ∀ i < kinds.size, ∃ a k, nodes[i]? = some a ∧ kinds[i]? = some k ∧ KindS P T budget nodes a k

theorem BInv.push {P : Program} {T budget : Nat} {nodes nodes' : Array DConf}
    {kinds : Array GKind} (h : BInv P T budget nodes kinds) (he : BExt nodes nodes')
    (hs : nodes'.size ≤ budget) {a : DConf} (ha : nodes[kinds.size]? = some a) {k : GKind}
    (hk : KindS P T budget nodes' a k) : BInv P T budget nodes' (kinds.push k) := by
  have hlt := lt_of_getElem?_some ha
  refine ⟨by simp; have := he.1; omega, hs, fun i hi => ?_⟩
  rw [Array.size_push] at hi
  rcases Nat.lt_or_ge i kinds.size with hi' | hi'
  · obtain ⟨a', k', h1, h2, h3⟩ := h.2.2 i hi'
    exact ⟨a', k', (he.2 i (by omega)).trans h1, by simpa [Array.getElem?_push, Nat.ne_of_lt hi'] using h2,
      h3.mono he⟩
  · have : i = kinds.size := by omega
    subst this
    exact ⟨a, k, (he.2 _ hlt).trans ha, by simp, hk⟩

theorem bBuildGo_inv (P : Program) (T budget : Nat) :
    ∀ (f : Nat) (nodes : Array DConf) (kinds : Array GKind) (idx : Array Nat),
      BInv P T budget nodes kinds → kinds.size + f = budget + 1 →
      (bBuildGo P T budget f nodes kinds idx).1.kinds.size =
          (bBuildGo P T budget f nodes kinds idx).1.nodes.size ∧
        BInv P T budget (bBuildGo P T budget f nodes kinds idx).1.nodes
          (bBuildGo P T budget f nodes kinds idx).1.kinds
  | 0, _, _, _, h, hf => by have := h.1; have := h.2.1; omega
  | f + 1, nodes, kinds, idx, h, hf => by
    unfold bBuildGo
    split
    · next hn =>
      have : nodes.size ≤ kinds.size := by
        rcases Nat.lt_or_ge kinds.size nodes.size with hl | hl
        · simp [Array.getElem?_eq_getElem hl] at hn
        · exact hl
      exact ⟨by have := h.1; simp only; omega, h⟩
    · next a ha =>
      split
      · next hb =>
        exact bBuildGo_inv P T budget f _ _ _
          (h.push (BExt.refl _) h.2.1 ha (by unfold KindS; rw [hb]; trivial)) (by simp; omega)
      · next a0 a1 hb =>
        obtain ⟨e1, s1, h1⟩ := bIntern_spec budget a0 nodes idx h.2.1
        obtain ⟨e2, s2, h2⟩ := bIntern_spec budget a1 _ (bIntern budget a0 nodes idx).2.2 s1
        exact bBuildGo_inv P T budget f _ _ _
          (h.push (e1.trans e2) s2 ha (by unfold KindS; rw [hb]; exact ⟨h1.mono e2, h2⟩))
          (by simp; omega)
      · next L fl hb =>
        obtain ⟨e1, s1, h1⟩ := bInternAll_spec budget L nodes idx h.2.1
        exact bBuildGo_inv P T budget f _ _ _
          (h.push e1 s1 ha (by unfold KindS; rw [hb]; exact ⟨rfl, h1⟩)) (by simp; omega)

/-- **The graph of `bBuild` passes `DGraph.ok`** when the budget is positive. -/
theorem bBuild_ok (P : Program) (T budget : Nat) (a0 : DConf) (hb : 0 < budget) :
    (bBuild P T budget a0).1.ok P T = true := by
  obtain ⟨hsz, hinv⟩ := bBuildGo_inv P T budget (budget + 1) #[a0] #[] (bIdx0 a0)
    ⟨by simp, by simp; omega, fun i hi => by simp at hi⟩ (by simp)
  unfold bBuild
  generalize bBuildGo P T budget (budget + 1) #[a0] #[] (bIdx0 a0) = r at hsz hinv
  obtain ⟨G, idx⟩ := r
  simp only at hsz hinv ⊢
  unfold DGraph.ok
  simp only [hsz, beq_self_eq_true, Bool.true_and, Nat.all_eq_finRange_all, List.all_eq_true,
    List.mem_finRange, true_implies]
  intro ⟨i, hi⟩
  obtain ⟨a, k, h1, h2, h3⟩ := hinv.2.2 i (by omega)
  simp only [h1, h2]
  exact h3.ok hinv.2.1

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

/-- `minL` of the values `v.getD j 0` at the indices `js`, without building their list. -/
def DGraph.minAt (v : Array Nat) : List Nat → Nat
  | [] => 0
  | [j] => v.getD j 0
  | j :: k :: js => min (v.getD j 0) (minAt v (k :: js))

theorem DGraph.minAt_eq (v : Array Nat) : ∀ js, minAt v js = minL (js.map (v.getD · 0))
  | [] => rfl
  | [_] => rfl
  | j :: k :: js => by
    rw [minAt, minAt_eq v (k :: js)]
    rfl

/-- The Bellman operator at node `i`, rounding down, with unknown nodes at `0` and the value
`w i` at a `%` node `i`. -/
@[inline] def DGraph.loAtW (G : DGraph) (w : Nat → Nat) (v : Array Nat) (i : Nat) : Nat :=
  match G.kinds[i]? with
  | some .halt => w i
  | some (.read j0 j1) => (v.getD j0 0 + v.getD j1 0) / 2
  | some (.choice js f) => if f then 0 else DGraph.minAt v js
  | none => 0

/-- Update nodes `i - 1, …, 0` in place by `loAtW`, also telling whether an entry changed (or
`ch` held). -/
def DGraph.loSweepW (G : DGraph) (w : Nat → Nat) : Nat → Array Nat → Bool → Array Nat × Bool
  | 0, v, ch => (v, ch)
  | i + 1, v, ch =>
    let x := G.loAtW w v i
    let ch := ch || match v[i]? with
      | some y => y != x
      | none => false
    G.loSweepW w i (v.setIfInBounds i x) ch

/-- At most `n` sweeps, stopping after one that changes nothing. It returns the swept array,
equal to the old one, so that the old one is not kept alive and copied. `DGraph.loIterW` makes
the same updates, skipping those that cannot change anything. -/
def DGraph.loIterS (G : DGraph) (w : Nat → Nat) : Nat → Array Nat → Array Nat
  | 0, v => v
  | n + 1, v =>
    match G.loSweepW w G.nodes.size v false with
    | (v', true) => G.loIterS w n v'
    | (v', false) => v'

/-- The number of nodes whose values `loAtW` reads at a node of this kind. -/
def GKind.loDeg : GKind → Nat
  | .read _ _ => 2
  | .choice js false => js.length
  | _ => 0

/-- The `p`-th of the nodes whose values `loAtW` reads at a node of this kind. -/
def GKind.loSuccAt : GKind → Nat → Nat
  | .read j0 j1, p => if p == 0 then j0 else j1
  | .choice js _, p => js.getD p 0
  | .halt, _ => 0

/-- Whether `loAtW` at node `u` of this kind reads node `u`. -/
def GKind.loSelf (u : Nat) : GKind → Bool
  | .read j0 j1 => j0 == u || j1 == u
  | .choice js false => js.contains u
  | _ => false

/-- Update the nodes `ord[k + m - 1], …, ord[k]` in place by `loAtW`, in this order, also telling
whether an entry changed (or `ch` held). -/
def DGraph.loPass (G : DGraph) (w : Nat → Nat) (ord : Array Nat) (k : Nat) :
    Nat → Array Nat → Bool → Array Nat × Bool
  | 0, v, ch => (v, ch)
  | m + 1, v, ch =>
    let i := ord.getD (k + m) 0
    let x := G.loAtW w v i
    let ch := ch || v.getD i x != x
    G.loPass w ord k m (v.setIfInBounds i x) ch

/-- At most `n` passes of `loPass` over `ord[k], …, ord[k + m - 1]`, stopping after one that
changes nothing. -/
def DGraph.loBlock (G : DGraph) (w : Nat → Nat) (ord : Array Nat) (k m : Nat) :
    Nat → Array Nat → Array Nat
  | 0, v => v
  | n + 1, v =>
    match G.loPass w ord k m v false with
    | (v', true) => G.loBlock w ord k m n v'
    | (v', false) => v'

/-- The position of `u` in `st` below `i`, scanning down (`0` if none). -/
def stPos (st : Array Nat) (u : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if st.getD i u == u then i else stPos st u i

/-- Set `nl[2 x]` to `B` for the nodes `x = st[k], …, st[k + m - 1]`. -/
def closeGo (st : Array Nat) (B : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, nl => nl
  | m + 1, k, nl => closeGo st B m (k + 1) (nl.set! (2 * st.getD k 0) B)

/-- Insert the entry at `j` into the sorted entries `st[k], …, st[j - 1]`, swapping it down. -/
def insertDown (k : Nat) : Nat → Array Nat → Array Nat
  | 0, st => st
  | j + 1, st =>
    if k ≤ j && st.getD (j + 1) 0 < st.getD j 0 then insertDown k j (st.swapIfInBounds j (j + 1))
    else st

/-- Sort `st[k + i], …, st[k + m - 1]` into the sorted `st[k], …, st[k + i - 1]`. -/
def insertGo (k m : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, st => st
  | f + 1, i, st => if i < m then insertGo k m f (i + 1) (insertDown k (k + i) st) else st

/-- `st` with the `m` entries from `k` on in increasing order: by insertion for up to 32
entries, else by `Array.qsort`. -/
def sortSeg (st : Array Nat) (k m : Nat) : Array Nat :=
  if m ≤ 32 then insertGo k m m 1 st else st.qsort (· < ·) k (k + m - 1)

/-- Pop `m` entries. -/
def popN : Nat → Array Nat → Array Nat
  | 0, st => st
  | m + 1, st => popN m st.pop

/-- Tarjan's algorithm on the graph of the nodes below `N` that `loAtW` reads, settling each
strongly connected component of `v` by `loAtW` as it closes, when the components it reads are
settled: a component without a cycle by one update, the others by `loBlock` with `n` passes, in
decreasing order of the nodes.
`nl[2 u]` is the number of `u` (from `1`; `0` unvisited, `N + 2` once its component closed) and
`nl[2 u + 1]` its low number, `st` the stack of open nodes, `cs` the call stack in frames of three
(the node, the position of its next successor, its number of successors), `r` the next candidate
root and `cnt` the next number. -/
def DGraph.sccGo (G : DGraph) (w : Nat → Nat) (n N : Nat) :
    Nat → Nat → Nat → Array Nat → Array Nat → Array Nat → Array Nat → Array Nat
  | 0, _, _, _, _, _, v => v
  | f + 1, r, cnt, nl, st, cs, v =>
    if cs.size == 0 then
      if r < N then
        if nl.getD (2 * r) 0 == 0 then
          G.sccGo w n N f (r + 1) (cnt + 1) ((nl.set! (2 * r) cnt).set! (2 * r + 1) cnt)
            (st.push r) (((cs.push r).push 0).push (G.kinds.getD r .halt).loDeg) v
        else G.sccGo w n N f (r + 1) cnt nl st cs v
      else v
    else
      let t := cs.size
      let u := cs.getD (t - 3) 0
      let p := cs.getD (t - 2) 0
      if p < cs.getD (t - 1) 0 then
        let cs := cs.set! (t - 2) (p + 1)
        let j := (G.kinds.getD u .halt).loSuccAt p
        if N ≤ j then G.sccGo w n N f r cnt nl st cs v
        else
          let nj := nl.getD (2 * j) 0
          if nj == 0 then
            G.sccGo w n N f r (cnt + 1) ((nl.set! (2 * j) cnt).set! (2 * j + 1) cnt)
              (st.push j) (((cs.push j).push 0).push (G.kinds.getD j .halt).loDeg) v
          else
            G.sccGo w n N f r cnt (nl.set! (2 * u + 1) (min (nl.getD (2 * u + 1) 0) nj)) st cs
              v
      else
        let cs := cs.pop.pop.pop
        let lu := nl.getD (2 * u + 1) 0
        let nl := if cs.size == 0 then nl else
          let q := cs.getD (cs.size - 3) 0
          nl.set! (2 * q + 1) (min (nl.getD (2 * q + 1) 0) lu)
        if lu == nl.getD (2 * u) 0 then
          let k := stPos st u st.size
          let m := st.size - k
          let nl := closeGo st (N + 2) m k nl
          if m == 1 && !(G.kinds.getD u .halt).loSelf u then
            G.sccGo w n N f r cnt nl st.pop cs (v.setIfInBounds u (G.loAtW w v u))
          else
            let st := sortSeg st k m
            let v := G.loBlock w st k m n v
            G.sccGo w n N f r cnt nl (popN m st) cs v
        else G.sccGo w n N f r cnt nl st cs v

/-- The fuel of `sccGo`, a constant so that compiled code does not make the number at each call. -/
@[noinline] def sccFuel : Nat := 2 ^ 62

/-- The lower bound: `loIterS`, by strongly connected components (`sccGo`), each settled after
the ones it reads, so that a node outside a cycle is updated once and a cycle is swept alone, in
the order of the sweeps. Each step is an update by `loAtW`, which is
all that its soundness uses (`Chaitin.U2.loInv_iterW`). Started from `0`, where every component
settles within `n` passes and `loIterS` within `n` sweeps, both reach the least fixed point of
the updates, and so the same values. The fuel `sccFuel = 2 ^ 62` is more than the `2 N + 1` steps and one
per edge that the search takes. -/
def DGraph.loIterScc (G : DGraph) (w : Nat → Nat) (n : Nat) (v : Array Nat) : Array Nat :=
  let N := G.nodes.size
  G.sccGo w n N sccFuel 0 1 (Array.replicate (2 * N) 0) (Array.emptyWithCapacity N)
    (Array.emptyWithCapacity (3 * N)) v

/-- Whether every node that `loAtW` reads at node `i` of this kind is above `i`. -/
def GKind.loFwd (i : Nat) : GKind → Bool
  | .read j0 j1 => i < j0 && i < j1
  | .choice js false => js.all (i < ·)
  | _ => true

/-- `GKind.loFwd` at the nodes below `i`. -/
def DGraph.loFwdBelow (G : DGraph) : Nat → Bool
  | 0 => true
  | i + 1 => (G.kinds.getD i .halt).loFwd i && G.loFwdBelow i

/-- Whether `loAtW` at every node reads only nodes above it. -/
def DGraph.loFwd (G : DGraph) : Bool := G.loFwdBelow G.kinds.size

/-- Whether every node that `loAtW` reads at node `i` of this kind is above `i` and settled:
unknown (from `N` on) or marked `N + 2` in `nl` (`DGraph.settleGo`). -/
@[inline] def GKind.loSettled (i N : Nat) (nl : Array Nat) (k : GKind) : Bool :=
  let ok (j : Nat) : Bool := i < j && (N ≤ j || nl.getD (2 * j) 0 == N + 2)
  match k with
  | .read j0 j1 => ok j0 && ok j1
  | .choice js false => js.all ok
  | _ => true

/-- From node `i - 1` down, settle each node whose `loAtW` reads only settled nodes above it
(`GKind.loSettled`): update it once and mark it closed for `sccGo` (`nl[2 i] = N + 2`). Such a
node is on no cycle, and the nodes it reads are settled before it. -/
def DGraph.settleGo (G : DGraph) (w : Nat → Nat) (N : Nat) :
    Nat → Array Nat → Array Nat → Array Nat × Array Nat
  | 0, nl, v => (nl, v)
  | i + 1, nl, v =>
    if (G.kinds.getD i .halt).loSettled i N nl then
      G.settleGo w N i (nl.set! (2 * i) (N + 2)) (v.setIfInBounds i (G.loAtW w v i))
    else G.settleGo w N i nl v

/-- `loIterScc` after `settleGo`: the nodes that `settleGo` settles are closed components for
`sccGo`, which settles the others in an order where each component comes after the ones it
reads, as `loIterScc` does. A component's values depend only on those of the components it
reads, so the values are those of `loIterScc`. -/
def DGraph.loIterSet (G : DGraph) (w : Nat → Nat) (n : Nat) (v : Array Nat) : Array Nat :=
  let N := G.nodes.size
  let (nl, v) := G.settleGo w N N (Array.replicate (2 * N) 0) v
  G.sccGo w n N sccFuel 0 1 nl (Array.emptyWithCapacity N) (Array.emptyWithCapacity (3 * N)) v

/-- The lower bound: where `loAtW` reads only nodes above the one it updates (`loFwd`, as in
many breadth-first graphs), one sweep `loSweepW` from the last node down, which settles each
node after the ones it reads; elsewhere `loIterSet`. On such a graph the sweep is a fixed point,
so it is what `loIterS` gives (`Chaitin.U2.DGraph.loIterW_eq_loIterS`), and what `loIterScc`
gives, which updates each node once, after the ones it reads. The older paths, kept to measure
them: `alg = 1`, `loIterScc` alone; `alg = 2`, `loIterScc` where the graph is not `loFwd`. -/
def DGraph.loIterW (G : DGraph) (w : Nat → Nat) (n : Nat) (v : Array Nat) (alg : Nat := 0) :
    Array Nat :=
  if alg != 1 && G.loFwd then (G.loSweepW w G.nodes.size v false).1
  else if alg == 0 then G.loIterSet w n v
  else G.loIterScc w n v

/-- `loIterW` with `potD` at every `%`. -/
def DGraph.loIter (G : DGraph) (n : Nat) (v : Array Nat) (alg : Nat := 0) : Array Nat :=
  G.loIterW (fun _ => potD) n v alg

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

/-- The nodes that can reach `%` or an unknown node, by a depth-first search over the
predecessors (untrusted: `hiOk` checks the result), the same nodes as `DGraph.reach`. The
predecessors of all nodes are in one array, those of `j` from `e[j]` on. -/
def DGraph.reachDfs (G : DGraph) : Array Bool :=
  let N := G.nodes.size
  let e := sumsGo (N - 1) 1 (G.countGo N N 0 (Array.replicate N 0))
  let E := e.getD (N - 1) 0
  let (e, preds) := G.placeGo N N 0 e (Array.replicate E 0)
  let (mark, stack) := G.seedGo N N 0 (Array.replicate N false) (Array.emptyWithCapacity N)
  reachGo e preds E (N + E + 2) 0 0 mark stack

/-- Whether a node of this kind is `%` or has a successor marked in `m` or past its end. -/
def GKind.hits (m : Array Bool) : GKind → Bool
  | .halt => true
  | .read i j => m.getD i true || m.getD j true
  | .choice js _ => js.any (m.getD · true)

/-- Mark the unmarked nodes `i - 1, …, 0`, in this order, that `GKind.hits` the marks so far,
also telling whether one was marked (or `ch` held). -/
def DGraph.markSweep (G : DGraph) : Nat → Array Bool → Bool → Array Bool × Bool
  | 0, m, ch => (m, ch)
  | i + 1, m, ch =>
    if !m.getD i true && (G.kinds.getD i .halt).hits m then G.markSweep i (m.set! i true) true
    else G.markSweep i m ch

/-- At most `n` sweeps of `markSweep`, stopping after one that marks nothing. -/
def DGraph.markIter (G : DGraph) : Nat → Array Bool → Array Bool
  | 0, m => m
  | n + 1, m =>
    match G.markSweep G.nodes.size m false with
    | (m, true) => G.markIter n m
    | (m, false) => m

/-- The nodes that can reach `%` or an unknown node (untrusted: `hiOk` checks the result):
sweeps from the last node down that mark a node with a marked successor, until one marks nothing.
A sweep marks at least one more node or is the last, so `N + 1` sweeps of `N` nodes reach the
fixed point, the nodes that `DGraph.reachDfs` marks (`ChaitinTest/U2/Basic.lean` checks that they
agree). In breadth-first order most edges go up, so a sweep follows a path down to its first edge
that goes down, and there are few sweeps. -/
def DGraph.reach (G : DGraph) : Array Bool :=
  G.markIter (G.nodes.size + 1) (Array.replicate G.nodes.size false)

/-- The nodes that can reach `%` or an unknown node: `DGraph.reachDfs` where `dfs`, else
`DGraph.reach`. -/
def DGraph.reachWith (G : DGraph) (dfs : Bool) : Array Bool := if dfs then G.reachDfs else G.reach

/-- The super-solution check: `hi ≥ potD` at `%`, `≥` each successor at a choice, and
`2 · hi ≥` the sum of the two successors at a read, with unknown nodes at `potD`. -/
def DGraph.hiOk (G : DGraph) (v : Array Nat) : Bool :=
  v.size == G.nodes.size &&
    G.nodes.size.all fun i _ =>
      match G.kinds[i]? with
      | some .halt => decide (potD ≤ v.getD i potD)
      | some (.read j0 j1) => decide (v.getD j0 potD + v.getD j1 potD ≤ 2 * v.getD i potD)
      | some (.choice js _) => js.all fun j => decide (v.getD j potD ≤ v.getD i potD)
      | none => false

/-! ## Dead nodes

The capped values of the nodes lose the relations between registers, so a loop that moves two
registers in step past the cap seems to reach `%`. The relational check `aDeadD` (from the
node's abstract configuration) can prove such a node dead, `h = 0` at every configuration it
describes. `DGraph.kill` turns the nodes marked in `z` into choices without successors, and so
with upper value `0`; `reach`, `hiIter` and `hiOk` then run on it unchanged. The marks are
untrusted: `DGraph.relScan` marks a node only after `aDeadD` holds at it, which the soundness
proof checks (`Chaitin.U2.relScan_ok`). -/

/-- The graph with the nodes marked in `z` turned into choices without successors. -/
def DGraph.kill (G : DGraph) (z : Array Bool) : DGraph :=
  ⟨G.nodes, G.kinds.mapIdx fun i k => if z.getD i false then .choice [] false else k⟩

/-- Mark each index below `N` among the successors of a node in `m`. -/
def GKind.markIn (N : Nat) (m : Array Bool) : GKind → Array Bool
  | .halt => m
  | .read i j =>
    let m := if i < N then m.set! i true else m
    if j < N then m.set! j true else m
  | .choice js _ => js.foldl (init := m) fun m j => if j < N then m.set! j true else m

/-- Scan the nodes `i, …` in order (breadth-first order, so a node comes after the node that
found it), going on from the reached nodes `rch` that are not marked dead: at a reached node
with `lo = 0 < hi` and only exact values, while fewer than `k` nodes were tried (`t`), try `aDeadD` and mark the node
in `z` where it holds. -/
def DGraph.relScanGo (P : Program) (T budget k : Nat) (G : DGraph) (lo hi : Array Nat) :
    Nat → Nat → Nat → Array Bool → Array Bool → Array Bool
  | 0, _, _, _, z => z
  | f + 1, i, t, rch, z =>
    if k ≤ t then z
    else if rch.getD i false then
      let cand := lo.getD i 0 == 0 && hi.getD i potD != 0 &&
        G.nodes[i]?.any fun a => a.regs.all fun | .exact _ => true | .ge _ => false
      if cand && G.nodes[i]?.any (aDeadD P T budget) then
        G.relScanGo P T budget k lo hi f (i + 1) (t + 1) rch (z.set! i true)
      else
        G.relScanGo P T budget k lo hi f (i + 1) (if cand then t + 1 else t)
          ((G.kinds.getD i .halt).markIn G.nodes.size rch) z
    else G.relScanGo P T budget k lo hi f (i + 1) t rch z

/-- `relScanGo` from the first node, with at most `k` tries of `aDeadD` at the cap `T` and
budget `budget`. -/
def DGraph.relScan (P : Program) (T budget k : Nat) (G : DGraph) (lo hi : Array Nat) :
    Array Bool :=
  let N := G.nodes.size
  G.relScanGo P T budget k lo hi N 0 0 ((Array.replicate N false).set! 0 true)
    (Array.replicate N false)

/-! ## Tables -/

/-- The symbols of a register name: `a`–`h`, then two letters, and so on (at least). -/
def nameSyms (i : Nat) : Nat := if i < 8 then 1 else if i < 72 then 2 else 3

/-- The symbols of an argument. -/
def Arg.syms : Arg → Nat
  | .reg s => nameSyms s
  | .const n => if n = 0 then 1 else Nat.log2 n + 1

/-- The symbols of an instruction (at least). -/
def Instr.syms : Instr → Nat
  | .eq r x t => 3 + nameSyms r + x.syms + nameSyms t
  | .set r x | .add r x => 2 + nameSyms r + x.syms
  | .read r => 1 + nameSyms r
  | .halt => 1

/-- The bits of the text of `P` (at least). -/
def Program.textBits (P : Program) : Nat := 4 * P.body.foldl (fun n i => n + i.syms) 0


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
  /-- The most nodes at which `DGraph.relHi` tries the relational dead check (`0`: off). -/
  relTests : Nat := 0
  /-- `DGraph.relHi` only where `hi − lo ≥ potD / 2^relGate` at the first node. -/
  relGate : Nat := 0
  /-- The node budget of the relational dead check of `DGraph.relHi`. -/
  relBudget : Nat := deadBudget
  /-- `DGraph.relHi` only for programs of at most this many bits of text (`0`: any). -/
  relBits : Nat := 0
  /-- Whether the upper bound finds the nodes that can reach `%` by `DGraph.reachDfs` instead of
  `DGraph.reach`: the same nodes, by the older search, kept to measure the two
  (`DGraph.reachWith`). -/
  dfsReach : Bool := false
  /-- The path of the lower bound (`DGraph.loIterW`): `0` the default, `1` the components alone
  (`DGraph.loIterScc`), `2` the components where one sweep does not do (no `DGraph.settleGo`).
  The same values, kept to measure the paths. -/
  loAlg : Nat := 0
  deriving Repr

/-- The parameters the explorers use unless told otherwise: the cap and budget of `deadFrom`. -/
def dbDefault : DBParams := { cap := deadCap, budget := deadBudget, loRounds := 200, hiRounds := 200 }

/-- The bits of text that `dbAt R` leaves to a program for `DGraph.relHi`. -/
def relSlack : Nat := 12

/-- The parameters of the combined explorer at depth `R`: `dbDefault` with `DGraph.relHi`, one try
of `aDeadD` with the budget `1000` where `hi − lo ≥ potD / 2` at the first node, for programs whose
text leaves at least `relSlack` of the `R` bits (any program if `R ≤ relSlack`). -/
def dbAt (R : Nat) : DBParams :=
  { dbDefault with relTests := 1, relGate := 1, relBudget := 1000, relBits := R - relSlack }

/-- The upper bound `hi` (checked by `hiOk`, or empty) tightened where the relational dead check
proves nodes dead (`DGraph.kill`, `DGraph.relScan`), if `prm.relTests > 0`, the text of `P` has
at most `prm.relBits` bits (if not `0`) and `hi − lo` at the first node is at least
`potD / 2^prm.relGate`; the new bound is kept if it passes `hiOk`. -/
def DGraph.relHi (G : DGraph) (P : Program) (prm : DBParams) (lo hi : Array Nat) : Array Nat :=
  if prm.relTests == 0 || (prm.relBits != 0 && prm.relBits < P.textBits) ||
      hi.getD 0 potD - lo.getD 0 0 < potD / 2 ^ prm.relGate then hi
  else
    let z := G.relScan P prm.cap prm.relBudget prm.relTests lo hi
    if z.any id then
      let G' := G.kill z
      let hi0 := (G'.reachWith prm.dfsReach).map fun b => if b then potD else 0
      let hi' := G'.hiIter prm.hiRounds hi0
      if G'.hiOk hi' then hi' else hi
    else hi

/-- Bounds at every node of a graph: `lo[i] ≤ potD · h ≤ hi[i]` for every configuration that
`nodes[i]` describes, with `0` and `potD` past the ends of the arrays. -/
structure BTable where
  /-- The cap on abstract values that the nodes were built with. -/
  cap : Nat
  /-- The slots of the index of the nodes (untrusted: `find` checks the node). -/
  idx : Array Nat
  /-- The abstract configuration of each node. -/
  nodes : Array DConf
  /-- The lower bound at each node. -/
  lo : Array Nat
  /-- The upper bound at each node, empty if `hiOk` failed. -/
  hi : Array Nat

/-- The bounds `(lo, hi)` at node `a`, if the table has it. -/
def BTable.find (tb : BTable) (a : DConf) : Option (Nat × Nat) :=
  let r := bFind tb.nodes tb.idx a (bHash a)
  if r % 2 = 1 then
    let i := r / 2
    if tb.nodes[i]? == some a then some (tb.lo.getD i 0, tb.hi.getD i potD) else none
  else none

/-- The bounds for the concrete `(pc, regs)`, if the table has its node. -/
def BTable.findC (tb : BTable) (pc : Nat) (regs : Array Nat) : Option (Nat × Nat) :=
  tb.find (DConf.ofConcrete tb.cap pc regs)

/-- The upper bound of the table: `hiIter` from `reach`, checked by `hiOk` (empty if it fails),
then `DGraph.relHi`. -/
def DGraph.hiTab (G : DGraph) (P : Program) (prm : DBParams) (lo : Array Nat) : Array Nat :=
  let hi0 := (G.reachWith prm.dfsReach).map fun b => if b then potD else 0
  let hi := G.hiIter prm.hiRounds hi0
  G.relHi P prm lo (if G.hiOk hi then hi else #[])

/-- The table of the graph reachable from the concrete `(pc, regs)`, empty if the graph fails
`DGraph.ok`. -/
def mkTable (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) : BTable :=
  let a0 := DConf.ofConcrete prm.cap pc regs
  let (G, idx) := bBuild P prm.cap prm.budget a0
  if G.ok P prm.cap then
    let lo := G.loIter prm.loRounds (Array.replicate G.nodes.size 0) prm.loAlg
    ⟨prm.cap, idx, G.nodes, lo, G.hiTab P prm lo⟩
  else ⟨prm.cap, #[], #[], #[], #[]⟩

/-- `mkTable` without the check where the budget is positive (`mkTable_eq_fast`). -/
def mkTableF (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) : BTable :=
  let a0 := DConf.ofConcrete prm.cap pc regs
  let (G, idx) := bBuild P prm.cap prm.budget a0
  if 0 < prm.budget || G.ok P prm.cap then
    let lo := G.loIter prm.loRounds (Array.replicate G.nodes.size 0) prm.loAlg
    ⟨prm.cap, idx, G.nodes, lo, G.hiTab P prm lo⟩
  else ⟨prm.cap, #[], #[], #[], #[]⟩

@[csimp] theorem mkTable_eq_fast : @mkTable = @mkTableF := by
  funext P prm pc regs
  have h := bBuild_ok P prm.cap prm.budget (DConf.ofConcrete prm.cap pc regs)
  unfold mkTable mkTableF
  dsimp only
  generalize bBuild P prm.cap prm.budget (DConf.ofConcrete prm.cap pc regs) = r at h
  obtain ⟨G, idx⟩ := r
  by_cases hb : 0 < prm.budget
  · simp [hb, h hb]
  · simp [hb]

/-- Whether no run from a node of `G` leaves it or may take an illegal branch: every node is `%`,
a read, or a choice that cannot fail, with every successor in `G`. -/
def DGraph.closedOk (G : DGraph) : Bool :=
  G.kinds.all fun k =>
    match k with
    | .halt => true
    | .read i j => decide (i < G.nodes.size) && decide (j < G.nodes.size)
    | .choice js f => !f && js.all (decide <| · < G.nodes.size)

/-- `mkTable`, and whether its graph passes `DGraph.ok` and `DGraph.closedOk`
(`mkTableX_fst`). -/
def mkTableX (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) : BTable × Bool :=
  let a0 := DConf.ofConcrete prm.cap pc regs
  let (G, idx) := bBuild P prm.cap prm.budget a0
  if G.ok P prm.cap then
    let lo := G.loIter prm.loRounds (Array.replicate G.nodes.size 0) prm.loAlg
    (⟨prm.cap, idx, G.nodes, lo, G.hiTab P prm lo⟩, G.closedOk)
  else (⟨prm.cap, #[], #[], #[], #[]⟩, false)

/-- `mkTableX` without the check where the budget is positive (`mkTableX_eq_fast`). -/
def mkTableXF (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) : BTable × Bool :=
  let a0 := DConf.ofConcrete prm.cap pc regs
  let (G, idx) := bBuild P prm.cap prm.budget a0
  if 0 < prm.budget || G.ok P prm.cap then
    let lo := G.loIter prm.loRounds (Array.replicate G.nodes.size 0) prm.loAlg
    (⟨prm.cap, idx, G.nodes, lo, G.hiTab P prm lo⟩, G.closedOk)
  else (⟨prm.cap, #[], #[], #[], #[]⟩, false)

@[csimp] theorem mkTableX_eq_fast : @mkTableX = @mkTableXF := by
  funext P prm pc regs
  have h := bBuild_ok P prm.cap prm.budget (DConf.ofConcrete prm.cap pc regs)
  unfold mkTableX mkTableXF
  dsimp only
  generalize bBuild P prm.cap prm.budget (DConf.ofConcrete prm.cap pc regs) = r at h
  obtain ⟨G, idx⟩ := r
  by_cases hb : 0 < prm.budget
  · simp [hb, h hb]
  · simp [hb]

theorem mkTableX_fst (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) :
    (mkTableX P prm pc regs).1 = mkTable P prm pc regs := by
  unfold mkTableX mkTable
  dsimp only
  generalize bBuild P prm.cap prm.budget (DConf.ofConcrete prm.cap pc regs) = r
  obtain ⟨G, idx⟩ := r
  by_cases hG : G.ok P prm.cap = true <;> simp [hG]

/-- `(lo, hi)` with `lo ≤ potD · h(pc, regs) ≤ hi` (`Chaitin.U2.dataBound_sound`), and
`(0, potD)` when the graph is not usable. -/
def dataBound (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) : Nat × Nat :=
  ((mkTable P prm pc regs).findC pc regs).getD (0, potD)

end Chaitin.U2
