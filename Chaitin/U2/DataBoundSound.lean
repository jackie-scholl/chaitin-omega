module

public import Chaitin.U2.DataBound
public import Chaitin.U2.DeadSound
public import Chaitin.U2.RelDeadSound
public import Chaitin.U2.HaltMass
public import Chaitin.Computability.Brackets
public import Chaitin.Computability.ListFacts

/-!
# Soundness of the data-mode bounds

The bounds are on the halting mass `hmass` (`Chaitin.U2.HaltMass`). At a choice node the mass
is that of the concrete successor, which `dsucc` covers (`bstep_choice`).

* `loInv_iterW`: each in-place update of `DGraph.loIterW` keeps `lo ≤ potD · hmass`, because
  `hmass` satisfies the equations the update rounds down, for any values at `%` that bound
  `potD · hmass` there (`DGraph.WOk`); `DGraph.loIter` takes `potD` (`loInv_iter`);
* `hiInv_all`: a table that passes `DGraph.hiOk` bounds `potD · hmassN P n` for every `n`, by
  induction on `n`, and so `potD · hmass` (`mul_hmass_le`);
* `hiInv_kill`: the same for the graph with the nodes that `aDeadD` proves dead turned into
  choices without successors (`DGraph.kill`), since `hmass = 0` there (`aDeadD_hmass`); so
  `DGraph.relHi` keeps the upper bound sound (`relHi_good`);
* `dataBound_sound` and `mkTable_sound`.
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

/-! ## One node -/

theorem bstep_halt {P : Program} {T : Nat} {a : DConf} (hb : bstep P T a = .halt) :
    P.body[a.pc]? = some .halt := by
  unfold bstep at hb
  split at hb <;> first | assumption | cases hb

theorem bstep_read {P : Program} {T : Nat} {a a0 a1 : DConf} (hb : bstep P T a = .read a0 a1) :
    ∃ r, P.body[a.pc]? = some (.read r) ∧ a0 = (a.put r (.exact 0)).adv ∧
      a1 = (a.put r (.exact 1)).adv := by
  unfold bstep at hb
  split at hb <;> cases hb
  next r _ => exact ⟨r, by assumption, rfl, rfl⟩

theorem bstep_read_rel {a : DConf} {c : Config} (h : a.Rel c) (r : Nat) (b : Nat) :
    ((a.put r (.exact b)).adv).Rel (c.put r b).adv :=
  (h.put (v := .exact b) rfl r).adv

/-- At a choice, either the step may fail and the mass is `0`, or the concrete successor is
one of `L`, with the same mass one step later. -/
theorem bstep_choice {P : Program} {T : Nat} {S' S : Config → Prop} (hS : StepOf P S' S)
    {a : DConf} {c : Config} (h : a.Rel c) {L : List DConf} {f : Bool}
    (hb : bstep P T a = .choice L f) :
    (f = true ∧ hmassOf S' c = 0) ∨ ∃ c' a', a' ∈ L ∧ a'.Rel c' ∧ hmassOf S' c = hmassOf S c' := by
  have hpc : c.pc = a.pc := h.pc
  have h0 := h.input []
  have next_case : ∀ {i : Instr}, P.body[a.pc]? = some i → (∀ r, i ≠ .read r) → i ≠ .halt →
      L = (dsucc P T a).getD [] → (f = false → step P { c with input := [] } ≠ .fatal) →
      (f = true ∧ hmassOf S' c = 0) ∨
        ∃ c' a', a' ∈ L ∧ a'.Rel c' ∧ hmassOf S' c = hmassOf S c' := by
    intro i hi hr hh hL hf
    rcases hmassOf_det hS (hpc ▸ hi) hr hh with ⟨hs, hm⟩ | ⟨c', hs, hm⟩
    · cases f
      · exact absurd hs (hf rfl)
      · exact .inl ⟨rfl, hm⟩
    · cases hd : dsucc P T a with
      | none => cases i <;> simp_all [dsucc, DConf.istep, ← apply_ite some]
      | some L' =>
        obtain ⟨-, h2⟩ := dsucc_sound h0 hd
        obtain ⟨a', ha', hr'⟩ := h2 c' hs
        rw [hd] at hL
        exact .inr ⟨c', a', by simpa [hL] using ha', hr', hm⟩
  unfold bstep at hb
  split at hb
  · next hn =>
    cases hb
    exact .inl ⟨rfl, hmassOf_none hS (hpc ▸ hn)⟩
  · cases hb
  · cases hb
  · next r x t hi =>
    cases hb
    refine next_case hi (by simp) (by simp) rfl fun hf hs => ?_
    have hs' : step P { c with input := [] } = exec P (.eq r x t) { c with input := [] } := by
      simp [step, hpc, hi]
    rw [hs'] at hs
    simp only [exec] at hs
    split_ifs at hs with he hl
    have hA := h.regs r
    have hB := h.val x
    have hc : (a.get r).canEq (a.val x) = true :=
      DVal.canEq_of hA (by have : c.get r = c.val x := he; rw [this]; exact hB)
    have ht := h.regs t
    rw [hc, Bool.true_and] at hf
    have hl' : ¬ c.get t < P.body.size := hl
    cases hat : a.get t with
    | exact l =>
      rw [hat] at ht hf
      simp only [DVal.Rel] at ht
      simp only [decide_eq_false_iff_not] at hf
      omega
    | ge l => rw [hat] at hf; cases hf
  · next r x hi =>
    cases hb
    exact next_case hi (by simp) (by simp) rfl fun _ => by
      simp [step, hpc, hi, exec]
  · next r x hi =>
    cases hb
    exact next_case hi (by simp) (by simp) rfl fun _ => by
      simp [step, hpc, hi, exec]

/-! ## The graph -/

theorem DGraph.ok_at {P : Program} {T : Nat} {G : DGraph} (hG : G.ok P T = true) {i : Nat}
    {a : DConf} (ha : G.nodes[i]? = some a) :
    ∃ k, G.kinds[i]? = some k ∧ G.kindOk P T a k = true := by
  unfold DGraph.ok at hG
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.all_eq_finRange_all, List.all_eq_true,
    List.mem_finRange, true_implies] at hG
  obtain ⟨hsz, hall⟩ := hG
  have hi : i < G.nodes.size := by
    rcases Nat.lt_or_ge i G.nodes.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at ha
  have := hall ⟨i, hi⟩
  rw [ha] at this
  cases hk : G.kinds[i]? with
  | none => rw [hk] at this; cases this
  | some k => rw [hk] at this; exact ⟨k, rfl, this⟩

/-- What `DGraph.kindOk` says about a node: `%`, a read with both successors, or a choice whose
successors are those of `bstep`. -/
theorem DGraph.kindOk_cases {P : Program} {T : Nat} {G : DGraph} {a : DConf} {k : GKind}
    (hko : G.kindOk P T a k = true) :
    (k = .halt ∧ P.body[a.pc]? = some .halt) ∨
    (∃ j0 j1 r, k = .read j0 j1 ∧ P.body[a.pc]? = some (.read r) ∧
      G.edgeOk (a.put r (.exact 0)).adv j0 = true ∧ G.edgeOk (a.put r (.exact 1)).adv j1 = true) ∨
    (∃ js f L, k = .choice js f ∧ bstep P T a = .choice L f ∧ G.edgesOk L js = true) := by
  unfold DGraph.kindOk at hko
  cases hbs : bstep P T a with
  | halt =>
    rw [hbs] at hko
    cases k <;> simp only [Bool.false_eq_true] at hko
    exact .inl ⟨rfl, bstep_halt hbs⟩
  | read a0 a1 =>
    rw [hbs] at hko
    cases k with
    | read j0 j1 =>
      simp only [Bool.and_eq_true] at hko
      obtain ⟨r, hr, rfl, rfl⟩ := bstep_read hbs
      exact .inr (.inl ⟨j0, j1, r, rfl, hr, hko⟩)
    | _ => simp at hko
  | choice L f =>
    rw [hbs] at hko
    cases k with
    | choice js f' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hko
      obtain ⟨rfl, hko⟩ := hko
      exact .inr (.inr ⟨js, f, L, rfl, rfl, hko⟩)
    | _ => simp at hko

/-- What `DGraph.ok` says about node `i`, by `DGraph.kindOk_cases`. -/
theorem DGraph.node_cases {P : Program} {T : Nat} {G : DGraph} (hG : G.ok P T = true) {i : Nat}
    {a : DConf} (ha : G.nodes[i]? = some a) :
    (G.kinds[i]? = some .halt ∧ P.body[a.pc]? = some .halt) ∨
    (∃ j0 j1 r, G.kinds[i]? = some (.read j0 j1) ∧ P.body[a.pc]? = some (.read r) ∧
      G.edgeOk (a.put r (.exact 0)).adv j0 = true ∧ G.edgeOk (a.put r (.exact 1)).adv j1 = true) ∨
    (∃ js f L, G.kinds[i]? = some (.choice js f) ∧ bstep P T a = .choice L f ∧
      G.edgesOk L js = true) := by
  obtain ⟨k, hk, hko⟩ := G.ok_at hG ha
  rcases kindOk_cases hko with ⟨rfl, h⟩ | ⟨j0, j1, r, rfl, h⟩ | ⟨js, f, L, rfl, h⟩
  exacts [.inl ⟨hk, h⟩, .inr (.inl ⟨j0, j1, r, hk, h⟩), .inr (.inr ⟨js, f, L, hk, h⟩)]

theorem DGraph.edgeOk_cases {G : DGraph} {b : DConf} {j : Nat} (h : G.edgeOk b j = true) :
    G.nodes.size ≤ j ∨ G.nodes[j]? = some b := by
  unfold DGraph.edgeOk at h
  split at h
  · next c hc => exact .inr (by rw [hc, beq_iff_eq.mp h])
  · next hc => exact .inl (by simpa using hc)

theorem DGraph.edgesOk_mem {G : DGraph} : ∀ {L : List DConf} {js : List Nat},
    G.edgesOk L js = true → ∀ {b}, b ∈ L → ∃ j ∈ js, G.edgeOk b j = true
  | [], [], _, _, hb => by cases hb
  | b :: L, j :: js, h, b', hb => by
    simp only [DGraph.edgesOk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨j, List.mem_cons_self .., h.1⟩
    · obtain ⟨j', hj', he⟩ := edgesOk_mem h.2 hb
      exact ⟨j', List.mem_cons_of_mem _ hj', he⟩
  | [], _ :: _, h, _, _ => by simp [DGraph.edgesOk] at h
  | _ :: _, [], h, _, _ => by simp [DGraph.edgesOk] at h

private theorem minL_le : ∀ {l : List Nat} {y : Nat}, y ∈ l → minL l ≤ y
  | [x], y, h => by simp at h; simp [minL, h]
  | x :: z :: l, y, h => by
    simp only [minL]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.min_le_left _ _
    · exact (Nat.min_le_right _ _).trans (minL_le h)

private theorem two_inv_mul_le {x y : ℝ≥0∞} (h : x ≤ 2 * y) : 2⁻¹ * x ≤ y := by
  calc 2⁻¹ * x ≤ 2⁻¹ * (2 * y) := by gcongr
    _ = y := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

private theorem natCast_half_le (x : Nat) : ((x / 2 : Nat) : ℝ≥0∞) ≤ 2⁻¹ * x := by
  have h : 2 * (x / 2) ≤ x := Nat.mul_div_le x 2
  calc ((x / 2 : Nat) : ℝ≥0∞) = 2⁻¹ * (2 * (x / 2 : Nat)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 2⁻¹ * x := by gcongr; exact_mod_cast h

/-! ## The upper bound -/

/-- `v` bounds `potD · hmassN P n` at every node. -/
def HiInv (P : Program) (G : DGraph) (v : Array Nat) (n : Nat) : Prop :=
  ∀ j a c, G.nodes[j]? = some a → a.Rel c → (potD : ℝ≥0∞) * hmassN P n c ≤ v.getD j potD

theorem hi_succ {P : Program} {G : DGraph} {v : Array Nat} {n : Nat}
    (hsz : v.size = G.nodes.size) (hI : HiInv P G v n) {b : DConf} {j : Nat}
    (he : G.edgeOk b j = true) {c : Config} (hb : b.Rel c) :
    (potD : ℝ≥0∞) * hmassN P n c ≤ v.getD j potD := by
  rcases G.edgeOk_cases he with h | h
  · rw [getD_of_size_le (hsz ▸ h)]
    calc (potD : ℝ≥0∞) * hmassN P n c ≤ potD * 1 := by gcongr; exact hmassN_le_one P n c
      _ = potD := mul_one _
  · exact hI j b c h hb

theorem hiOk_at {G : DGraph} {v : Array Nat} (h : G.hiOk v = true) :
    v.size = G.nodes.size ∧ ∀ i < G.nodes.size, match G.kinds[i]? with
      | some .halt => potD ≤ v.getD i potD
      | some (.read j0 j1) => v.getD j0 potD + v.getD j1 potD ≤ 2 * v.getD i potD
      | some (.choice js _) => ∀ j ∈ js, v.getD j potD ≤ v.getD i potD
      | none => False := by
  unfold DGraph.hiOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.all_eq_finRange_all, List.all_eq_true,
    List.mem_finRange, true_implies] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have := h.2 ⟨i, hi⟩
  split at this <;> simp_all

theorem hiInv_all {P : Program} {T : Nat} {G : DGraph} (hG : G.ok P T = true) {v : Array Nat}
    (hok : G.hiOk v = true) : ∀ n, HiInv P G v n := by
  obtain ⟨hsz, hchk⟩ := hiOk_at hok
  intro n
  induction n with
  | zero => intro j a c _ _; simp [hmassN_zero]
  | succ n ih =>
    intro j a c ha hac
    have hj : j < G.nodes.size := by
      rcases Nat.lt_or_ge j G.nodes.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at ha
    have hc := hchk j hj
    have hS := stepOf_run P n
    rcases G.node_cases hG ha with ⟨hk, hb⟩ | ⟨j0, j1, r, hk, hr, he0, he1⟩ |
        ⟨js, f, L, hk, hbs, hes⟩ <;> rw [hk] at hc <;> simp only at hc
    · rw [hmassN, hmassOf_halt hS (hac.pc ▸ hb), mul_one]
      exact_mod_cast hc
    · rw [hmassN, hmassOf_read hS (hac.pc ▸ hr)]
      have h0 := hi_succ hsz ih he0 (bstep_read_rel hac r 0)
      have h1 := hi_succ hsz ih he1 (bstep_read_rel hac r 1)
      rw [mul_left_comm, mul_add]
      refine two_inv_mul_le ((add_le_add h0 h1).trans ?_)
      exact_mod_cast hc
    · rcases bstep_choice hS hac hbs with ⟨-, hm⟩ | ⟨c', a', ha', hr', hm⟩
      · rw [hmassN, hm]; simp
      · obtain ⟨j', hj', he⟩ := G.edgesOk_mem hes ha'
        rw [hmassN, hm]
        refine (hi_succ hsz ih he hr').trans ?_
        exact_mod_cast hc j' hj'

/-! ## Dead nodes -/

theorem aDeadD_hmass {P : Program} {T budget : Nat} {a : DConf} (h : aDeadD P T budget a = true)
    {c : Config} (hc : a.Rel c) : hmass P c = 0 :=
  hmassOf_zero _ c fun x ⟨n, hn⟩ => aDeadD_sound h (hc.input x) n hn

/-- Every node marked in `z` is proved dead by `aDeadD`. -/
def ZOk (P : Program) (T budget : Nat) (G : DGraph) (z : Array Bool) : Prop :=
  ∀ i, z.getD i false = true → G.nodes[i]?.any (aDeadD P T budget) = true

theorem relScanGo_ok {P : Program} {T budget k : Nat} {G : DGraph} {lo hi : Array Nat} :
    ∀ f i t rch z, ZOk P T budget G z →
      ZOk P T budget G (G.relScanGo P T budget k lo hi f i t rch z)
  | 0, _, _, _, _, h => h
  | f + 1, i, t, rch, z, h => by
    have ih := relScanGo_ok (P := P) (T := T) (budget := budget) (k := k) (G := G) (lo := lo)
      (hi := hi) f
    simp only [DGraph.relScanGo]
    split
    · exact h
    · split
      · split
        · next hc =>
          refine ih _ _ _ _ fun j hj => ?_
          by_cases hij : i = j
          · subst hij
            simp only [Bool.and_eq_true] at hc
            exact hc.2
          · apply h j
            simpa [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, hij] using hj
        · exact ih _ _ _ _ h
      · exact ih _ _ _ _ h

theorem relScan_ok (P : Program) (T budget k : Nat) (G : DGraph) (lo hi : Array Nat) :
    ZOk P T budget G (G.relScan P T budget k lo hi) :=
  relScanGo_ok _ _ _ _ _ fun i hi => by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at hi
    split at hi <;> simp at hi

theorem DGraph.kill_kinds (G : DGraph) (z : Array Bool) (i : Nat) (hz : z.getD i false = false) :
    (G.kill z).kinds[i]? = G.kinds[i]? := by
  rw [Array.getD_eq_getD_getElem?] at hz
  simp [DGraph.kill, Array.getElem?_mapIdx, hz]

/-- `hiInv_all` for the graph with the nodes marked in `z` killed, where `aDeadD` proves them
dead. -/
theorem hiInv_kill {P : Program} {T T' budget : Nat} {G : DGraph} (hG : G.ok P T = true)
    {z : Array Bool} (hz : ZOk P T' budget G z) {v : Array Nat}
    (hok : (G.kill z).hiOk v = true) : ∀ n, HiInv P G v n := by
  obtain ⟨hsz, hchk⟩ := hiOk_at hok
  have hsz : v.size = G.nodes.size := hsz
  intro n
  induction n with
  | zero => intro j a c _ _; simp [hmassN_zero]
  | succ n ih =>
    intro j a c ha hac
    have hj : j < G.nodes.size := by
      rcases Nat.lt_or_ge j G.nodes.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at ha
    cases hzj : z.getD j false with
    | true =>
      have hd := hz j hzj
      rw [ha] at hd
      calc (potD : ℝ≥0∞) * hmassN P (n + 1) c ≤ potD * hmass P c := by
            gcongr; exact hmassN_le_hmass P _ c
        _ = 0 := by rw [aDeadD_hmass (by simpa using hd) hac, mul_zero]
        _ ≤ _ := zero_le
    | false =>
    have hc := hchk j hj
    rw [G.kill_kinds z j hzj] at hc
    have hS := stepOf_run P n
    rcases G.node_cases hG ha with ⟨hk, hb⟩ | ⟨j0, j1, r, hk, hr, he0, he1⟩ |
        ⟨js, f, L, hk, hbs, hes⟩ <;> rw [hk] at hc <;> simp only at hc
    · rw [hmassN, hmassOf_halt hS (hac.pc ▸ hb), mul_one]
      exact_mod_cast hc
    · rw [hmassN, hmassOf_read hS (hac.pc ▸ hr)]
      have h0 := hi_succ hsz ih he0 (bstep_read_rel hac r 0)
      have h1 := hi_succ hsz ih he1 (bstep_read_rel hac r 1)
      rw [mul_left_comm, mul_add]
      refine two_inv_mul_le ((add_le_add h0 h1).trans ?_)
      exact_mod_cast hc
    · rcases bstep_choice hS hac hbs with ⟨-, hm⟩ | ⟨c', a', ha', hr', hm⟩
      · rw [hmassN, hm]; simp
      · obtain ⟨j', hj', he⟩ := G.edgesOk_mem hes ha'
        rw [hmassN, hm]
        refine (hi_succ hsz ih he hr').trans ?_
        exact_mod_cast hc j' hj'

/-- `v` bounds `potD · hmass P` at every node, with `potD` past the end. -/
def HiGood (P : Program) (G : DGraph) (v : Array Nat) : Prop :=
  ∀ j a c, G.nodes[j]? = some a → a.Rel c → (potD : ℝ≥0∞) * hmass P c ≤ v.getD j potD

theorem relHi_good {P : Program} {prm : DBParams} {G : DGraph} (hG : G.ok P prm.cap = true)
    {lo hi : Array Nat} (h : HiGood P G hi) : HiGood P G (G.relHi P prm lo hi) := by
  unfold DGraph.relHi
  split
  · exact h
  · dsimp only
    split
    · split
      · next hok =>
        exact fun j a c ha hac => mul_hmass_le fun n =>
          hiInv_kill hG (relScan_ok _ _ _ _ _ _ _) hok n j a c ha hac
      · exact h
    · exact h

/-! ## The lower bound -/

/-- `v` is below `potD · hmass P` at every node, and `0` past the nodes. -/
def LoInv (P : Program) (G : DGraph) (v : Array Nat) : Prop :=
  v.size ≤ G.nodes.size ∧
    ∀ j a c, G.nodes[j]? = some a → a.Rel c → (v.getD j 0 : ℝ≥0∞) ≤ potD * hmass P c

theorem lo_succ {P : Program} {G : DGraph} {v : Array Nat} (hI : LoInv P G v) {b : DConf}
    {j : Nat} (he : G.edgeOk b j = true) {c : Config} (hb : b.Rel c) :
    (v.getD j 0 : ℝ≥0∞) ≤ potD * hmass P c := by
  rcases G.edgeOk_cases he with h | h
  · rw [getD_of_size_le (hI.1.trans h)]; simp
  · exact hI.2 j b c h hb

/-- Every node of `G` is a node of the graph of `P`, with a value `w i ≤ potD` if it is `%`, or a
`%` node whose value `w i` bounds `potD · hmass P` at every configuration it describes. -/
def DGraph.WOk (P : Program) (T : Nat) (G : DGraph) (w : Nat → Nat) : Prop :=
  ∀ i a, G.nodes[i]? = some a → ∃ k, G.kinds[i]? = some k ∧
    ((G.kindOk P T a k = true ∧ w i ≤ potD) ∨
      (k = .halt ∧ ∀ c, a.Rel c → (w i : ℝ≥0∞) ≤ potD * hmass P c))

theorem DGraph.wOk_of_ok {P : Program} {T : Nat} {G : DGraph} (hG : G.ok P T = true) :
    G.WOk P T fun _ => potD := fun _ _ ha =>
  let ⟨k, hk, hko⟩ := G.ok_at hG ha
  ⟨k, hk, .inl ⟨hko, le_rfl⟩⟩

theorem loAtW_le {P : Program} {T : Nat} {G : DGraph} {w : Nat → Nat} (hW : G.WOk P T w)
    {v : Array Nat} (hI : LoInv P G v) {i : Nat} {a : DConf} (ha : G.nodes[i]? = some a)
    {c : Config} (hac : a.Rel c) : (G.loAtW w v i : ℝ≥0∞) ≤ potD * hmass P c := by
  have hS := stepOf_halts P
  obtain ⟨k, hk, hko | ⟨rfl, hw⟩⟩ := hW i a ha
  · unfold DGraph.loAtW
    rw [hk]
    rcases DGraph.kindOk_cases hko.1 with ⟨rfl, hb⟩ | ⟨j0, j1, r, rfl, hr, he0, he1⟩ |
        ⟨js, f, L, rfl, hbs, hes⟩ <;> simp only
    · rw [hmass, hmassOf_halt hS (hac.pc ▸ hb), mul_one]
      exact_mod_cast hko.2
    · rw [hmass, hmassOf_read hS (hac.pc ▸ hr)]
      have h0 := lo_succ hI he0 (bstep_read_rel hac r 0)
      have h1 := lo_succ hI he1 (bstep_read_rel hac r 1)
      refine (natCast_half_le _).trans ?_
      rw [mul_left_comm, mul_add]
      gcongr
      push_cast
      exact add_le_add h0 h1
    · split
      · simp
      · next hf =>
        rcases bstep_choice hS hac hbs with ⟨hf', -⟩ | ⟨c', a', ha', hr', hm⟩
        · exact absurd hf' hf
        · obtain ⟨j', hj', he⟩ := G.edgesOk_mem hes ha'
          rw [hmass, hm, DGraph.minAt_eq]
          refine le_trans ?_ (lo_succ hI he hr')
          exact_mod_cast minL_le (List.mem_map_of_mem hj')
  · unfold DGraph.loAtW
    rw [hk]
    exact hw c hac

theorem loInv_setW {P : Program} {T : Nat} {G : DGraph} {w : Nat → Nat} (hW : G.WOk P T w)
    {v : Array Nat} (hI : LoInv P G v) (i : Nat) :
    LoInv P G (v.setIfInBounds i (G.loAtW w v i)) := by
  refine ⟨by simpa using hI.1, fun j a c ha hac => ?_⟩
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hij : i = j
  · subst hij
    by_cases hlt : i < v.size
    · simpa [hlt] using loAtW_le hW hI ha hac
    · simp [hlt]
  · simpa [hij, Array.getD_eq_getD_getElem?] using hI.2 j a c ha hac

theorem loInv_sweepW {P : Program} {T : Nat} {G : DGraph} {w : Nat → Nat} (hW : G.WOk P T w) :
    ∀ n v ch, LoInv P G v → LoInv P G (G.loSweepW w n v ch).1
  | 0, _, _, h => h
  | n + 1, _, _, h => loInv_sweepW hW n _ _ (loInv_setW hW h n)

theorem loInv_pass {P : Program} {T : Nat} {G : DGraph} {w : Nat → Nat} (hW : G.WOk P T w)
    (ord : Array Nat) (k : Nat) : ∀ m v ch, LoInv P G v → LoInv P G (G.loPass w ord k m v ch).1
  | 0, _, _, h => h
  | m + 1, _, _, h => loInv_pass hW ord k m _ _ (loInv_setW hW h _)

theorem loInv_block {P : Program} {T : Nat} {G : DGraph} {w : Nat → Nat} (hW : G.WOk P T w)
    (ord : Array Nat) (k m : Nat) : ∀ n v, LoInv P G v → LoInv P G (G.loBlock w ord k m n v)
  | 0, _, h => h
  | n + 1, v, h => by
    have hs := loInv_pass hW ord k m v false h
    simp only [DGraph.loBlock]
    generalize G.loPass w ord k m v false = r at hs ⊢
    obtain ⟨v', b⟩ := r
    cases b
    · exact hs
    · exact loInv_block hW ord k m n v' hs

theorem loInv_sccGo {P : Program} {T : Nat} {G : DGraph} {w : Nat → Nat} (hW : G.WOk P T w)
    (n N : Nat) : ∀ f r cnt nl st cs v, LoInv P G v → LoInv P G (G.sccGo w n N f r cnt nl st cs v)
  | 0, _, _, _, _, _, _, h => h
  | f + 1, r, cnt, nl, st, cs, v, h => by
    have ih := loInv_sccGo hW n N f
    simp only [DGraph.sccGo]
    repeat' split
    all_goals first
      | exact h
      | exact ih _ _ _ _ _ _ h
      | exact ih _ _ _ _ _ _ (loInv_setW hW h _)
      | exact ih _ _ _ _ _ _ (loInv_block hW _ _ _ _ _ h)

theorem loInv_settleGo {P : Program} {T : Nat} {G : DGraph} {w : Nat → Nat} (hW : G.WOk P T w)
    (N : Nat) : ∀ i nl v, LoInv P G v → LoInv P G (G.settleGo w N i nl v).2
  | 0, _, _, h => h
  | i + 1, nl, v, h => by
    simp only [DGraph.settleGo]
    split
    · exact loInv_settleGo hW N i _ _ (loInv_setW hW h i)
    · exact loInv_settleGo hW N i _ _ h

theorem loInv_iterW {P : Program} {T : Nat} {G : DGraph} {w : Nat → Nat} (hW : G.WOk P T w)
    (n : Nat) (v : Array Nat) (h : LoInv P G v) (alg : Nat := 0) :
    LoInv P G (G.loIterW w n v alg) := by
  unfold DGraph.loIterW DGraph.loIterSet
  split
  · exact loInv_sweepW hW _ v false h
  · split
    · have hs := loInv_settleGo hW G.nodes.size G.nodes.size (Array.replicate (2 * G.nodes.size) 0)
        v h
      exact loInv_sccGo hW n _ _ _ _ _ _ _ _ hs
    · exact loInv_sccGo hW n _ _ _ _ _ _ _ v h

theorem loInv_iter {P : Program} {T : Nat} {G : DGraph} (hG : G.ok P T = true) (n : Nat)
    (v : Array Nat) (h : LoInv P G v) (alg : Nat := 0) : LoInv P G (G.loIter n v alg) :=
  loInv_iterW (DGraph.wOk_of_ok hG) n v h alg

/-! ## One sweep where `loAtW` reads only nodes above -/

theorem DGraph.loFwd_getD {G : DGraph} (hf : G.loFwd = true) (i : Nat) :
    (G.kinds.getD i .halt).loFwd i = true := by
  have below : ∀ m, G.loFwdBelow m = true → i < m → (G.kinds.getD i .halt).loFwd i = true := by
    intro m
    induction m with
    | zero => intro _ hi; omega
    | succ m ih =>
      intro h hi
      simp only [DGraph.loFwdBelow, Bool.and_eq_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih h.2 hi
      · exact h.1
  by_cases hi : i < G.kinds.size
  · exact below _ hf hi
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hi), GKind.loFwd]

/-- At a node whose kind reads only nodes above it, `loAtW` depends only on the values above. -/
theorem DGraph.loAtW_congr {G : DGraph} {w : Nat → Nat} {v v' : Array Nat} {i : Nat}
    (hf : (G.kinds.getD i .halt).loFwd i = true)
    (h : ∀ j, i < j → v.getD j 0 = v'.getD j 0) : G.loAtW w v i = G.loAtW w v' i := by
  unfold DGraph.loAtW
  cases hk : G.kinds[i]? with
  | none => rfl
  | some k =>
    have hk' : G.kinds.getD i .halt = k := by simp [Array.getD_eq_getD_getElem?, hk]
    rw [hk'] at hf
    cases k with
    | halt => rfl
    | read j0 j1 =>
      simp only [GKind.loFwd, Bool.and_eq_true, decide_eq_true_eq] at hf
      simp only [h j0 hf.1, h j1 hf.2]
    | choice js f =>
      cases f with
      | true => rfl
      | false =>
        simp only [GKind.loFwd, List.all_eq_true, decide_eq_true_eq] at hf
        simp only [Bool.false_eq_true, ↓reduceIte, DGraph.minAt_eq]
        congr 1
        exact List.map_congr_left fun j hj => h j (hf j hj)

/-- One sweep of a graph where `loAtW` reads only nodes above: it keeps the size and the values
from `m` on, and below `m` each value is `loAtW` of the swept values. -/
theorem DGraph.loSweepW_fwd {G : DGraph} {w : Nat → Nat} (hf : G.loFwd = true) :
    ∀ m v ch, (G.loSweepW w m v ch).1.size = v.size ∧
      (∀ j, m ≤ j → (G.loSweepW w m v ch).1.getD j 0 = v.getD j 0) ∧
      ∀ j < m, j < v.size →
        (G.loSweepW w m v ch).1.getD j 0 = G.loAtW w (G.loSweepW w m v ch).1 j
  | 0, _, _ => ⟨rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, v, ch => by
    simp only [DGraph.loSweepW]
    generalize hx : G.loAtW w v m = x
    generalize (ch || _) = ch'
    obtain ⟨h1, h2, h3⟩ := DGraph.loSweepW_fwd hf m (v.setIfInBounds m x) ch'
    generalize G.loSweepW w m (v.setIfInBounds m x) ch' = r at h1 h2 h3
    have hset : ∀ j,
        (v.setIfInBounds m x).getD j 0 = if m = j ∧ m < v.size then x else v.getD j 0 := by
      intro j
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      by_cases hj : m = j
      · subst hj; by_cases hm : m < v.size <;> simp [hm]
      · simp [hj]
    simp only [Array.size_setIfInBounds] at h1 h3
    refine ⟨h1, fun j hj => ?_, fun j hj hjv => ?_⟩
    · rw [h2 j (by omega), hset j]
      simp only [show ¬(m = j ∧ m < v.size) by omega, ↓reduceIte]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact h3 j hj hjv
      · rw [h2 j (Nat.le_refl _), hset j]
        simp only [show j = j ∧ j < v.size from ⟨rfl, hjv⟩, ← hx]
        refine DGraph.loAtW_congr (G.loFwd_getD hf j) fun k hk => ?_
        rw [h2 k (by omega), hset k]
        simp only [show ¬(j = k ∧ j < v.size) by omega, ↓reduceIte]

/-- A sweep from values that `loAtW` keeps changes nothing. -/
theorem DGraph.loSweepW_fix {G : DGraph} {w : Nat → Nat} :
    ∀ m (v : Array Nat), (∀ j < m, j < v.size → v.getD j 0 = G.loAtW w v j) →
      G.loSweepW w m v false = (v, false)
  | 0, _, _ => rfl
  | m + 1, v, h => by
    simp only [DGraph.loSweepW]
    by_cases hm : m < v.size
    · have hx := h m (Nat.lt_succ_self m) hm
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hm] at hx
      simp only [Option.getD_some] at hx
      rw [← hx, Array.getElem?_eq_getElem hm, Array.setIfInBounds_def]
      simp only [hm, ↓reduceDIte, Array.set_getElem_self]
      simp only [bne_self_eq_false, Bool.or_self]
      exact DGraph.loSweepW_fix m v fun j hj hjv => h j (by omega) hjv
    · rw [Array.getElem?_eq_none (by omega), Array.setIfInBounds_eq_of_size_le (by omega)]
      exact DGraph.loSweepW_fix m v fun j hj hjv => h j (by omega) hjv

theorem DGraph.loIterS_fix {G : DGraph} {w : Nat → Nat} (v : Array Nat)
    (h : ∀ j < G.nodes.size, j < v.size → v.getD j 0 = G.loAtW w v j) :
    ∀ n, G.loIterS w n v = v
  | 0 => rfl
  | n + 1 => by simp only [DGraph.loIterS, DGraph.loSweepW_fix _ v h]

/-- Where `loAtW` reads only nodes above, `loIterW` (one sweep) is `loIterS`. -/
theorem DGraph.loIterW_eq_loIterS {G : DGraph} {w : Nat → Nat} (hf : G.loFwd = true) (n : Nat)
    (v : Array Nat) : G.loIterW w (n + 1) v = G.loIterS w (n + 1) v := by
  simp only [DGraph.loIterW, hf, show ((0 : Nat) != 1 && true) = true from rfl, ↓reduceIte,
    DGraph.loIterS]
  obtain ⟨h1, -, h3⟩ := DGraph.loSweepW_fwd hf G.nodes.size v false
  generalize G.loSweepW w G.nodes.size v false = r at h1 h3 ⊢
  obtain ⟨s, b⟩ := r
  cases b
  · rfl
  · exact (DGraph.loIterS_fix s (fun j hj hjs => h3 j hj (h1 ▸ hjs)) n).symm

theorem loInv_init (P : Program) (G : DGraph) : LoInv P G (Array.replicate G.nodes.size 0) := by
  refine ⟨by simp, fun j a c _ _ => ?_⟩
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> simp

/-! ## Tables and `dataBound` -/

/-- Every bound the table gives holds. -/
def BTable.Sound (P : Program) (tb : BTable) : Prop :=
  ∀ pc regs lo hi, tb.findC pc regs = some (lo, hi) → Brackets lo hi potD (hmass P ⟨pc, regs, []⟩)

theorem BTable.find_some {tb : BTable} {a : DConf} {lo hi : Nat}
    (h : tb.find a = some (lo, hi)) :
    ∃ i, tb.nodes[i]? = some a ∧ lo = tb.lo.getD i 0 ∧ hi = tb.hi.getD i potD := by
  unfold BTable.find at h
  simp only at h
  split at h
  · split at h
    · next he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨_, by simpa using he, h.1.symm, h.2.symm⟩
    · cases h
  · cases h

theorem mkTable_sound (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) :
    (mkTable P prm pc regs).Sound P := by
  intro pc' regs' lo hi h
  unfold mkTable at h
  simp only at h
  generalize bBuild P prm.cap prm.budget (DConf.ofConcrete prm.cap pc regs) = B at h
  obtain ⟨G, idx⟩ := B
  simp only at h
  split at h
  · next hG =>
    obtain ⟨i, hi', rfl, rfl⟩ := BTable.find_some h
    have hrel := DConf.ofConcrete_rel prm.cap pc' regs' []
    refine ⟨(loInv_iter hG _ _ (loInv_init P G) _).2 i _ _ hi' hrel, ?_⟩
    unfold DGraph.hiTab
    refine relHi_good hG ?_ i _ _ hi' hrel
    split
    · next hok =>
      exact fun j a c ha hac => mul_hmass_le fun n => hiInv_all hG hok n j a c ha hac
    · intro j a c _ _
      simpa using mul_hmass_le_self potD P c
  · obtain ⟨i, hi', -, -⟩ := BTable.find_some h
    simp at hi'

/-- **`dataBound` is sound**: `lo ≤ potD · h(pc, regs) ≤ hi`, where `h` is the halting mass from
`(pc, regs)` over fair-coin input. -/
theorem dataBound_sound (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) :
    Brackets (dataBound P prm pc regs).1 (dataBound P prm pc regs).2 potD
      (hmass P ⟨pc, regs, []⟩) := by
  unfold dataBound
  cases h : (mkTable P prm pc regs).findC pc regs with
  | none => exact .of_le_one (hmass_le_one P _)
  | some lh =>
    obtain ⟨lo, hi⟩ := lh
    exact mkTable_sound P prm pc regs pc regs lo hi h

/-- **The data-mode bound at a data prefix**: if the run of `p` gets to `(pc, regs)` with all
its data read, the halting words below `p` weigh between `2^{-|p|} · lo / potD` and
`2^{-|p|} · hi / potD`. -/
theorem tailOf_mem_dataBound {p : Word} {P : Program} {d : List Bool}
    (hd : decode p = some (P, d)) {j : Nat} {c : Config} (hj : run P j (P.start d) = .next c)
    (hc : c.input = []) (prm : DBParams) :
    Brackets (dataBound P prm c.pc c.regs).1 (dataBound P prm c.pc c.regs).2 potD
      (2 ^ p.length * tailOf Halts p) := by
  rw [tailOf_eq_hmass hd hj hc, ← mul_assoc, two_pow_length_mul_weight, one_mul]
  exact dataBound_sound P prm c.pc c.regs

end Chaitin.U2
