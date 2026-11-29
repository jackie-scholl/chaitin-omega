import Chaitin.U2.DataBound
import Chaitin.U2.HaltMass

/-!
# Soundness of the data-mode bounds

The bounds are on the halting mass `hmass` (`Chaitin.U2.HaltMass`). At a choice node the mass
is that of the concrete successor, which `dsucc` covers (`bstep_choice`).

* `loInv_iter`: each in-place update of `DGraph.loIter` keeps `lo ≤ potD · hmass`, because
  `hmass` satisfies the equations the update rounds down;
* `hiInv_all`: a table that passes `DGraph.hiOk` bounds `potD · hmassN P n` for every `n`, by
  induction on `n`, and so `potD · hmass` (`mul_hmass_le`);
* `dataBound_sound` and `mkTable_sound`.
-/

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
      | none => cases i <;> simp_all [dsucc]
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
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hG
  obtain ⟨hsz, hall⟩ := hG
  have hi : i < G.nodes.size := by
    rcases Nat.lt_or_ge i G.nodes.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at ha
  have := hall i hi
  rw [ha] at this
  cases hk : G.kinds[i]? with
  | none => rw [hk] at this; cases this
  | some k => rw [hk] at this; exact ⟨k, rfl, this⟩

theorem DGraph.edgeOk_cases {G : DGraph} {b : DConf} {j : Nat} (h : G.edgeOk b j = true) :
    G.nodes.size ≤ j ∨ G.nodes[j]? = some b := by
  unfold DGraph.edgeOk at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h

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

theorem minL_le : ∀ {l : List Nat} {y : Nat}, y ∈ l → minL l ≤ y
  | [x], y, h => by simp at h; simp [minL, h]
  | x :: z :: l, y, h => by
    simp only [minL]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.min_le_left _ _
    · exact (Nat.min_le_right _ _).trans (minL_le h)

theorem le_maxL : ∀ {l : List Nat} {y : Nat}, y ∈ l → y ≤ maxL l
  | x :: l, y, h => by
    simp only [maxL]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (le_maxL h).trans (Nat.le_max_right _ _)

theorem getD_of_size_le {v : Array Nat} {j d : Nat} (h : v.size ≤ j) : v.getD j d = d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

theorem two_inv_mul_le {x y : ℝ≥0∞} (h : x ≤ 2 * y) : 2⁻¹ * x ≤ y := by
  calc 2⁻¹ * x ≤ 2⁻¹ * (2 * y) := by gcongr
    _ = y := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

theorem natCast_half_le (x : Nat) : ((x / 2 : Nat) : ℝ≥0∞) ≤ 2⁻¹ * x := by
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
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have := h.2 i hi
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
    obtain ⟨k, hk, hko⟩ := G.ok_at hG ha
    have hc := hchk j hj
    rw [hk] at hc
    have hS := stepOf_run P n
    unfold DGraph.kindOk at hko
    cases hbs : bstep P T a with
    | halt =>
      rw [hbs] at hko
      cases k <;> simp at hko
      simp only at hc
      rw [hmassN, hmassOf_halt hS (hac.pc ▸ bstep_halt hbs), mul_one]
      exact_mod_cast hc
    | read a0 a1 =>
      rw [hbs] at hko
      cases k with
      | read j0 j1 =>
        simp only [Bool.and_eq_true] at hko
        simp only at hc
        obtain ⟨r, hr, rfl, rfl⟩ := bstep_read hbs
        rw [hmassN, hmassOf_read hS (hac.pc ▸ hr)]
        have h0 := hi_succ hsz ih hko.1 (bstep_read_rel hac r 0)
        have h1 := hi_succ hsz ih hko.2 (bstep_read_rel hac r 1)
        rw [mul_left_comm, mul_add]
        refine two_inv_mul_le ((add_le_add h0 h1).trans ?_)
        exact_mod_cast hc
      | _ => simp at hko
    | choice L f =>
      rw [hbs] at hko
      cases k with
      | choice js f' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hko
        simp only at hc
        rcases bstep_choice hS hac hbs with ⟨-, hm⟩ | ⟨c', a', ha', hr', hm⟩
        · rw [hmassN, hm]; simp
        · obtain ⟨j', hj', he⟩ := G.edgesOk_mem hko.2 ha'
          rw [hmassN, hm]
          refine (hi_succ hsz ih he hr').trans ?_
          exact_mod_cast hc j' hj'
      | _ => simp at hko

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

theorem loAt_le {P : Program} {T : Nat} {G : DGraph} (hG : G.ok P T = true) {v : Array Nat}
    (hI : LoInv P G v) {i : Nat} {a : DConf} (ha : G.nodes[i]? = some a) {c : Config}
    (hac : a.Rel c) : (G.loAt v i : ℝ≥0∞) ≤ potD * hmass P c := by
  obtain ⟨k, hk, hko⟩ := G.ok_at hG ha
  have hS := stepOf_halts P
  unfold DGraph.loAt
  rw [hk]
  unfold DGraph.kindOk at hko
  cases hbs : bstep P T a with
  | halt =>
    rw [hbs] at hko
    cases k <;> simp at hko
    simp only
    rw [hmass, hmassOf_halt hS (hac.pc ▸ bstep_halt hbs), mul_one]
  | read a0 a1 =>
    rw [hbs] at hko
    cases k with
    | read j0 j1 =>
      simp only [Bool.and_eq_true] at hko
      simp only
      obtain ⟨r, hr, rfl, rfl⟩ := bstep_read hbs
      rw [hmass, hmassOf_read hS (hac.pc ▸ hr)]
      have h0 := lo_succ hI hko.1 (bstep_read_rel hac r 0)
      have h1 := lo_succ hI hko.2 (bstep_read_rel hac r 1)
      refine (natCast_half_le _).trans ?_
      rw [mul_left_comm, mul_add]
      gcongr
      push_cast
      exact add_le_add h0 h1
    | _ => simp at hko
  | choice L f =>
    rw [hbs] at hko
    cases k with
    | choice js f' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hko
      obtain ⟨rfl, hko⟩ := hko
      simp only
      split
      · simp
      · next hf =>
        rcases bstep_choice hS hac hbs with ⟨hf', -⟩ | ⟨c', a', ha', hr', hm⟩
        · exact absurd hf' hf
        · obtain ⟨j', hj', he⟩ := G.edgesOk_mem hko ha'
          rw [hmass, hm]
          refine le_trans ?_ (lo_succ hI he hr')
          exact_mod_cast minL_le (List.mem_map_of_mem hj')
    | _ => simp at hko

theorem loInv_set {P : Program} {T : Nat} {G : DGraph} (hG : G.ok P T = true) {v : Array Nat}
    (hI : LoInv P G v) (i : Nat) : LoInv P G (v.setIfInBounds i (G.loAt v i)) := by
  refine ⟨by simpa using hI.1, fun j a c ha hac => ?_⟩
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hij : i = j
  · subst hij
    by_cases hlt : i < v.size
    · simpa [hlt] using loAt_le hG hI ha hac
    · simp [hlt]
  · simpa [hij, Array.getD_eq_getD_getElem?] using hI.2 j a c ha hac

theorem loInv_sweep {P : Program} {T : Nat} {G : DGraph} (hG : G.ok P T = true) :
    ∀ n v, LoInv P G v → LoInv P G (G.loSweep n v)
  | 0, _, h => h
  | n + 1, _, h => loInv_sweep hG n _ (loInv_set hG h n)

theorem loInv_iter {P : Program} {T : Nat} {G : DGraph} (hG : G.ok P T = true) :
    ∀ n v, LoInv P G v → LoInv P G (G.loIter n v)
  | 0, _, h => h
  | n + 1, v, h => by
    simp only [DGraph.loIter]
    split
    · exact h
    · exact loInv_iter hG n _ (loInv_sweep hG _ v h)

theorem loInv_init (P : Program) (G : DGraph) : LoInv P G (Array.replicate G.nodes.size 0) := by
  refine ⟨by simp, fun j a c _ _ => ?_⟩
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> simp

/-! ## Tables and `dataBound` -/

/-- Every bound the table gives holds. -/
def BTable.Sound (P : Program) (tb : BTable) : Prop :=
  ∀ pc regs lo hi, tb.findC pc regs = some (lo, hi) →
    (lo : ℝ≥0∞) ≤ potD * hmass P ⟨pc, regs, []⟩ ∧ (potD : ℝ≥0∞) * hmass P ⟨pc, regs, []⟩ ≤ hi

theorem BTable.find_some {tb : BTable} {a : DConf} {lo hi : Nat}
    (h : tb.find a = some (lo, hi)) :
    ∃ i, tb.nodes[i]? = some a ∧ lo = tb.lo.getD i 0 ∧ hi = tb.hi.getD i potD := by
  unfold BTable.find at h
  split at h
  · next i _ =>
    split at h
    · next he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨i, by simpa using he, h.1.symm, h.2.symm⟩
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
    refine ⟨(loInv_iter hG _ _ (loInv_init P G)).2 i _ _ hi' hrel, ?_⟩
    simp only
    split
    · next hok =>
      exact mul_hmass_le fun n => hiInv_all hG hok n i _ _ hi' hrel
    · calc (potD : ℝ≥0∞) * hmass P ⟨pc', regs', []⟩ ≤ potD * 1 := by
            gcongr; exact hmass_le_one P _
        _ = ((#[] : Array Nat).getD i potD : Nat) := by simp
  · obtain ⟨i, hi', -, -⟩ := BTable.find_some h
    simp at hi'

/-- **`dataBound` is sound**: `lo ≤ potD · h(pc, regs) ≤ hi`, where `h` is the halting mass from
`(pc, regs)` over fair-coin input. -/
theorem dataBound_sound (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) :
    ((dataBound P prm pc regs).1 : ℝ≥0∞) ≤ potD * hmass P ⟨pc, regs, []⟩ ∧
      (potD : ℝ≥0∞) * hmass P ⟨pc, regs, []⟩ ≤ (dataBound P prm pc regs).2 := by
  unfold dataBound
  cases h : (mkTable P prm pc regs).findC pc regs with
  | none =>
    simp only [Option.getD_none]
    refine ⟨by simp, ?_⟩
    calc (potD : ℝ≥0∞) * hmass P ⟨pc, regs, []⟩ ≤ potD * 1 := by
          gcongr; exact hmass_le_one P _
      _ = _ := by simp
  | some lh =>
    obtain ⟨lo, hi⟩ := lh
    exact mkTable_sound P prm pc regs pc regs lo hi h

/-- **The data-mode bound at a data prefix**: if the run of `p` gets to `(pc, regs)` with all
its data read, the halting words below `p` weigh between `2^{-|p|} · lo / potD` and
`2^{-|p|} · hi / potD`. -/
theorem tailOf_mem_dataBound {p : Word} {P : Program} {d : List Bool}
    (hd : decode p = some (P, d)) {j : Nat} {c : Config} (hj : run P j (P.start d) = .next c)
    (hc : c.input = []) (prm : DBParams) :
    weight p * (dataBound P prm c.pc c.regs).1 ≤ tailOf Halts p * potD ∧
      tailOf Halts p * potD ≤ weight p * (dataBound P prm c.pc c.regs).2 := by
  rw [tailOf_eq_hmass hd hj hc]
  have hm : hmass P c = hmass P ⟨c.pc, c.regs, []⟩ := rfl
  obtain ⟨h1, h2⟩ := dataBound_sound P prm c.pc c.regs
  rw [hm, mul_assoc, mul_comm (hmass P _)]
  exact ⟨by gcongr, by gcongr⟩

end Chaitin.U2
