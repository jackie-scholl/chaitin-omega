module

public import Chaitin.U2.LowPotSound

/-!
# Soundness of the lower bound inside `=`

* `loInv_iterW`: the lower iteration with values at `%` (`DGraph.loIterW`) keeps
  `lo ≤ potD · hmass P` for any program `P` of which every node is a node of its graph, or a `%`
  node whose value bounds `potD · hmass P` there (`DGraph.WOk`);
* `eqQ_sound`: the graph of `B % %` is such a graph for `B (=r,x,t) %`, so `eqQ` bounds its mass;
* `potLoEq_sound`: the mass below a parser state is the mean of the mass below its children, and a
  child that finishes the instruction is bounded by `slTable` (`slTable_loSoundN`);
* `potLoE_sound`, `leafLo_sound`: the bound at an open leaf.
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

/-! ## The lower iteration with values at `%` -/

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

/-- Every node of `G` is a node of the graph of `P`, with a value `w i ≤ potD` if it is `%`, or a
`%` node whose value `w i` bounds `potD · hmass P` at every configuration it describes. -/
def DGraph.WOk (P : Program) (T : Nat) (G : DGraph) (w : Nat → Nat) : Prop :=
  ∀ i a, G.nodes[i]? = some a → ∃ k, G.kinds[i]? = some k ∧
    ((G.kindOk P T a k = true ∧ w i ≤ potD) ∨
      (k = .halt ∧ ∀ c, a.Rel c → (w i : ℝ≥0∞) ≤ potD * hmass P c))

private theorem minL_le' : ∀ {l : List Nat} {y : Nat}, y ∈ l → minL l ≤ y
  | [x], y, h => by simp at h; simp [minL, h]
  | x :: z :: l, y, h => by
    simp only [minL]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.min_le_left _ _
    · exact (Nat.min_le_right _ _).trans (minL_le' h)

private theorem natCast_half_le' (x : Nat) : ((x / 2 : Nat) : ℝ≥0∞) ≤ 2⁻¹ * x := by
  have h : 2 * (x / 2) ≤ x := Nat.mul_div_le x 2
  calc ((x / 2 : Nat) : ℝ≥0∞) = 2⁻¹ * (2 * (x / 2 : Nat)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 2⁻¹ * x := by gcongr; exact_mod_cast h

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
      refine (natCast_half_le' _).trans ?_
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
          exact_mod_cast minL_le' (List.mem_map_of_mem hj')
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

theorem loInv_iterW {P : Program} {T : Nat} {G : DGraph} {w : Nat → Nat} (hW : G.WOk P T w) :
    ∀ n v, LoInv P G v → LoInv P G (G.loIterW w n v)
  | 0, _, h => h
  | n + 1, v, h => by
    have hs := loInv_sweepW hW G.nodes.size v false h
    simp only [DGraph.loIterW]
    generalize G.loSweepW w G.nodes.size v false = r at hs ⊢
    obtain ⟨v', b⟩ := r
    cases b
    · exact hs
    · exact loInv_iterW hW n v' hs

/-! ## The graph of `B % %` for `B (=r,x,t) %` -/

theorem bstep_congr {P P' : Program} {T : Nat} {a : DConf} (h1 : P.body[a.pc]? = P'.body[a.pc]?)
    (h2 : P.body.size = P'.body.size) : bstep P T a = bstep P' T a := by
  simp only [bstep, dsucc, h1, h2]

theorem progQ2_toList (B : List Instr) :
    (progQ2 B).body.toList = B.reverse ++ [.halt, .halt] := by
  simp [progQ2]

theorem progQN_cons_toList (i : Instr) (B : List Instr) (n : Nat) :
    (progQN (i :: B) n).body.toList = B.reverse ++ [i, .halt] := by
  simp [progQN]

/-- `B % %` and `B i %` differ only at the label `|B|`. -/
theorem progQ2_getElem? {B : List Instr} {pc : Nat} (h : pc ≠ B.length) (i : Instr) (n : Nat) :
    (progQ2 B).body[pc]? = (progQN (i :: B) n).body[pc]? := by
  rw [← Array.getElem?_toList, ← Array.getElem?_toList, progQ2_toList, progQN_cons_toList]
  rcases Nat.lt_or_ge pc B.length with hlt | hge
  · rw [List.getElem?_append_left (by simpa using hlt),
      List.getElem?_append_left (by simpa using hlt)]
  · rw [List.getElem?_append_right (by simpa using hge),
      List.getElem?_append_right (by simpa using hge), List.length_reverse,
      show pc - B.length = (pc - B.length - 1) + 1 by omega]
    simp

theorem progQ2_size (B : List Instr) (i : Instr) (n : Nat) :
    (progQ2 B).body.size = (progQN (i :: B) n).body.size := by
  simp [progQ2, progQN]

/-- **At a node that passes, `B (=r,x,t) %` halts**: from the `=`, both ways lead to the last
`%`. -/
theorem hmass_eqPass {B : List Instr} {r : Nat} {x : Arg} {t n : Nat} {a : DConf} {c : Config}
    (hpc : a.pc = B.length) (hp : eqPass B.length r x t a = true) (hac : a.Rel c) :
    hmass (progQN (.eq r x t :: B) n) c = 1 := by
  set P := progQN (.eq r x t :: B) n with hP
  have hget : ∀ k, P.body[k]? = (B.reverse ++ [.eq r x t, .halt])[k]? := fun k => by
    rw [← Array.getElem?_toList, hP, progQN_cons_toList]
  have hb : P.body[c.pc]? = some (.eq r x t) := by
    rw [hget, hac.pc, hpc, List.getElem?_append_right (by simp)]
    simp
  have hlast : P.body[B.length + 1]? = some .halt := by
    rw [hget, List.getElem?_append_right (by simp)]
    simp
  have hsize : P.body.size = B.length + 2 := by simp [hP, progQN]
  simp only [eqPass, hpc, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at hp
  have hA := hac.regs r
  have hX := hac.val x
  have hT := hac.regs t
  rcases hmassOf_det (stepOf_halts P) hb (by simp) (by simp) with ⟨hf, -⟩ | ⟨c', hs, hm⟩
  · exfalso
    simp only [step, hb, exec] at hf
    split_ifs at hf with he hl
    rcases hp with hp | hp
    · have : (a.get r).canEq (a.val x) = true :=
        DVal.canEq_of hA (by have : c.get r = c.val x := he; rw [this]; exact hX)
      simp [hp] at this
    · rw [hp] at hT
      simp only [DVal.Rel] at hT
      have : c.get t = B.length + 1 := hT
      exact hl (by rw [hsize]; simp only [Config.get] at this ⊢; omega)
  · have hpc' : c'.pc = B.length + 1 := by
      simp only [step, hb, exec] at hs
      split_ifs at hs with he hl
      · cases hs
        rcases hp with hp | hp
        · have : (a.get r).canEq (a.val x) = true :=
            DVal.canEq_of hA (by have : c.get r = c.val x := he; rw [this]; exact hX)
          simp [hp] at this
        · rw [hp] at hT
          simp only [DVal.Rel] at hT
          simpa [Config.get] using hT
      · cases hs
        simp [Config.adv, hac.pc, hpc]
    unfold hmass
    rw [hm]
    exact hmassOf_halt (stepOf_halts P) (by rw [hpc']; exact hlast)

theorem eqW_le (G : DGraph) (len r : Nat) (x : Arg) (t k : Nat) : eqW G len r x t k ≤ potD := by
  unfold eqW
  split
  · split <;> simp
  · simp

/-- The graph of `B % %` is a graph of `B (=r,x,t) %` with the values `eqW` at `%`. -/
theorem eqGraph_wok {prm : DBParams} {B : List Instr} {G : DGraph} (h : eqGraph prm B = some G)
    (r : Nat) (x : Arg) (t : Nat) :
    G.WOk (progQN (.eq r x t :: B) (regsNeeded B)) prm.cap (eqW G B.length r x t) := by
  unfold eqGraph at h
  simp only at h
  split at h
  · split at h
    · next hG =>
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hG
      intro i a ha
      obtain ⟨k, hk, hko⟩ := DGraph.ok_at hG.2 ha
      refine ⟨k, hk, ?_⟩
      by_cases hpc : a.pc = B.length
      · have hb : (progQ2 B).body[a.pc]? = some .halt := by
          rw [← Array.getElem?_toList, progQ2_toList, hpc, List.getElem?_append_right (by simp)]
          simp
        have hbs : bstep (progQ2 B) prm.cap a = .halt := by simp [bstep, hb]
        unfold DGraph.kindOk at hko
        rw [hbs] at hko
        cases k <;> simp only [Bool.false_eq_true] at hko
        refine .inr ⟨rfl, fun c hac => ?_⟩
        unfold eqW
        rw [ha]
        simp only
        split
        · next hp => rw [hmass_eqPass hpc hp hac]; simp
        · simp
      · have hbs := bstep_congr (T := prm.cap) (a := a)
          (progQ2_getElem? hpc (.eq r x t) (regsNeeded B))
          (progQ2_size B (.eq r x t) (regsNeeded B))
        refine .inl ⟨?_, eqW_le _ _ _ _ _ _⟩
        unfold DGraph.kindOk at hko ⊢
        rwa [← hbs]
    · cases h
  · cases h

theorem eqGraph_check {prm : DBParams} {B : List Instr} {G : DGraph} (h : eqGraph prm B = some G) :
    ∀ i ∈ B, i.regsBelow (regsNeeded B) = true ∧ i ≠ .halt := by
  unfold eqGraph at h
  simp only at h
  split at h
  · next hc =>
    intro i hi
    have := List.all_eq_true.mp hc i hi
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    exact ⟨this.1, this.2⟩
  · cases h

/-- **`eqQ` is sound**: with the graph of `B`, it bounds `potD` times the halting mass of
`B i %` with the registers of `B`. -/
theorem eqQ_qsound (prm : DBParams) (B : List Instr) (i : Instr) :
    QSound (i :: B) (regsNeeded B) (eqQ prm (eqGraph prm B) (i :: B)) := by
  cases i with
  | eq r x t =>
    cases hg : eqGraph prm B with
    | none => exact ⟨by simp [eqQ], .inl rfl⟩
    | some G =>
      have hchk := eqGraph_check hg
      refine ⟨?_, .inr fun j hj => ?_⟩
      · have h0 : G.nodes[0]? = some (DConf.ofConcrete prm.cap 0
            (Array.replicate (progQ2 B).nregs 0)) := by
          unfold eqGraph at hg
          simp only at hg
          split at hg
          · split at hg
            · next hG =>
              cases hg
              simp only [Bool.and_eq_true, beq_iff_eq] at hG
              exact hG.1
            · cases hg
          · cases hg
        have hI := loInv_iterW (eqGraph_wok hg r x t) prm.loRounds _ (loInv_init _ G)
        simp only [eqQ]
        exact hI.2 0 _ _ h0 (DConf.ofConcrete_rel prm.cap 0 _ [])
      · rcases List.mem_cons.mp hj with rfl | hj
        · exact ⟨rfl, by simp⟩
        · exact ⟨Instr.writesBelow_of_regsBelow (hchk j hj).1, (hchk j hj).2⟩
  | set _ _ | add _ _ | read _ | halt => exact ⟨by simp [eqQ], .inl rfl⟩

/-! ## The completions -/

theorem close_done {s t : PState} (h : s.close = some t) : ∃ i, t.done = i :: s.done := by
  unfold PState.close at h
  split at h
  · next op args tok _ =>
    dsimp only at h
    cases ha : finishTok s.nregs tok with
    | none => simp [ha] at h
    | some x =>
      obtain ⟨a, n⟩ := x
      rw [ha] at h
      cases hb : op.build (args ++ [a]) with
      | none => simp [hb] at h
      | some i =>
        simp only [Option.bind_eq_bind, Option.bind_some, hb, Option.some.injEq] at h
        subst h
        exact ⟨i, rfl⟩
  · cases h

/-- A child with the same finished code is still open text. -/
theorem feed_same_done {s t : PState} {c : Code} (h : feed s c = some t) (hd : t.done = s.done) :
    ∀ bits, t.mode ≠ .data bits := by
  intro bits hb
  have hne : ∀ l : List Instr, ∀ i, i :: l ≠ l := fun l i he => by
    have := congrArg List.length he
    simp at this
  rcases feed_cases h with ⟨-, h⟩ | ⟨op, args, tok, -, ⟨s1, h1, h2⟩ | ⟨-, hk⟩⟩
  · rcases PState.start_cases h with rfl | ⟨op, rfl⟩
    · exact hne _ _ hd
    · simp at hb
  · obtain ⟨i, hi⟩ := close_done h1
    rcases PState.start_cases h2 with rfl | ⟨op, rfl⟩
    · simp only [hi] at hd
      have := congrArg List.length hd
      simp at this
      omega
    · simp at hb
  · exact feed_ops_mode hk bits hb

theorem start_closer {s t : PState} {c : Code} (h : s.start c = some t) : c.val ∈ closers := by
  unfold PState.start at h
  split at h
  · next h13 => simp [closers, h13]
  · cases ho : opOf c with
    | none => simp [ho] at h
    | some op =>
      unfold opOf at ho
      split at ho <;> simp_all [closers]

/-- A symbol of `closers` finishes the instruction in progress. -/
theorem feed_closer {s : PState} {op : Op} {args : List Arg} {tok : Tok}
    (hm : s.mode = .ops op args tok) {c : Code} (hc : c.val ∈ closers) :
    feed s c = s.close.bind (·.start c) := by
  simp only [closers, List.mem_cons, List.not_mem_nil, or_false] at hc
  have h1 : ¬ c.val < 8 := by omega
  have h2 : ¬ (c.val = 14 ∨ c.val = 15) := by omega
  have h3 : ¬ c.val = 9 := by omega
  unfold feed
  rw [hm]
  simp only [h1, h2, h3, ite_false]
  rfl

/-- Any other symbol keeps the finished code. -/
theorem feed_not_closer {s t : PState} {c : Code} (h : feed s c = some t)
    (hc : c.val ∉ closers) : t.done = s.done := by
  rcases feed_cases h with ⟨-, h⟩ | ⟨_, _, _, -, ⟨s1, -, h2⟩ | ⟨hd, -⟩⟩
  · exact absurd (start_closer h) hc
  · exact absurd (start_closer h2) hc
  · exact hd

theorem cast_div_sixteen (x : Nat) : 16 * ((x / 16 : Nat) : ℝ≥0∞) ≤ x := by
  have h : 16 * (x / 16) ≤ x := Nat.mul_div_le x 16
  exact_mod_cast h

theorem weight_mul_div_potD_le {p : Word} {V : Nat}
    (h : weight p * (V : ℝ≥0∞) ≤ tailOf Halts p * (potD * potD)) :
    weight p * ((V / potD : Nat) : ℝ≥0∞) ≤ tailOf Halts p * potD := by
  have hD0 : (potD : ℝ≥0∞) ≠ 0 := by simp [potD]
  have hDt : (potD : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine (ENNReal.mul_le_mul_iff_left hD0 hDt).mp ?_
  calc weight p * ((V / potD : Nat) : ℝ≥0∞) * potD
      = weight p * ((V / potD * potD : Nat) : ℝ≥0∞) := by push_cast; ring
    _ ≤ weight p * (V : ℝ≥0∞) := by
        have h := Nat.div_mul_le_self V potD
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) bot_le
    _ ≤ tailOf Halts p * (potD * potD) := h
    _ = _ := by ring

/-- **The lower bound over the completions is sound**, for a table `F` that bounds the
straight-line mass for every finished code and lower bound (`slTable_loSoundN`) and `qf` sound for
every instruction after `B` with `n` registers. -/
theorem potLoEq_sound {F : Array Nat} (hF : ∀ {B n q}, QSound B n q → LoSoundN B n q F)
    {qf : List Instr → Nat} {B : List Instr} {n : Nat}
    (hq : ∀ i, QSound (i :: B) n (qf (i :: B))) :
    ∀ d p s, OpenText p s → s.done = B → n ≤ s.nregs →
      weight p * (potLoEq F qf d s : ℝ≥0∞) ≤ tailOf Halts p * potD
  | 0, p, s, _, _, _ => by simp [potLoEq]
  | d + 1, p, s, ho, hB, hn => by
    rw [potLoEq]
    split
    · simp
    simp only
    refine le_tailOf_mul_of_codes _ (tailOf_eq_codes ho) (fun c => ?_)
      (by rw [sumCodes, ← cast_foldr]; exact cast_div_sixteen _)
    have hpc := ho.parse_code c
    split
    · next hc =>
      cases hcl : s.close with
      | none => simp
      | some s0 =>
        simp only
        cases hst : s0.start c with
        | none => simp
        | some s' =>
          simp only
          split
          · simp
          simp only [Thunk.get]
          obtain ⟨i, hi⟩ := close_done hcl
          have hf : feed s c = some s' := by
            obtain ⟨op, args, tok, hm⟩ : ∃ op args tok, s.mode = .ops op args tok := by
              unfold PState.close at hcl
              split at hcl
              · exact ⟨_, _, _, by assumption⟩
              · cases hcl
            rw [feed_closer hm hc, hcl]
            exact hst
          rw [hf] at hpc
          have hpc' : parse (p ++ c.toBits) = some ⟨s', 0, 0⟩ := by simpa using hpc
          rw [hi, hB]
          have hn0 : n ≤ s0.nregs := le_trans hn (close_ext hcl).2
          refine weight_mul_div_potD_le ?_
          rcases PState.start_cases hst with rfl | ⟨op, rfl⟩
          · exact slChild_data (hq i) hpc' hf rfl ⟨[.halt], by simp [hi, hB], by simp [Instr.isEq]⟩
              hn0
          · exact hF (hq i) _ _ ⟨hpc', by simp⟩ ⟨[], by simp [hi, hB]⟩ hn0
    · next hc =>
      split
      · simp
      cases hf : feed s c with
      | none => simp
      | some s' =>
        rw [hf] at hpc
        have hpc' : parse (p ++ c.toBits) = some ⟨s', 0, 0⟩ := by simpa using hpc
        have hn' : n ≤ s'.nregs := le_trans hn (feed_ext hf).2
        have hd := feed_not_closer hf hc
        exact potLoEq_sound hF hq d _ s' ⟨hpc', feed_same_done hf hd⟩ (hd.trans hB) hn'

/-! ## At an open leaf -/

/-- **The bound at open text is sound**, with `g` the graph of `s.done` and `qOf` of `s.done`. -/
theorem potLoE_sound {F : Array Nat} (hF : ∀ {B n q}, QSound B n q → LoSoundN B n q F)
    (prm : DBParams) (d : Nat) {g : Thunk (Option DGraph)} {p : Word} {s : PState}
    (ho : OpenText p s) (hg : g.get = eqGraph prm s.done) :
    weight p * potLoE F prm d g s (qOf prm s.done) ≤ tailOf Halts p * potD := by
  unfold potLoE
  split
  · split
    · next hn =>
      refine potLoEq_sound hF (fun i => ?_) _ p s ho rfl hn
      simp only [hg]
      exact eqQ_qsound prm s.done i
    · simp
  · exact tailOf_ge_potLoWith (fun B => hF (qOf_qsound prm B)) ho

theorem leafLo_sound {F : Array Nat} (hF : ∀ {B n q}, QSound B n q → LoSoundN B n q F)
    (e : EqLook) (prm : DBParams) (E n hi : Nat) {g : Thunk (Option DGraph)} {p : Word}
    {s : PState} (ho : OpenText p s) (hg : g.get = eqGraph prm s.done) :
    weight p * e.leafLo F prm E n hi g s (qOf prm s.done) ≤ tailOf Halts p * potD := by
  unfold EqLook.leafLo
  split
  · exact potLoE_sound hF prm e.depth ho hg
  · exact tailOf_ge_potLoWith (fun B => hF (qOf_qsound prm B)) ho

end Chaitin.U2
