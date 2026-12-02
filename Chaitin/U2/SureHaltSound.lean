module

public import Chaitin.U2.SureHalt
public import Chaitin.U2.BestSound

/-!
# Soundness of `sureCheck` and `chargerSure`

Let `M` be the largest chance of never halting from a configuration that a node of the graph
describes (`DGraph.stuck`). A node of rank `k` in the attractor of `%` has the chance at most
`M · (1 − 2^{-k})`: `%` has `0`; a read averages a successor of lower rank with one of chance at
most `M`; a choice that cannot fail follows its concrete successor, of lower rank
(`sureInv_round`). If every node is in the attractor, `M ≤ M · r` with `r < 1`, so `M = 0`
(`DGraph.stuck_eq_zero`) and the run halts with probability `1` (`sureCheck_sound`).

`u2KitSure` is `u2Kit` with `chargerSure`, so `Ω_U2_bounds_with` covers it
(`Ω_U2_bounds_sure`), and its job values with sharing among siblings too
(`Ω_U2_bounds_jobs_sure`), since `chargerSure` builds its tables as `chargerTable` does.
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

/-! ## Probability 1 -/

/-- The largest chance of never halting from a configuration that a node of `G` describes. -/
noncomputable def DGraph.stuck (P : Program) (G : DGraph) : ℝ≥0∞ :=
  ⨆ (j : Nat) (a : DConf) (_ : G.nodes[j]? = some a) (c : Config) (_ : a.Rel c), (1 - hmass P c)

theorem DGraph.le_stuck {P : Program} {G : DGraph} {j : Nat} {a : DConf} {c : Config}
    (ha : G.nodes[j]? = some a) (hc : a.Rel c) : 1 - hmass P c ≤ G.stuck P :=
  le_iSup_of_le j <| le_iSup_of_le a <| le_iSup_of_le ha <| le_iSup_of_le c <|
    le_iSup_of_le hc le_rfl

theorem DGraph.stuck_le_one (P : Program) (G : DGraph) : G.stuck P ≤ 1 :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => tsub_le_self

/-- At a read, the chance of never halting is the mean of that after each bit. -/
theorem one_sub_hmass_read {P : Program} {c : Config} {r : Nat}
    (hb : P.body[c.pc]? = some (.read r)) :
    1 - hmass P c ≤ 2⁻¹ * ((1 - hmass P (c.put r 0).adv) + (1 - hmass P (c.put r 1).adv)) := by
  have h : hmass P c = 2⁻¹ * (hmass P (c.put r 0).adv + hmass P (c.put r 1).adv) :=
    hmassOf_read (stepOf_halts P) hb
  have e0 := tsub_add_cancel_of_le (hmass_le_one P (c.put r 0).adv)
  have e1 := tsub_add_cancel_of_le (hmass_le_one P (c.put r 1).adv)
  rw [tsub_le_iff_right, h, ← mul_add, add_add_add_comm, e0, e1, one_add_one_eq_two,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

theorem le_inv_two_mul_add_one {r : ℝ≥0∞} (hr : r ≤ 1) : r ≤ 2⁻¹ * (r + 1) :=
  calc r = 2⁻¹ * (r + r) := by
        rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_mul]
    _ ≤ 2⁻¹ * (r + 1) := by gcongr

theorem inv_two_mul_add_one_lt {r : ℝ≥0∞} (hr : r < 1) : 2⁻¹ * (r + 1) < 1 :=
  calc 2⁻¹ * (r + 1) < 2⁻¹ * (1 + 1) :=
        ENNReal.mul_lt_mul_right (by simp : (2⁻¹ : ℝ≥0∞) ≠ 0) (by simp : (2⁻¹ : ℝ≥0∞) ≠ ⊤)
          (ENNReal.add_lt_add_right ENNReal.one_ne_top hr)
    _ = 1 := by
        rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Every node in `w` has a chance of never halting of at most `G.stuck P · r`. -/
def SureInv (P : Program) (G : DGraph) (w : Array Bool) (r : ℝ≥0∞) : Prop :=
  ∀ j a c, w.getD j false = true → G.nodes[j]? = some a → a.Rel c → 1 - hmass P c ≤ G.stuck P * r

theorem sureInv_init (P : Program) (G : DGraph) (n : Nat) :
    SureInv P G (Array.replicate n false) 0 := by
  intro j a c hw
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at hw
  split at hw <;> simp at hw

theorem DGraph.nodes_lt {G : DGraph} {j : Nat} {a : DConf} (ha : G.nodes[j]? = some a) :
    j < G.nodes.size := by
  rcases Nat.lt_or_ge j G.nodes.size with h | h
  · exact h
  · simp [Array.getElem?_eq_none h] at ha

theorem DGraph.edgeOk_lt {G : DGraph} {b : DConf} {j : Nat} (h : G.edgeOk b j = true)
    (hj : j < G.nodes.size) : G.nodes[j]? = some b :=
  (G.edgeOk_cases h).resolve_left (by omega)

theorem sureInv_round {P : Program} {T : Nat} {G : DGraph} (hG : G.ok P T = true)
    {w : Array Bool} {r : ℝ≥0∞} (hI : SureInv P G w r) (hr : r ≤ 1) :
    SureInv P G (G.sureRound w) (2⁻¹ * (r + 1)) := by
  intro j a c hw ha hac
  have hj := DGraph.nodes_lt ha
  have hw' : (w.getD j false || G.sureStep w j) = true := by
    simpa [DGraph.sureRound, Array.getD_eq_getD_getElem?, hj] using hw
  have hM : G.stuck P * r ≤ G.stuck P * (2⁻¹ * (r + 1)) := by
    gcongr
    exact le_inv_two_mul_add_one hr
  rcases Bool.or_eq_true_iff.mp hw' with h | h
  · exact (hI j a c h ha hac).trans hM
  unfold DGraph.sureStep at h
  rcases G.node_cases hG ha with ⟨hk, hb⟩ | ⟨j0, j1, r', hk, hr', he0, he1⟩ |
      ⟨js, f, L, hk, hbs, hes⟩ <;> rw [hk] at h
  · rw [hmass, hmassOf_halt (stepOf_halts P) (hac.pc ▸ hb)]
    simp
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨h0, h1⟩, hw01⟩ := h
    have n0 := DGraph.edgeOk_lt he0 h0
    have n1 := DGraph.edgeOk_lt he1 h1
    have rel0 := bstep_read_rel hac r' 0
    have rel1 := bstep_read_rel hac r' 1
    have b0 := DGraph.le_stuck (P := P) n0 rel0
    have b1 := DGraph.le_stuck (P := P) n1 rel1
    refine (one_sub_hmass_read (hac.pc ▸ hr')).trans ?_
    rcases hw01 with hw0 | hw1
    · have := hI j0 _ _ hw0 n0 rel0
      calc _ ≤ 2⁻¹ * (G.stuck P * r + G.stuck P) := by gcongr
        _ = G.stuck P * (2⁻¹ * (r + 1)) := by ring
    · have := hI j1 _ _ hw1 n1 rel1
      calc _ ≤ 2⁻¹ * (G.stuck P + G.stuck P * r) := by gcongr
        _ = G.stuck P * (2⁻¹ * (r + 1)) := by ring
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨hf, hall⟩ := h
    rcases bstep_choice (stepOf_halts P) hac hbs with ⟨hf', -⟩ | ⟨c', a', ha', hr', hm⟩
    · rw [hf] at hf'
      cases hf'
    · obtain ⟨j', hj', he⟩ := G.edgesOk_mem hes ha'
      obtain ⟨hlt, hwj⟩ := hall j' hj'
      have hm' : hmass P c = hmass P c' := hm
      rw [hm']
      exact (hI j' a' c' hwj (DGraph.edgeOk_lt he hlt) hr').trans hM

theorem sureInv_iter {P : Program} {T : Nat} {G : DGraph} (hG : G.ok P T = true) :
    ∀ (n : Nat) (w : Array Bool) (r : ℝ≥0∞), SureInv P G w r → r < 1 →
      ∃ r', r' < 1 ∧ SureInv P G (G.sureIter n w) r'
  | 0, _, r, h, hr => ⟨r, hr, h⟩
  | n + 1, w, r, h, hr => by
    simp only [DGraph.sureIter]
    split
    · exact ⟨r, hr, h⟩
    · exact sureInv_iter hG n _ _ (sureInv_round hG h hr.le) (inv_two_mul_add_one_lt hr)

/-- If every node is in the attractor of `%`, no run from any node fails to halt with positive
probability. -/
theorem DGraph.stuck_eq_zero {P : Program} {T : Nat} {G : DGraph} (hG : G.ok P T = true)
    (hs : G.sure = true) : G.stuck P = 0 := by
  obtain ⟨r, hr, hI⟩ := sureInv_iter hG (G.nodes.size + 1) _ 0 (sureInv_init P G _) (by simp)
  unfold DGraph.sure at hs
  simp only [List.all_eq_true, List.mem_range] at hs
  have hle : G.stuck P ≤ G.stuck P * r :=
    iSup_le fun j => iSup_le fun a => iSup_le fun ha => iSup_le fun c => iSup_le fun hc =>
      hI j a c (hs j (DGraph.nodes_lt ha)) ha hc
  by_contra h0
  have htop : G.stuck P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (G.stuck_le_one P)
  have hlt : r * G.stuck P < 1 * G.stuck P := ENNReal.mul_lt_mul_left h0 htop hr
  rw [one_mul, mul_comm] at hlt
  exact absurd hle (not_le.mpr hlt)

/-- **`sureCheck` is sound**: the run from `(pc, regs)` halts with probability `1`. -/
theorem sureCheck_sound {P : Program} {prm : DBParams} {pc : Nat} {regs : Array Nat}
    (h : sureCheck P prm pc regs = true) : hmass P ⟨pc, regs, []⟩ = 1 := by
  unfold sureCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h0, hok⟩, hs⟩ := h
  have hle := DGraph.le_stuck (P := P) h0 (DConf.ofConcrete_rel prm.cap pc regs [])
  rw [DGraph.stuck_eq_zero hok hs, nonpos_iff_eq_zero, tsub_eq_zero_iff_le] at hle
  exact le_antisymm (hmass_le_one _ _) hle

/-! ## The charger -/

theorem chargerTable_soundWith (prm : DBParams) :
    (chargerTable prm).SoundWith fun P tb => tb.Sound P := by
  refine ⟨fun P c => mkTable_sound P prm c.pc c.regs, ?_⟩
  intro P tb c htb
  simp only [chargerTable]
  split
  · next q hq =>
    refine ⟨htb, fun _ _ lo hi _ _ h => ?_⟩
    cases h
    exact htb c.pc c.regs lo hi hq
  · refine ⟨mkTable_sound P prm c.pc c.regs, fun _ _ lo hi _ _ h => ?_⟩
    exact mkTable_sound P prm c.pc c.regs c.pc c.regs lo hi h

theorem chargerSure_sound (prm : DBParams) (gate : Program → Bool) (slack : Nat) :
    (chargerSure prm gate slack).Sound := by
  refine ⟨fun P tb => tb.Sound P, fun P c => mkTable_sound P prm c.pc c.regs, ?_⟩
  intro P tb c htb
  obtain ⟨h1, h2⟩ := (chargerTable_soundWith prm).2 P tb c htb
  refine ⟨h1, fun d j lo hi hj hin h => ?_⟩
  simp only [chargerSure] at h
  obtain ⟨q, hq, hf⟩ := Option.map_eq_some_iff.mp h
  unfold sureCharge at hf
  split at hf
  · next hs =>
    cases hf
    have h1' : hmass P c = 1 := by
      have := sureCheck_sound hs.2.2.2
      rwa [← hin] at this
    rw [h1']
    exact ⟨by simp, by simp⟩
  · subst hf
    exact h2 d j lo hi hj hin hq

/-! ## The kit -/

/-- `u2Parts` with `chargerSure`. -/
def u2PartsSure (gate : Program → Bool) (slack : Nat) : Parts BTable :=
  { u2Parts with ch := chargerSure dbDefault gate slack }

/-- `u2Kit` with `chargerSure`. -/
def u2KitSure (gate : Program → Bool) (slack : Nat) : Kit BTable where
  toParts := u2PartsSure gate slack
  dead_ok := u2Dead_sound
  chk_ok := textCheck_sound
  ch_ok := chargerSure_sound dbDefault gate slack
  pot_ok := by
    rw [show (u2PartsSure gate slack).pot = u2Pot by simp only [u2PartsSure, u2Parts]]
    exact u2Pot_sound
  potL_ok := potLoWith_sound dbDefault

/-- **Bounds on `Ω_U2` with `chargerSure`**, by `Ω_U2_bounds_with`. -/
theorem Ω_U2_bounds_sure (gate : Program → Bool) (slack fuel R E Ed : Nat) :
    let t := u2TallyWith (u2PartsSure gate slack) fuel R E Ed
    (t.lo potD : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (t.hi potD : ℝ≥0∞) / 2 ^ R :=
  Ω_U2_bounds_with (u2KitSure gate slack) fuel R E Ed

/-- The job value with `chargerSure`, shared among siblings. -/
def u2JobValSure (gate : Program → Bool) (slack fuel E Ed : Nat) (j : Job) : Tally :=
  jobValS (u2PartsSure gate slack) slTable dbDefault eqDefault fuel E Ed j

/-- **Bounds on `Ω_U2` from the values `u2JobValSure` of the jobs** of any frontier, as
`Ω_U2_bounds_jobs`. -/
theorem Ω_U2_bounds_jobs_sure {gate : Program → Bool} {slack fuel E Ed R : Nat}
    {splits : List (List Nat)} {t : Weights} {lo hi : Nat}
    (h : (((u2Jobs splits R).map (u2JobValSure gate slack fuel E Ed)).sum).weights = t)
    (hlo : t.lo potD = lo) (hhi : t.hi potD = hi) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R := by
  have hj := jobValQ_sound (u2KitSure gate slack) slTable_loSoundN dbDefault eqDefault fuel E Ed
  rw [show (u2KitSure gate slack).toParts = u2PartsSure gate slack from rfl] at hj
  have he : ∀ j, u2JobValSure gate slack fuel E Ed j =
      jobValQ (u2PartsSure gate slack) slTable dbDefault eqDefault fuel E Ed j :=
    jobValS_eq rfl textCheck_keyed slTable eqDefault fuel E Ed
  simp only [← he] at hj
  have hs := frontier_bounds textCheck_sound hj splits R [] PState.init [] OpenText.init
  subst h hlo hhi
  exact Ω_U2_bounds_of_root (by simp [potD]) hs

end Chaitin.U2
