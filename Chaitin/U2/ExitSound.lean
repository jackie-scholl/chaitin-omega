module

public import Chaitin.U2.DataBoundSound
public import Chaitin.U2.StraightLine
public import Chaitin.U2.LowPotSound
public import Chaitin.U2.EqCloseSound
public import Chaitin.U2.Best

/-!
# Soundness of `exitOf`

A run of a program `P` whose body starts with the finished code `B` agrees with the run of
`Q = B %` until it executes an instruction at a label of at least `|B|`. Where the graph of `Q`
from its first read passes `DGraph.closedOk`, no run of `Q` from there takes an illegal branch or
leaves the graph, so every such run gets to the `%` of `Q` first: the halting mass of `P` is at
most that of `Q` (`hmass_le_exit`), and `exitOf` bounds it (`exitOf_sound`).
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

/-! ## The graph of `Q` stays inside `Q` -/

/-- What `DGraph.closedOk` says about a node's kind. -/
theorem DGraph.closedOk_at {G : DGraph} (h : G.closedOk = true) {i : Nat} {k : GKind}
    (hk : G.kinds[i]? = some k) :
    match k with
    | .halt => True
    | .read j0 j1 => j0 < G.nodes.size ∧ j1 < G.nodes.size
    | .choice js f => f = false ∧ ∀ j ∈ js, j < G.nodes.size := by
  unfold DGraph.closedOk at h
  have := Array.all_eq_true_iff_forall_mem.mp h k (Array.mem_of_getElem? hk)
  cases k <;> simp_all

/-- At a choice that cannot fail, the run steps to a configuration that one of the successors
describes. -/
theorem bstep_choice_next {P : Program} {T : Nat} {a : DConf} {L : List DConf}
    (hb : bstep P T a = .choice L false) {c : Config} (h : a.Rel c) :
    ∃ ins, P.body[a.pc]? = some ins ∧ (∀ r, ins ≠ .read r) ∧ ins ≠ .halt ∧
      ∃ d, step P { c with input := [] } = .next d ∧ ∃ b ∈ L, b.Rel d := by
  have hpc : c.pc = a.pc := h.pc
  have h0 := h.input []
  have next_case : ∀ {i : Instr}, P.body[a.pc]? = some i → (∀ r, i ≠ .read r) → i ≠ .halt →
      L = (dsucc P T a).getD [] → step P { c with input := [] } ≠ .fatal →
      ∃ ins, P.body[a.pc]? = some ins ∧ (∀ r, ins ≠ .read r) ∧ ins ≠ .halt ∧
        ∃ d, step P { c with input := [] } = .next d ∧ ∃ b ∈ L, b.Rel d := by
    intro i hi hr hh hL hf
    obtain ⟨n1, n2⟩ := step_det_ne (c := c) (hpc ▸ hi) hr hh
    cases hs : step P { c with input := [] } with
    | halt => exact absurd hs n1
    | eof => exact absurd hs n2
    | fatal => exact absurd hs hf
    | next d =>
      cases hd : dsucc P T a with
      | none => cases i <;> simp_all [dsucc, DConf.istep, ← apply_ite some]
      | some L' =>
        obtain ⟨-, h2⟩ := dsucc_sound h0 hd
        obtain ⟨b, hb', hr'⟩ := h2 d hs
        rw [hd] at hL
        exact ⟨i, hi, hr, hh, d, rfl, b, by simpa [hL] using hb', hr'⟩
  unfold bstep at hb
  split at hb
  · simp at hb
  · cases hb
  · cases hb
  · next r x t hi =>
    simp only [BStep.choice.injEq] at hb
    obtain ⟨hL, hf⟩ := hb
    refine next_case hi (by simp) (by simp) hL.symm fun hs => ?_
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
    simp only [BStep.choice.injEq] at hb
    exact next_case hi (by simp) (by simp) hb.1.symm fun hs => by
      simp [step, hpc, hi, exec] at hs
  · next r x hi =>
    simp only [BStep.choice.injEq] at hb
    exact next_case hi (by simp) (by simp) hb.1.symm fun hs => by
      simp [step, hpc, hi, exec] at hs

/-- A configuration that a node of `G` describes. -/
def DGraph.Holds (G : DGraph) (c : Config) : Prop :=
  ∃ (i : Nat) (a : DConf), G.nodes[i]? = some a ∧ a.Rel c

/-- At a node of a graph that passes `DGraph.ok` and `DGraph.closedOk`, the run is at `%`, reads
into two nodes, or steps into a node. -/
theorem DGraph.closed_step {P : Program} {T : Nat} {G : DGraph} (hG : G.ok P T = true)
    (hcl : G.closedOk = true) {c : Config} (hc : G.Holds c) :
    P.body[c.pc]? = some .halt ∨
    (∃ r, P.body[c.pc]? = some (.read r) ∧ G.Holds (c.put r 0).adv ∧ G.Holds (c.put r 1).adv) ∨
    (∃ ins, P.body[c.pc]? = some ins ∧ (∀ r, ins ≠ .read r) ∧ ins ≠ .halt ∧
      ∃ d, step P { c with input := [] } = .next d ∧ G.Holds d) := by
  obtain ⟨i, a, ha, hac⟩ := hc
  have hpc : c.pc = a.pc := hac.pc
  rcases G.node_cases hG ha with ⟨hk, hb⟩ | ⟨j0, j1, r, hk, hr, he0, he1⟩ |
      ⟨js, f, L, hk, hbs, hes⟩
  · exact .inl (hpc ▸ hb)
  · have hc := G.closedOk_at hcl hk
    simp only at hc
    have node : ∀ {j : Nat} {b : DConf}, j < G.nodes.size → G.edgeOk b j = true →
        G.nodes[j]? = some b := fun hj he => by
      rcases G.edgeOk_cases he with h | h
      · omega
      · exact h
    exact .inr (.inl ⟨r, hpc ▸ hr, ⟨j0, _, node hc.1 he0, bstep_read_rel hac r 0⟩,
      ⟨j1, _, node hc.2 he1, bstep_read_rel hac r 1⟩⟩)
  · have hc := G.closedOk_at hcl hk
    simp only at hc
    obtain ⟨rfl, hjs⟩ := hc
    obtain ⟨ins, hins, hr, hh, d, hd, b, hbL, hbd⟩ := bstep_choice_next hbs hac
    obtain ⟨j, hj, he⟩ := G.edgesOk_mem hes hbL
    rcases G.edgeOk_cases he with h | h
    · exact absurd (hjs j hj) (by omega)
    · exact .inr (.inr ⟨ins, hpc ▸ hins, hr, hh, d, hd, ⟨j, b, h, hbd⟩⟩)

/-! ## Runs of a longer program -/

/-- The only instruction of `Bl %` at a label of at least `|Bl|` is its `%`, at `|Bl|`. -/
theorem getElem?_halt_tail {Bl : List Instr} {pc : Nat} {ins : Instr}
    (h : (Bl ++ [Instr.halt])[pc]? = some ins) (hge : Bl.length ≤ pc) :
    pc = Bl.length ∧ ins = .halt := by
  rw [List.getElem?_append_right hge] at h
  rcases hk : pc - Bl.length with _ | k
  · rw [hk] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨by omega, h.symm⟩
  · rw [hk] at h
    simp at h

/-- The induction of `hmass_le_exit`: from a configuration of `Q = Bl %` that a node of its
closed graph `G` describes, the runs of `P`, whose body starts with `Bl`, that halt within `k`
steps from the padded configuration weigh at most the halting mass of `Q`. -/
theorem hmassN_le_exit {Bl : List Instr} {n T : Nat} {P : Program} {G : DGraph}
    (hgetP : ∀ i < Bl.length, P.body[i]? = Bl[i]?) (hsz : Bl.length + 1 ≤ P.body.size)
    (hB : ∀ i ∈ Bl, i.writesBelow n = true)
    (hG : G.ok ⟨(Bl ++ [Instr.halt]).toArray, n⟩ T = true) (hcl : G.closedOk = true) :
    ∀ k (c c' : Config), G.Holds c → c.regs.size = n → c.Pad P.nregs c' →
      hmassN P k c' ≤ hmass ⟨(Bl ++ [Instr.halt]).toArray, n⟩ c := by
  set Q : Program := ⟨(Bl ++ [Instr.halt]).toArray, n⟩ with hQ
  intro k
  induction k with
  | zero => intro c c' _ _ _; rw [hmassN_zero]; exact bot_le
  | succ k ih =>
    intro c c' hc hsz' hpad
    rcases DGraph.closed_step hG hcl hc with hh | ⟨r, hr, h0, h1⟩ | ⟨ins, hi, hnr, hnh, d, hd, hdG⟩
    · unfold hmass
      rw [hmassOf_halt (stepOf_halts Q) hh]
      exact hmassN_le_one _ _ _
    · have hlt : c.pc < Bl.length := by
        by_contra hge
        have : Q.body[c.pc]? = (Bl ++ [Instr.halt])[c.pc]? := by simp [hQ]
        rw [this] at hr
        cases (getElem?_halt_tail hr (by omega)).2
      have hQi : Q.body[c.pc]? = Bl[c.pc]? := by
        simp [hQ, List.getElem?_append_left hlt]
      have hPi' : P.body[c'.pc]? = some (.read r) := by
        rw [hpad.1, hgetP _ hlt, ← hQi, hr]
      have hreg : r < c.regs.size := by
        have := hB (.read r) (List.mem_of_getElem? (hQi ▸ hr))
        simp only [Instr.writesBelow, Instr.regsBelow, decide_eq_true_eq] at this
        omega
      unfold hmassN hmass
      rw [hmassOf_read (stepOf_run _ k) hPi', hmassOf_read (stepOf_halts Q) hr]
      gcongr
      · exact ih _ _ h0 (by simp [Config.put, Config.adv, hsz']) (hpad.put hreg 0)
      · exact ih _ _ h1 (by simp [Config.put, Config.adv, hsz']) (hpad.put hreg 1)
    · have hlt : c.pc < Bl.length := by
        by_contra hge
        have : Q.body[c.pc]? = (Bl ++ [Instr.halt])[c.pc]? := by simp [hQ]
        rw [this] at hi
        exact hnh (getElem?_halt_tail hi (by omega)).2
      have hQi : Q.body[c.pc]? = Bl[c.pc]? := by
        simp [hQ, List.getElem?_append_left hlt]
      have hPi : P.body[c.pc]? = some ins := by rw [hgetP _ hlt, ← hQi, hi]
      have hPi' : P.body[c'.pc]? = some ins := by rw [hpad.1]; exact hPi
      have hreg : ins.writesBelow c.regs.size = true := by
        rw [hsz']; exact hB ins (List.mem_of_getElem? (hQi ▸ hi))
      obtain ⟨d', hd', hpd⟩ := step_pad hi hPi (by simpa [hQ] using hsz) hreg hpad hd
      unfold hmassN hmass
      rcases hmassOf_det (stepOf_run _ k) hPi' hnr hnh with ⟨hf, -⟩ | ⟨e, he1, he2⟩
      · rw [hd'] at hf; cases hf
      rw [hd'] at he1
      cases he1
      rw [he2]
      rcases hmassOf_det (stepOf_halts Q) hi hnr hnh with ⟨hf, -⟩ | ⟨e, he1, he3⟩
      · rw [hd] at hf; cases hf
      rw [hd] at he1
      cases he1
      rw [he3]
      exact ih d d' hdG (by rw [step_regs_size hd]; exact hsz') hpd

/-- A step that is not a read keeps the empty input. -/
theorem step_input_nil {P : Program} {c d : Config} (h : step P c = .next d) (hc : c.input = []) :
    d.input = [] := by
  unfold step at h
  split at h
  · cases h
  · next i _ =>
    cases i with
    | read r => simp [exec, hc] at h
    | halt => simp only [exec] at h; split at h <;> cases h
    | eq r x t =>
      simp only [exec] at h
      split_ifs at h <;> cases h <;> simp [hc, Config.adv]
    | set r x =>
      simp only [exec, Result.next.injEq] at h; subst h; simp [hc, Config.put, Config.adv]
    | add r x =>
      simp only [exec, Result.next.injEq] at h; subst h; simp [hc, Config.put, Config.adv]

/-- The steps of `Q = Bl %` before its first read are steps of `P`, on the padded
configurations, and keep the halting masses. -/
theorem hmass_le_of_run {Bl : List Instr} {n : Nat} {P : Program}
    (hgetP : ∀ i < Bl.length, P.body[i]? = Bl[i]?) (hsz : Bl.length + 1 ≤ P.body.size)
    (hB : ∀ i ∈ Bl, i.writesBelow n = true) {d : Config}
    (hd : ∀ d', d.Pad P.nregs d' → hmass P d' ≤ hmass ⟨(Bl ++ [Instr.halt]).toArray, n⟩ d) :
    ∀ j (c c' : Config), run ⟨(Bl ++ [Instr.halt]).toArray, n⟩ j c = .next d → c.input = [] →
      c.regs.size = n → c.Pad P.nregs c' →
      hmass P c' ≤ hmass ⟨(Bl ++ [Instr.halt]).toArray, n⟩ c := by
  set Q : Program := ⟨(Bl ++ [Instr.halt]).toArray, n⟩ with hQ
  intro j
  induction j with
  | zero =>
    intro c c' h _ _ hpad
    simp only [run, Result.next.injEq] at h; subst h; exact hd c' hpad
  | succ j ih =>
    intro c c' h hin hsz' hpad
    simp only [run] at h
    cases hs : step Q c with
    | halt | fatal | eof => rw [hs] at h; cases h
    | next c1 =>
      rw [hs] at h
      have hc0 : ({ c with input := [] } : Config) = c := by cases c; simp_all
      cases hb : Q.body[c.pc]? with
      | none => simp [step, hb] at hs
      | some ins =>
        have hnr : ∀ r, ins ≠ .read r := by
          rintro r rfl; simp [step, hb, exec, hin] at hs
        have hnh : ins ≠ .halt := by
          rintro rfl; simp [step, hb, exec, hin] at hs
        have hlt : c.pc < Bl.length := by
          by_contra hge
          have : Q.body[c.pc]? = (Bl ++ [Instr.halt])[c.pc]? := by simp [hQ]
          rw [this] at hb
          exact hnh (getElem?_halt_tail hb (by omega)).2
        have hQi : Q.body[c.pc]? = Bl[c.pc]? := by
          simp [hQ, List.getElem?_append_left hlt]
        have hPi : P.body[c.pc]? = some ins := by rw [hgetP _ hlt, ← hQi, hb]
        have hreg : ins.writesBelow c.regs.size = true := by
          rw [hsz']; exact hB ins (List.mem_of_getElem? (hQi ▸ hb))
        have hs0 : step Q { c with input := [] } = .next c1 := by rw [hc0]; exact hs
        obtain ⟨c1', hs', hpd⟩ := step_pad hb hPi (by simpa [hQ] using hsz) hreg hpad hs0
        unfold hmass
        rcases hmassOf_det (stepOf_halts P) (hpad.1 ▸ hPi) hnr hnh with ⟨hf, -⟩ |
            ⟨e, he1, he2⟩
        · rw [hs'] at hf; cases hf
        rw [hs'] at he1
        cases he1
        rw [he2]
        rcases hmassOf_det (stepOf_halts Q) hb hnr hnh with ⟨hf, -⟩ | ⟨e, he1, he3⟩
        · rw [hs0] at hf; cases hf
        rw [hs0] at he1
        cases he1
        rw [he3]
        refine ih c1 _ h (step_input_nil hs hin) (by rw [step_regs_size hs]; exact hsz') ?_
        exact ⟨hpd.1, hpd.2⟩

theorem run_regs_size {P : Program} : ∀ {j : Nat} {c d : Config}, run P j c = .next d →
    d.regs.size = c.regs.size
  | 0, c, d, h => by simp only [run, Result.next.injEq] at h; subst h; rfl
  | j + 1, c, d, h => by
    simp only [run] at h
    cases hs : step P c with
    | next c1 => rw [hs] at h; rw [run_regs_size h, step_regs_size hs]
    | halt | fatal | eof => rw [hs] at h; cases h

/-! ## `exitOf` -/

/-- `x` bounds `potD` times the halting mass of every program whose body starts with `B`, has a
`%` and has at least `n` registers. -/
def ExitSound (B : List Instr) (n x : Nat) : Prop :=
  ∀ P : Program, B.reverse <+: P.body.toList → Instr.halt ∈ P.body.toList → n ≤ P.nregs →
    (potD : ℝ≥0∞) * hmass P (P.start []) ≤ x

theorem ExitSound.mono {B B' : List Instr} {n n' x : Nat} (h : ExitSound B n x)
    (hB : B.reverse <+: B'.reverse) (hn : n ≤ n') : ExitSound B' n' x :=
  fun P hP hh hnP => h P (hB.trans hP) hh (hn.trans hnP)

theorem exitSound_potD (B : List Instr) (n : Nat) : ExitSound B n potD :=
  fun P _ _ _ => mul_hmass_le_self _ P _

theorem ExitSound.min {B : List Instr} {n x : Nat} (h : ExitSound B n x) :
    ExitSound B n (min potD x) := by
  rcases le_total potD x with hx | hx
  · rw [min_eq_left hx]; exact exitSound_potD B n
  · rw [min_eq_right hx]; exact h

/-- The halting mass of `P` from `c` depends only on `c.pc` and `c.regs`. -/
theorem hmass_input (P : Program) (c : Config) (x : List Bool) :
    hmass P { c with input := x } = hmass P c := by
  unfold hmass hmassOf
  rfl

/-- The upper end of the table of `Q = B %` at its first read, where its graph passes
`DGraph.closedOk`, bounds the halting mass of every program whose body starts with `B`. -/
theorem exit_table_sound (prm : DBParams) {B : List Instr}
    (hBc : ∀ i ∈ B, i.regsBelow (regsNeeded B) = true ∧ i ≠ .halt) {c : Config}
    (hc : outcome (progQ B) qFuel [] = .eof c)
    (hX : (mkTableX (progQ B) prm c.pc c.regs).2 = true) {q : Nat × Nat}
    (hq : (mkTableX (progQ B) prm c.pc c.regs).1.findC c.pc c.regs = some q) :
    ExitSound B (regsNeeded B) q.2 := by
  intro P hP hhalt hn
  have hQ : progQ B = ⟨(B.reverse ++ [Instr.halt]).toArray, regsNeeded B⟩ := by simp [progQ]
  have htab := mkTable_sound (progQ B) prm c.pc c.regs c.pc c.regs q.1 q.2
    (by rw [← mkTableX_fst]; exact hq)
  rw [hQ] at hc hX hq htab
  -- The graph.
  unfold mkTableX at hX hq
  simp only at hX hq
  generalize bBuild ⟨(B.reverse ++ [Instr.halt]).toArray, regsNeeded B⟩ prm.cap prm.budget
    (DConf.ofConcrete prm.cap c.pc c.regs) = bb at hX hq
  obtain ⟨G, idx⟩ := bb
  simp only at hX hq
  split at hX
  · next hG =>
    simp only [hG, ↓reduceIte] at hX hq
    obtain ⟨i, hi, -, -⟩ := BTable.find_some hq
    have hGc : G.Holds ⟨c.pc, c.regs, []⟩ :=
      ⟨i, _, hi, DConf.ofConcrete_rel prm.cap c.pc c.regs []⟩
    -- `B` and `P`.
    have hBw : ∀ i ∈ B.reverse, i.writesBelow (regsNeeded B) = true := fun i hi =>
      Instr.writesBelow_of_regsBelow (hBc i (List.mem_reverse.mp hi)).1
    obtain ⟨R, hR⟩ := hP
    have hgetP : ∀ i < B.reverse.length, P.body[i]? = B.reverse[i]? := by
      intro i hi
      rw [← Array.getElem?_toList, ← hR, List.getElem?_append_left hi]
    have hsz : B.reverse.length + 1 ≤ P.body.size := by
      rw [← hR] at hhalt
      rcases List.mem_append.mp hhalt with h | h
      · exact absurd rfl (hBc _ (List.mem_reverse.mp h)).2
      · have hR0 : R ≠ [] := by rintro rfl; cases h
        have := congrArg List.length hR
        simp only [List.length_append, Array.length_toList] at this
        have : 0 < R.length := List.length_pos_iff.mpr hR0
        omega
    -- The run to the first read.
    obtain ⟨j, hj, hs⟩ := Outcome.holds_of_eq hc
    have hcin := step_eof_input hs
    have hcsz : c.regs.size = regsNeeded B := by
      rw [run_regs_size hj]; simp [Program.start]
    have hmain : ∀ d', c.Pad P.nregs d' →
        hmass P d' ≤ hmass ⟨(B.reverse ++ [Instr.halt]).toArray, regsNeeded B⟩ c := by
      intro d' hpad
      rw [← hmass_input _ c [], show ({ c with input := [] } : Config) = ⟨c.pc, c.regs, []⟩ from
        rfl]
      have h := mul_hmass_le (K := 1) (P := P) (c := d') fun k => by
        rw [one_mul]
        exact hmassN_le_exit hgetP hsz hBw hG hX k _ _ hGc hcsz ⟨hpad.1, hpad.2⟩
      simpa using h
    have hstart := hmass_le_of_run hgetP hsz hBw hmain j _ (P.start []) hj rfl
      (by simp [Program.start]) ⟨rfl, by
        simp [Program.start, Array.replicate_append_replicate, Nat.add_sub_cancel' hn]⟩
    rw [hmass_start_of_next hj hcin] at hstart
    calc (potD : ℝ≥0∞) * hmass P (P.start []) ≤ potD * hmass _ c := by gcongr
      _ = potD * hmass _ ⟨c.pc, c.regs, []⟩ := by rw [← hmass_input _ c []]
      _ ≤ q.2 := htab.le_hi
  · simp at hX

/-- **`exitOf` is sound**: it bounds `potD` times the halting mass of every program whose body
starts with `B`, has a `%` and has the registers `B` needs. -/
theorem exitOf_sound (prm : DBParams) (B : List Instr) :
    ExitSound B (regsNeeded B) (exitOf prm B) := by
  unfold exitOf
  simp only
  split
  · next hchk =>
    have hBc : ∀ i ∈ B, i.regsBelow (regsNeeded B) = true ∧ i ≠ .halt := by
      intro i hi
      have := List.all_eq_true.mp hchk i hi
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
      exact ⟨this.1, this.2⟩
    split
    · exact exitSound_potD _ _
    · next c hc =>
      split
      · exact exitSound_potD _ _
      · split
        · next hX =>
          split
          · next q hq => exact (exit_table_sound prm hBc hc hX hq).min
          · exact exitSound_potD _ _
        · exact exitSound_potD _ _
    · exact exitSound_potD _ _
  · exact exitSound_potD _ _

/-! ## Potentials scaled by `exitOf`

`Pot.UpperSoundX`: the potential bounds the mass below open text with parser state `s` by its
charge times any bound `x` that `ExitSound` gives for the finished code of `s`. Every program
below `s` has a body that starts with that code and at least its registers, so it is sound for
`u2Pot` (`tailOf_le_potTX`) and the look-ahead `eqPot` (`lookPot_soundX`): the proofs of their
upper bounds, with the mass `1` of a finished program replaced by its halting mass. -/

theorem ExitSound.feed {s t : PState} {c : Code} {x : Nat} (h : ExitSound s.done s.nregs x)
    (hf : feed s c = some t) : ExitSound t.done t.nregs x := by
  obtain ⟨⟨l, hl⟩, hn⟩ := feed_ext hf
  exact h.mono ⟨l.reverse, by rw [hl]; simp⟩ hn

theorem feed_data_nil {s t : PState} {c : Code} (h : feed s c = some t) {bits : List Bool}
    (hb : t.mode = .data bits) : bits = [] := by
  have hst : ∀ {u v : PState}, u.start c = some v → v.mode = .data bits → bits = [] := by
    intro u v hv hvb
    rcases PState.start_cases hv with rfl | ⟨op, rfl⟩
    · simp only [Mode.data.injEq] at hvb; exact hvb.symm
    · simp at hvb
  rcases feed_cases h with ⟨-, h⟩ | ⟨_, _, _, _, ⟨s1, -, h⟩ | ⟨-, hk⟩⟩
  · exact hst h hb
  · exact hst h hb
  · exact absurd hb (feed_ops_mode hk bits)

/-- Below the program that the symbol `c` finishes, the mass is its halting mass. -/
theorem tailOf_data_le_exit {p : Word} {s t : PState} (ho : OpenText p s) {c : Code}
    (hf : feed s c = some t) {bits : List Bool} (hb : t.mode = .data bits) {x : Nat}
    (hx : ExitSound s.done s.nregs x) :
    tailOf Halts (p ++ c.toBits) * potD ≤ weight (p ++ c.toBits) * x := by
  have hbits := feed_data_nil hf hb
  subst hbits
  obtain ⟨l, hl⟩ := feed_data hf hb
  have hpc := ho.parse_code c
  rw [hf] at hpc
  set P : Program := ⟨t.done.reverse.toArray, t.nregs⟩ with hP
  have hdec : decode (p ++ c.toBits) = some (P, []) := by
    simp [decode, hpc, PState.finish, hb, hP]
  rw [tailOf_eq_hmass hdec (j := 0) (c := P.start []) rfl rfl, mul_assoc, mul_comm _ (potD : ℝ≥0∞)]
  gcongr
  exact hx.feed hf P (by simp [hP]) (by simp [hP, hl]) (by simp [hP])

theorem tailOf_mono_of {S T : Word → Prop} (h : ∀ w, S w → T w) (p : Word) :
    tailOf S p ≤ tailOf T p := by
  classical
  unfold tailOf
  refine tsum_le_tsum fun u => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h _ h1) h2
  · exact bot_le
  · exact le_rfl

/-- A bound on the halting words of at most `m` bits, for every `m`, bounds the halting words. -/
theorem tailOf_mul_le_of_within {p : Word} {K V : ℝ≥0∞}
    (h : ∀ m, tailOf (HaltsWithin m) p * K ≤ V) : tailOf Halts p * K ≤ V := by
  classical
  rw [tailOf, ← ENNReal.tsum_mul_right]
  simp_rw [ite_mul, zero_mul]
  refine tsum_le_of_length_le fun n => ?_
  have := h (p.length + n)
  rw [tailOf, ← ENNReal.tsum_mul_right] at this
  simp_rw [ite_mul, zero_mul] at this
  refine le_of_eq_of_le (tsum_congr fun u => ?_) this
  simp [HaltsWithin]

/-- The mass below open text is at most its weight times the bound `x` on the halting mass of
the programs below it. -/
theorem tailOf_within_le_exit {x : Nat} :
    ∀ k p s m, OpenText p s → m < p.length + 4 * k → ExitSound s.done s.nregs x →
      tailOf (HaltsWithin m) p * potD ≤ weight p * x := by
  intro k
  induction k with
  | zero =>
    intro p s m _ hlen _
    rw [tailOf_of_dead (fun u hu => by have := hu.2; simp at this; omega)]
    simp
  | succ k ih =>
    intro p s m ho hlen hx
    refine tailOf_mul_le_of_codes (fun _ => (x : ℝ≥0∞))
      (tailOf_eq_codes_of (fun _ h => h.1) ho) (fun c => ?_)
      (by
        simp only [List.map_const', List.length_finRange, List.reduceReplicate, List.sum_cons,
          List.sum_nil, add_zero]
        exact le_of_eq (by ring))
    have hpc := ho.parse_code c
    cases hf : feed s c with
    | none =>
      rw [hf] at hpc
      rw [tailOf_of_dead (fun u hu => not_halts_of_parse_none hpc u hu.1)]
      simp
    | some s' =>
      rw [hf] at hpc
      by_cases hd : ∃ bits, s'.mode = .data bits
      · obtain ⟨bits, hb⟩ := hd
        refine le_trans ?_ (tailOf_data_le_exit ho hf hb hx)
        gcongr
        exact tailOf_mono_of (fun _ h => h.1) _
      · simp only [not_exists] at hd
        exact ih _ _ _ ⟨by simpa using hpc, hd⟩ (by simp [Code.toBits_length]; omega)
          (hx.feed hf)

theorem tailOf_le_exit {p : Word} {s : PState} (ho : OpenText p s) {x : Nat}
    (hx : ExitSound s.done s.nregs x) : tailOf Halts p * potD ≤ weight p * x :=
  tailOf_mul_le_of_within fun m => tailOf_within_le_exit (m + 1) p s m ho (by omega) hx

theorem mul_potD_potD {T w x : ℝ≥0∞} (h : T * potD ≤ w * x) :
    T * (potD * potD) ≤ w * (potD * x) :=
  calc T * (potD * potD) = T * potD * potD := by ring
    _ ≤ w * x * potD := by gcongr
    _ = w * (potD * x) := by ring

/-- `pot` bounds the mass below open text with parser state `s` by its charge times any bound `x`
of `ExitSound` at the finished code of `s`, in units of `1 / potD` each. -/
def Pot.UpperSoundX (pot : PState → Nat) : Prop :=
  ∀ p s (x : Nat), OpenText p s → ExitSound s.done s.nregs x →
    tailOf Halts p * (potD * potD) ≤ weight p * (pot s * x)

theorem tailOf_within_le_potTX (tb : PotTable) (hok : tb.ok = true) {x : Nat} :
    ∀ k p s m, OpenText p s → m < p.length + 4 * k → ExitSound s.done s.nregs x →
      tailOf (HaltsWithin m) p * (potD * potD) ≤ weight p * (tb.potT s * x) := by
  intro k
  induction k with
  | zero =>
    intro p s m _ hlen _
    rw [tailOf_of_dead (fun u hu => by have := hu.2; simp at this; omega)]
    simp
  | succ k ih =>
    intro p s m ho hlen hx
    cases hk : s.kidx with
    | none =>
      simp only [PotTable.potT, hk]
      exact mul_potD_potD (tailOf_within_le_exit (k + 1) p s m ho hlen hx)
    | some i =>
      refine tailOf_mul_le_of_codes (fun c => (tb.after s c : ℝ≥0∞) * x)
        (tailOf_eq_codes_of (fun _ h => h.1) ho) (fun c => ?_) ?_
      · have hpc := ho.parse_code c
        unfold PotTable.after
        cases hf : feed s c with
        | none =>
          rw [hf] at hpc
          rw [tailOf_of_dead (fun u hu => not_halts_of_parse_none hpc u hu.1)]
          simp
        | some s' =>
          rw [hf] at hpc
          simp only
          by_cases hd : ∃ bits, s'.mode = .data bits
          · obtain ⟨bits, hb⟩ := hd
            rw [tb.potT_data hb]
            refine mul_potD_potD (le_trans ?_ (tailOf_data_le_exit ho hf hb hx))
            gcongr
            exact tailOf_mono_of (fun _ h => h.1) _
          · simp only [not_exists] at hd
            exact ih _ _ _ ⟨by simpa using hpc, hd⟩ (by simp [Code.toBits_length]; omega)
              (hx.feed hf)
      · rw [List.sum_map_mul_right, ← cast_foldr, ← tb.next_eq, ← mul_assoc]
        gcongr
        exact_mod_cast tb.next_le hok (parse_wf ho.parse_eq) hk

/-- **The potential bound, scaled by `ExitSound`** (`tailOf_le_pot` with the bound `x`). -/
theorem tailOf_le_potX (tb : PotTable) : Pot.UpperSoundX (tb.potIf tb.ok) := by
  intro p s x ho hx
  unfold PotTable.potIf
  split
  · next hok =>
    exact tailOf_mul_le_of_within fun m =>
      tailOf_within_le_potTX tb hok (m + 1) p s m ho (by omega) hx
  · exact mul_potD_potD (tailOf_le_exit ho hx)

theorem u2Pot_soundX : Pot.UpperSoundX u2Pot :=
  fun p s x ho hx => tailOf_le_potX (mkPotTable potRounds) p s x ho hx

/-- **The look-ahead potential, scaled by `ExitSound`**, as `lookPot_sound`. -/
theorem lookPot_soundX {dead : PState → Bool} (hd : DoneDead.Sound dead) {pot : PState → Nat}
    (hpot : Pot.UpperSoundX pot) : ∀ k, Pot.UpperSoundX (lookPot dead pot k)
  | 0 => hpot
  | k + 1 => by
    intro p s x ho hx
    have ih := lookPot_soundX hd hpot k
    simp only [lookPot]
    split
    · next h0 =>
      have := hpot p s x ho hx
      rw [h0] at this
      simpa using this
    · rcases min_cases (pot s) _ with ⟨hm, -⟩ | ⟨hm, -⟩
      · rw [hm]; exact hpot p s x ho hx
      rw [hm]
      refine tailOf_mul_le_of_codes
        (fun c => (lookChild (s.closeDead dead) s (lookPot dead pot k) c : ℝ≥0∞) * x)
        (tailOf_eq_codes ho) (fun c => ?_) ?_
      · have hpc := ho.parse_code c
        simp only [lookChild]
        split
        · next hcc =>
          simp only [Bool.and_eq_true] at hcc
          obtain ⟨hcd, hcl⟩ := hcc
          simp only [PState.closeDead] at hcd
          cases h3 : s.close with
          | none => rw [h3] at hcd; cases hcd
          | some s3 =>
            rw [h3] at hcd
            cases hf : feed s c with
            | none =>
              rw [hf] at hpc
              rw [tailOf_of_parse_none hpc]; simp
            | some s' =>
              rw [hf] at hpc
              obtain ⟨hpre, hn⟩ := feed_closes hcl h3 hf
              rw [tailOf_of_dead (hd s3 (by simpa using hcd) hpc hpre hn)]; simp
        · split
          · next hf =>
            rw [hf] at hpc
            rw [tailOf_of_parse_none hpc]; simp
          · next s' hf =>
            split
            · next hfin =>
              obtain ⟨⟨P, d⟩, hPd⟩ := Option.isSome_iff_exists.mp hfin
              have hb : ∃ bits, s'.mode = .data bits := by
                unfold PState.finish at hPd
                split at hPd
                · next bits hm => exact ⟨bits, hm⟩
                · cases hPd
              obtain ⟨bits, hb⟩ := hb
              exact mul_potD_potD (tailOf_data_le_exit ho hf hb hx)
            · next hfin =>
              exact ih _ s' x (ho.code hf (by simpa using hfin)) (hx.feed hf)
      · set g := lookChild (s.closeDead dead) s (lookPot dead pot k)
        rw [List.sum_map_mul_right]
        have hsum : ((List.finRange 16).map fun c => (g c : ℝ≥0∞)).sum =
            (((List.finRange 16).map g).sum : ℝ≥0∞) := by
          rw [Nat.cast_list_sum, List.map_map]; rfl
        rw [hsum, ← mul_assoc]
        gcongr
        have h16 : ∀ n : Nat, n ≤ 16 * ((n + 15) / 16) := fun n => by omega
        exact_mod_cast h16 _

theorem eqPot_soundX {dead : PState → Bool} (hd : DoneDead.Sound dead) {pot : PState → Nat}
    (hpot : Pot.UpperSoundX pot) (k : Nat) : Pot.UpperSoundX (eqPot dead pot k) :=
  fun p s x ho hx => lookPot_soundX hd hpot _ p s x ho hx

theorem u2EqPot_soundX : Pot.UpperSoundX u2EqPot :=
  eqPot_soundX (textDead_doneDead _ _) u2Pot_soundX 3

/-- **The scaled upper charge is sound**: `hiX` with `exitOf` over a potential that is sound
scaled by `ExitSound`. -/
theorem hiX_sound {pot : PState → Nat} (hpot : Pot.UpperSoundX pot) (on : Bool)
    (prm : DBParams) : Pot.UpperSound fun s => hiX on (pot s) (exitOf prm s.done) s := by
  intro p s ho
  simp only [hiX]
  split
  · next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hx := (exitOf_sound prm s.done).mono (List.prefix_refl _) h.2
    have := hpot p s _ ho hx
    have hD0 : (potD : ℝ≥0∞) ≠ 0 := by simp [potD]
    have hDt : (potD : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    refine (ENNReal.mul_le_mul_iff_left hD0 hDt).mp ?_
    calc tailOf Halts p * potD * potD = tailOf Halts p * (potD * potD) := by ring
      _ ≤ weight p * (pot s * exitOf prm s.done : Nat) := by push_cast; exact this
      _ ≤ weight p * (((pot s * exitOf prm s.done + (potD - 1)) / potD * potD : Nat)) := by
          gcongr weight p * ((?_ : ℕ) : ℝ≥0∞)
          have := Nat.div_add_mod (pot s * exitOf prm s.done + (potD - 1)) potD
          have := Nat.mod_lt (pot s * exitOf prm s.done + (potD - 1)) (by decide : 0 < potD)
          rw [Nat.mul_comm _ potD]
          omega
      _ = _ := by push_cast; ring
  · have := hpot p s potD ho (exitSound_potD _ _)
    have hD0 : (potD : ℝ≥0∞) ≠ 0 := by simp [potD]
    have hDt : (potD : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    refine (ENNReal.mul_le_mul_iff_left hD0 hDt).mp ?_
    calc tailOf Halts p * potD * potD = tailOf Halts p * (potD * potD) := by ring
      _ ≤ _ := this
      _ = _ := by ring

end Chaitin.U2

