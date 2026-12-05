module

public import Chaitin.U2.DataBoundSound
public import Chaitin.U2.PotentialSound
public import Chaitin.U2.StraightLine

/-!
# Soundness of the lower bound on unfinished U2 text

* `slNext_key`: by `feed_map_key` (`Chaitin.U2.FeedFacts`), `slNext` at a well-formed state is
  `slNext` at its key.
* `feed_straight`: after a symbol outside `=`, the finished code grows only by instructions
  without `=`; with `hmass_straight` (`Chaitin.U2.StraightLine`) the completions halt with at
  least the mass of `B %`.
* `qOf_sound`, `slSound_iter`, `tailOf_ge_potLo`: the lower bound, used by the combined
  explorer (`Chaitin.U2.Ω_U2_bounds`).
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

/-! ## `slNext` on keys -/

theorem slAt_key (F : Array Nat) (s : PState) : slAt F s.key = slAt F s := by
  unfold slAt
  rw [PState.kidx_key]
  rcases hm : s.mode with _ | ⟨op, args, tok⟩ | bits
  · simp [PState.key, hm, Mode.key]
  · cases op <;> simp [PState.key, hm, Mode.key]
  · simp [PState.key, hm, Mode.key]

theorem slNext_key (F : Array Nat) {s : PState} (hs : s.WF) : slNext F s.key = slNext F s := by
  unfold slNext
  congr 1
  funext c acc
  have h := feed_map_key hs c
  congr 1
  cases h1 : feed s c <;> cases h2 : feed s.key c <;> rw [h1, h2] at h <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h
  simp only
  rw [← slAt_key F, ← h, slAt_key]

/-! ## Straight-line code after the finished instructions -/

theorem build_not_eq {op : Op} {l : List Arg} {i : Instr} (hop : op ≠ .eq)
    (h : op.build l = some i) : i.isEq = false := by
  unfold Op.build at h
  split at h <;> first | exact absurd rfl hop | (cases h; rfl) | cases h

/-- `t` adds only instructions without `=` to `s`, or `%`; after `%`, no data yet. -/
theorem feed_straight {s t : PState} {c : Code} (h : feed s c = some t)
    (hne : ∀ args tok, s.mode ≠ .ops .eq args tok) :
    (∃ R, t.done = R ++ s.done ∧ ∀ i ∈ R, i.isEq = false) ∧
      ∀ bits, t.mode = .data bits → bits = [] := by
  have hst : ∀ {u v : PState}, u.start c = some v →
      (∃ R, v.done = R ++ u.done ∧ ∀ i ∈ R, i.isEq = false) ∧
        ∀ bits, v.mode = .data bits → bits = [] := by
    intro u v hv
    rcases PState.start_cases hv with rfl | ⟨op, rfl⟩
    · exact ⟨⟨[.halt], rfl, by simp [Instr.isEq]⟩, fun bits hb => by simp at hb; simp [hb]⟩
    · exact ⟨⟨[], rfl, by simp⟩, fun bits hb => by simp at hb⟩
  rcases feed_cases h with ⟨-, h⟩ | ⟨op, args, tok, hm, ⟨s1, hcl, h⟩ | ⟨hd, hk⟩⟩
  · exact hst h
  · have hop : op ≠ .eq := fun he => hne args tok (he ▸ hm)
    obtain ⟨⟨R, hR, hRe⟩, hb⟩ := hst h
    refine ⟨?_, hb⟩
    unfold PState.close at hcl
    rw [hm] at hcl
    simp only at hcl
    cases hf : finishTok s.nregs tok with
    | none => simp [hf] at hcl
    | some x =>
      obtain ⟨a, n⟩ := x
      simp only [hf, Option.bind_eq_bind, Option.bind_some] at hcl
      cases hb' : op.build (args ++ [a]) with
      | none => simp [hb'] at hcl
      | some i =>
        simp only [hb', Option.bind_some, Option.some.injEq] at hcl
        subst hcl
        have hi : i.isEq = false := build_not_eq hop hb'
        refine ⟨R ++ [i], by rw [hR]; simp, fun j hj => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hj
        rcases hj with hj | rfl
        · exact hRe j hj
        · exact hi
  · exact ⟨⟨[], by simp [hd], by simp⟩, fun bits hb => absurd hb (feed_ops_mode hk bits)⟩

/-! ## The lower bound for `Q` -/

theorem dataLo_sound (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) :
    (dataLo P prm pc regs : ℝ≥0∞) ≤ potD * hmass P ⟨pc, regs, []⟩ := by
  unfold dataLo
  simp only
  generalize bBuild P prm.cap prm.budget (DConf.ofConcrete prm.cap pc regs) = B
  obtain ⟨G, idx⟩ := B
  simp only
  split
  · next h =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact (loInv_iter h.2 _ _ (loInv_init P G) _).2 0 _ _ h.1
      (DConf.ofConcrete_rel prm.cap pc regs [])
  · simp

/-- The mass from the start of a run that gets to `c` without reading is the mass at `c`. -/
theorem hmass_start_of_next {P : Program} {j : Nat} {c : Config}
    (hj : run P j (P.start []) = .next c) (hc : c.input = []) :
    hmass P (P.start []) = hmass P c := by
  classical
  unfold hmass hmassOf
  refine tsum_congr fun x => ?_
  have hj' : run P j ((P.start []).app x) = .next { c with input := x } := by
    rw [run_app P x j _ (by simp [hj]), hj]
    cases c
    simp only at hc
    subst hc
    rfl
  have e : ({ P.start [] with input := x } : Config) = (P.start []).app x := by
    simp [Program.start, Config.app]
  rw [e]
  exact if_congr (haltsFrom_iff_of_next hj') rfl rfl

theorem qOf_check (prm : DBParams) (B : List Instr) :
    qOf prm B = 0 ∨ (B.all fun i => i.regsBelow (progQ B).nregs && i != .halt) = true := by
  unfold qOf
  simp only
  split
  · next h => exact .inr h
  · exact .inl rfl

theorem progQ_body (B : List Instr) : (progQ B).body.toList = B.reverse ++ [.halt] := by
  simp [progQ]

/-- **`qOf` is sound**: a lower bound on `potD` times the halting mass of `Q` from its start. -/
theorem qOf_sound (prm : DBParams) (B : List Instr) :
    (qOf prm B : ℝ≥0∞) ≤ potD * hmass (progQ B) ((progQ B).start []) := by
  classical
  unfold qOf
  simp only
  split
  · split
    · next hh =>
      obtain ⟨j, hj⟩ := Outcome.holds_of_eq hh
      have h1 : 1 ≤ hmass (progQ B) ((progQ B).start []) := by
        unfold hmass hmassOf
        refine le_trans ?_ (le_tsum _ [])
        have : HaltsFrom (progQ B) { (progQ B).start [] with input := [] } := ⟨j, hj⟩
        simp [this, weight]
      calc (potD : ℝ≥0∞) = potD * 1 := by simp
        _ ≤ _ := by gcongr
    · next c hc =>
      obtain ⟨j, hj, hs⟩ := Outcome.holds_of_eq hc
      rw [hmass_start_of_next hj (step_eof_input hs)]
      split
      · next hne =>
        have hsize : (progQ B).body.size = B.length + 1 := by simp [progQ]
        have hlast : (progQ B).body[B.length]? = some .halt := by
          rw [← Array.getElem?_toList, progQ_body, List.getElem?_append_right (by simp)]
          simp
        have hlt : c.pc < (progQ B).body.size := by
          unfold step at hs
          split at hs
          · cases hs
          · next h => exact (Array.getElem?_eq_some_iff.mp h).1
        have hR : ∀ i, c.pc ≤ i → ∀ ins, (progQ B).body[i]? = some ins → ins.isEq = false := by
          intro i hi ins h
          have hm : ins ∈ (progQ B).body.toList.drop c.pc := by
            rw [List.mem_iff_getElem?]
            refine ⟨i - c.pc, ?_⟩
            rw [List.getElem?_drop, Nat.add_sub_cancel' hi, Array.getElem?_toList, h]
          simpa using List.all_eq_true.mp hne ins hm
        rw [hmass_straight_one hsize hlast hR (B.length - c.pc) c (by omega) (Nat.le_refl _)]
        simp
      · exact dataLo_sound _ _ _ _
    · simp
  · simp

/-! ## The straight-line mass below a text prefix -/

/-- The finished instructions of `s` are `B` followed by instructions without `=`. -/
def SLFrom (B : List Instr) (s : PState) : Prop := ∃ R, s.done = R ++ B ∧ ∀ i ∈ R, i.isEq = false

/-- `q` is a lower bound on `potD` times the halting mass of `B %` with `n` registers, and is `0`
unless `B` writes only registers below `n` and has no `%`. -/
def QSound (B : List Instr) (n q : Nat) : Prop :=
  (q : ℝ≥0∞) ≤ potD * hmass (progQN B n) ((progQN B n).start []) ∧
    (q = 0 ∨ ∀ i ∈ B, i.writesBelow n = true ∧ i ≠ .halt)

theorem qOf_qsound (prm : DBParams) (B : List Instr) : QSound B (regsNeeded B) (qOf prm B) := by
  refine ⟨qOf_sound prm B, ?_⟩
  rcases qOf_check prm B with h | h
  · exact .inl h
  · refine .inr fun i hi => ?_
    have := List.all_eq_true.mp h i hi
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    exact ⟨Instr.writesBelow_of_regsBelow this.1, this.2⟩

/-- **`qOfN` is sound**: a lower bound on `potD` times the halting mass of `B %` with `n`
registers, as `qOf_sound`. -/
theorem qOfN_sound (prm : DBParams) (n : Nat) (B : List Instr) :
    (qOfN prm n B : ℝ≥0∞) ≤ potD * hmass (progQN B n) ((progQN B n).start []) := by
  classical
  unfold qOfN
  simp only
  split
  · split
    · next hh =>
      obtain ⟨j, hj⟩ := Outcome.holds_of_eq hh
      have h1 : 1 ≤ hmass (progQN B n) ((progQN B n).start []) := by
        unfold hmass hmassOf
        refine le_trans ?_ (le_tsum _ [])
        have : HaltsFrom (progQN B n) { (progQN B n).start [] with input := [] } := ⟨j, hj⟩
        simp [this, weight]
      calc (potD : ℝ≥0∞) = potD * 1 := by simp
        _ ≤ _ := by gcongr
    · next c hc =>
      obtain ⟨j, hj, hs⟩ := Outcome.holds_of_eq hc
      rw [hmass_start_of_next hj (step_eof_input hs)]
      split
      · next hne =>
        have hbody : (progQN B n).body.toList = B.reverse ++ [.halt] := by simp [progQN]
        have hsize : (progQN B n).body.size = B.length + 1 := by simp [progQN]
        have hlast : (progQN B n).body[B.length]? = some .halt := by
          rw [← Array.getElem?_toList, hbody, List.getElem?_append_right (by simp)]
          simp
        have hlt : c.pc < (progQN B n).body.size := by
          unfold step at hs
          split at hs
          · cases hs
          · next h => exact (Array.getElem?_eq_some_iff.mp h).1
        have hR : ∀ i, c.pc ≤ i → ∀ ins, (progQN B n).body[i]? = some ins → ins.isEq = false := by
          intro i hi ins h
          have hm : ins ∈ (progQN B n).body.toList.drop c.pc := by
            rw [List.mem_iff_getElem?]
            refine ⟨i - c.pc, ?_⟩
            rw [List.getElem?_drop, Nat.add_sub_cancel' hi, Array.getElem?_toList, h]
          simpa using List.all_eq_true.mp hne ins hm
        rw [hmass_straight_one hsize hlast hR (B.length - c.pc) c (by omega) (Nat.le_refl _)]
        simp
      · exact dataLo_sound _ _ _ _
    · simp
  · simp

theorem qOfN_qsound (prm : DBParams) (n : Nat) (B : List Instr) : QSound B n (qOfN prm n B) := by
  refine ⟨qOfN_sound prm n B, ?_⟩
  unfold qOfN
  simp only
  split
  · next h =>
    refine .inr fun i hi => ?_
    have := List.all_eq_true.mp h i hi
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    refine ⟨?_, this.2⟩
    rcases this.1 with h1 | h1
    · cases i <;> simp_all [Instr.isEq, Instr.writesBelow]
    · exact Instr.writesBelow_of_regsBelow h1
  · exact .inl rfl

/-- The bound `eqQF` keeps `QSound`. -/
theorem eqQF_qsound (prm : DBParams) (full : Bool) {n e : Nat} {B : List Instr}
    (he : QSound B n e) : QSound B n (eqQF prm full n e B) := by
  unfold eqQF
  split
  · rcases le_total e (qOfN prm n B) with h | h
    · rw [max_eq_right h]; exact qOfN_qsound prm n B
    · rw [max_eq_left h]; exact he
  · exact he

/-- `F` bounds the straight-line mass below every text prefix whose finished code extends `B`
and that has at least `n` registers, given a lower bound `q` on the halting mass of `B %` with
`n` registers (`QSound`). -/
def LoSoundN (B : List Instr) (n q : Nat) (F : Array Nat) : Prop :=
  ∀ p s, OpenText p s → SLFrom B s → n ≤ s.nregs →
      weight p * ((q * slAt F s : Nat) : ℝ≥0∞) ≤ tailOf Halts p * (potD * potD)

/-- `LoSoundN` with the registers of `Q = B %`. -/
abbrev LoSound (B : List Instr) (q : Nat) (F : Array Nat) : Prop := LoSoundN B (regsNeeded B) q F

theorem loSound_zero (B : List Instr) (n q : Nat) :
    LoSoundN B n q (Array.replicate keyCount 0) := by
  intro p s ho _ _
  have : slAt (Array.replicate keyCount 0) s = 0 := by
    unfold slAt
    rcases hs : s.mode with _ | ⟨op, args, tok⟩ | bits
    · simp only
      split <;> simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split <;> rfl
    · cases op <;> simp only <;> split <;>
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] <;> split <;> rfl
    · exact absurd hs (ho.mode_ne bits)
  simp [this]

theorem feed_data {s t : PState} {c : Code} (h : feed s c = some t) {bits : List Bool}
    (hb : t.mode = .data bits) : ∃ l, t.done = .halt :: l := by
  have hst : ∀ {u v : PState}, u.start c = some v → v.mode = .data bits →
      ∃ l, v.done = .halt :: l := by
    intro u v hv hvb
    rcases PState.start_cases hv with rfl | ⟨op, rfl⟩
    · exact ⟨_, rfl⟩
    · simp at hvb
  rcases feed_cases h with ⟨-, h⟩ | ⟨_, _, _, _, ⟨s1, -, h⟩ | ⟨-, hk⟩⟩
  · exact hst h hb
  · exact hst h hb
  · exact absurd hb (feed_ops_mode hk bits)

theorem slStep_getD {F : Array Nat} {i : Nat} (h : i < keyCount) :
    (slStep F).getD i 0 = slNext F (PState.ofIdx i) / 16 := by
  simp [slStep, Array.getD_eq_getD_getElem?, h]

theorem slStep_kidx {F : Array Nat} {s : PState} (hwf : s.WF) {i : Nat} (h : s.kidx = some i) :
    (slStep F).getD i 0 * 16 ≤ slNext F s := by
  obtain ⟨hi, hk⟩ := PState.ofIdx_kidx h
  rw [slStep_getD hi, hk, slNext_key F hwf]
  exact Nat.div_mul_le_self _ _

theorem slStep_le {F : Array Nat} {s : PState} (hwf : s.WF) (hm : ∀ bits, s.mode ≠ .data bits) :
    slAt (slStep F) s * 16 ≤ slNext F s := by
  have gen : (match s.kidx with
      | some i => (slStep F).getD i 0
      | none => 0) * 16 ≤ slNext F s := by
    cases h : s.kidx with
    | none => simp
    | some i => exact slStep_kidx hwf h
  unfold slAt
  rcases hs : s.mode with _ | ⟨op, args, tok⟩ | bits
  · exact gen
  · cases op
    · simp
    all_goals exact gen
  · exact absurd hs (hm bits)

/-- A list `a :: l` that splits as `R ++ B` with `a ∉ B` has `R` starting with `a`. -/
private theorem eq_cons_of_cons_eq_append {α : Type} {a : α} {l R B : List α} (h : a :: l = R ++ B)
    (ha : a ∉ B) : ∃ R', R = a :: R' := by
  cases R with
  | nil =>
    rw [List.nil_append] at h
    exact absurd (h ▸ List.mem_cons_self) ha
  | cons b R' =>
    simp only [List.cons_append, List.cons.injEq] at h
    exact ⟨R', by rw [h.1]⟩

/-- **The child of `slSound_step` that ends the text with `%`**: the program `t.done` with no
data halts with at least the mass of `Q = B %`. -/
theorem slChild_data {B : List Instr} {n q : Nat} {F : Array Nat} (hq : QSound B n q)
    {p : Word} {s t : PState} {c : Code} (hpc : parse (p ++ c.toBits) = some ⟨t, 0, 0⟩)
    (hf : feed s c = some t) (hb : t.mode = .data []) (hsl : SLFrom B t)
    (hn : n ≤ t.nregs) :
    weight (p ++ c.toBits) * ((q * slAt F t : Nat) : ℝ≥0∞) ≤
      tailOf Halts (p ++ c.toBits) * (potD * potD) := by
  have hsl0 : slAt F t = potD := by simp [slAt, hb]
  rw [hsl0]
  rcases hq.2 with hq0 | hBc
  · simp [hq0]
  obtain ⟨l, hl⟩ := feed_data hf hb
  set P : Program := ⟨t.done.reverse.toArray, t.nregs⟩ with hP
  have hdec : decode (p ++ c.toBits) = some (P, []) := by
    simp [decode, hpc, PState.finish, hb, hP]
  have htail := tailOf_eq_hmass hdec (j := 0) (c := P.start []) rfl rfl
  obtain ⟨R1, hR1, hR1e⟩ := hsl
  have hnoh : Instr.halt ∉ B := fun hm' => (hBc _ hm').2 rfl
  obtain ⟨R2, rfl⟩ := eq_cons_of_cons_eq_append (hl ▸ hR1) hnoh
  have hmono := hmass_straight (Bl := B.reverse) (Rl := (Instr.halt :: R2).reverse)
    (n := n) (P := P)
    (by simp [hP, hR1]) (by simpa [hP] using hn)
    (fun i hi => (hBc i (List.mem_reverse.mp hi)).1)
    (fun i hi => hR1e i (List.mem_reverse.mp hi)) (by simp)
  have hQ : progQN B n = ⟨(B.reverse ++ [Instr.halt]).toArray, n⟩ := by
    simp [progQN]
  rw [← hQ] at hmono
  rw [htail]
  calc weight (p ++ c.toBits) * ((q * potD : Nat) : ℝ≥0∞)
      = weight (p ++ c.toBits) * (q : ℝ≥0∞) * potD := by push_cast; ring
    _ ≤ weight (p ++ c.toBits) * (potD * hmass P (P.start [])) * potD := by
        gcongr; exact hq.1.trans (by gcongr)
    _ = _ := by ring

/-- One round of `slStep` keeps the bound: the straight-line mass satisfies the equations that
the round rounds down. -/
theorem slSound_step {B : List Instr} {n q : Nat} {F : Array Nat} (hq : QSound B n q)
    (h : LoSoundN B n q F) : LoSoundN B n q (slStep F) := by
  intro p s ho hsl hn
  have hwf : s.WF := parse_wf ho.parse_eq
  by_cases heq : ∃ args tok, s.mode = .ops .eq args tok
  · obtain ⟨args, tok, he⟩ := heq
    have : slAt (slStep F) s = 0 := by simp [slAt, he]
    simp [this]
  have hne : ∀ args tok, s.mode ≠ .ops .eq args tok := fun a t he => heq ⟨a, t, he⟩
  obtain ⟨R, hR, hRe⟩ := hsl
  -- One child.
  have hc : ∀ c : Code, weight (p ++ c.toBits) *
      ((q * (match feed s c with | none => 0 | some t => slAt F t) : Nat) : ℝ≥0∞) ≤
      tailOf Halts (p ++ c.toBits) * (potD * potD) := by
    intro c
    have hpc := ho.parse_code c
    cases hf : feed s c with
    | none => simp
    | some t =>
      rw [hf] at hpc
      simp only
      obtain ⟨⟨R0, hR0, hR0e⟩, hdata⟩ := feed_straight hf hne
      have hsl' : SLFrom B t := ⟨R0 ++ R, by rw [hR0, hR, List.append_assoc], fun i hi => by
        rcases List.mem_append.mp hi with hi | hi
        · exact hR0e i hi
        · exact hRe i hi⟩
      have hn' : n ≤ t.nregs := le_trans hn (feed_ext hf).2
      by_cases hd : ∃ bits, t.mode = .data bits
      · obtain ⟨bits, hb⟩ := hd
        have hb0 := hdata bits hb
        subst hb0
        exact slChild_data hq (by simpa using hpc) hf hb hsl' hn'
      · simp only [not_exists] at hd
        exact h _ _ ⟨by simpa using hpc, hd⟩ hsl' hn'
  refine le_tailOf_mul_of_codes _ (tailOf_eq_codes ho) hc ?_
  have hcast : ((List.finRange 16).map fun c => ((q * (match feed s c with
      | none => 0 | some t => slAt F t) : Nat) : ℝ≥0∞)).sum = (q : ℝ≥0∞) * slNext F s := by
    rw [slNext, cast_foldr, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    push_cast
    rfl
  rw [hcast]
  calc 16 * ((q * slAt (slStep F) s : Nat) : ℝ≥0∞)
      = (q : ℝ≥0∞) * ((slAt (slStep F) s * 16 : Nat) : ℝ≥0∞) := by push_cast; ring
    _ ≤ (q : ℝ≥0∞) * slNext F s := by gcongr; exact slStep_le hwf ho.mode_ne

theorem slSound_iter {B : List Instr} {n q : Nat} (hq : QSound B n q) :
    ∀ k F, LoSoundN B n q F → LoSoundN B n q (slIter k F) := by
  intro k
  induction k with
  | zero => exact fun _ h => h
  | succ k ih =>
    intro F h
    -- Structural recursion or `rw [slIter]` here makes the kernel check very slow;
    -- `eq_def` doesn't.
    rw [show slIter (k + 1) F = slIter k (slStep F) from slIter.eq_def _ _]
    exact ih _ (slSound_step hq h)

/-- `slTable` bounds the straight-line mass for every finished code `B`, register count `n` and
lower bound `q` on the halting mass of `B %` (`QSound`). -/
theorem slTable_loSoundN {B : List Instr} {n q : Nat} (hq : QSound B n q) :
    LoSoundN B n q slTable := by
  unfold slTable
  exact slSound_iter hq slRounds _ (loSound_zero B n q)

theorem slTable_loSound (prm : DBParams) (B : List Instr) : LoSound B (qOf prm B) slTable :=
  slTable_loSoundN (qOf_qsound prm B)

/-- **The lower bound on open text.** For any table `F` that bounds the straight-line mass for
every finished code (`LoSound`), the words extending a text prefix `p` at a symbol boundary
weigh at least `2^{-|p|} · potLoWith F prm s / potD`. -/
theorem tailOf_ge_potLoWith {F : Array Nat} {prm : DBParams}
    (hF : ∀ B, LoSound B (qOf prm B) F) {p : Word} {s : PState} (ho : OpenText p s) :
    weight p * potLoWith F prm s ≤ tailOf Halts p * potD := by
  unfold potLoWith potLoQ
  simp only
  split
  · simp
  split
  · next hn =>
    have hL := hF s.done p s ho ⟨[], by simp, by simp⟩ hn
    have hD0 : (potD : ℝ≥0∞) ≠ 0 := by simp [potD]
    have hDt : (potD : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    refine (ENNReal.mul_le_mul_iff_left hD0 hDt).mp ?_
    calc weight p * ((qOf prm s.done * slAt F s / potD : Nat) : ℝ≥0∞) * potD
        = weight p * (((qOf prm s.done * slAt F s / potD * potD : Nat)) : ℝ≥0∞) := by
          push_cast; ring
      _ ≤ weight p * ((qOf prm s.done * slAt F s : Nat) : ℝ≥0∞) := by
          have h := Nat.div_mul_le_self (qOf prm s.done * slAt F s) potD
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) bot_le
      _ ≤ tailOf Halts p * (potD * potD) := hL
      _ = _ := by ring
  · simp

/-- `tailOf_ge_potLoWith` for the table `slTable`. -/
theorem tailOf_ge_potLo {prm : DBParams} {p : Word} {s : PState} (ho : OpenText p s) :
    weight p * potLoWith slTable prm s ≤ tailOf Halts p * potD :=
  tailOf_ge_potLoWith (slTable_loSound prm) ho

end Chaitin.U2
