import Chaitin.U2.DataBoundSound
import Chaitin.U2.TextDeadSound
import Chaitin.U2.StraightLine

/-!
# Soundness of the lower bound on unfinished U2 text

* `PState.ofIdx_kidx`: the key with index `i` is `PState.ofIdx i`.
* `slNext_key`: by `feed_map_key` (`Chaitin.U2.FeedFacts`), `slNext` at a well-formed state is
  `slNext` at its key.
* `feed_straight`: after a symbol outside `=`, the finished code grows only by instructions
  without `=`; with `hmass_straight` (`Chaitin.U2.StraightLine`) the completions halt with at
  least the mass of `B %`.
* `qOf_sound`, `slSound_iter`, `tailOf_ge_potLo`: the lower bound, used by the combined
  explorer (`Chaitin.U2.omega2_bounds`).
-/

open scoped ENNReal

namespace Chaitin.U2

/-! ## Keys from their index -/

theorem Tok.ofIdx_idx {tok : Tok} {t : Nat} (h : tok.idx = some t) :
    t < toksPerSlot ∧ Tok.ofIdx t = tok.key := by
  cases tok with
  | none =>
    simp only [Tok.idx, Option.some.injEq] at h; subst h; simp [Tok.ofIdx, Tok.key, toksPerSlot]
  | name v =>
    simp only [Tok.idx] at h
    split at h
    · next hv =>
      simp only [Option.some.injEq] at h; subst h
      refine ⟨by simp [toksPerSlot]; omega, ?_⟩
      simp [Tok.ofIdx, Tok.key, show v + 1 ≤ 10 by omega]
    · cases h
  | num n z =>
    simp only [Tok.idx, Option.some.injEq] at h; subst h
    cases z <;> simp [Tok.ofIdx, Tok.key, toksPerSlot]

theorem Op.ofIdx_idx (op : Op) : Op.ofIdx op.idx = op := by cases op <;> rfl

theorem Op.idx_lt (op : Op) : op.idx < 4 := by cases op <;> simp [Op.idx]

theorem Mode.ofIdx_idx {m : Mode} {j : Nat} (h : m.idx = some j) :
    j < modesPerRegs ∧ Mode.ofIdx j = m.key := by
  cases m with
  | idle =>
    simp only [Mode.idx, Option.some.injEq] at h; subst h; simp [Mode.ofIdx, Mode.key, modesPerRegs]
  | data => simp [Mode.idx] at h
  | ops op args tok =>
    simp only [Mode.idx] at h
    split at h
    · next hl =>
      cases ht : tok.idx with
      | none => rw [ht] at h; cases h
      | some t =>
        rw [ht] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨htl, hto⟩ := Tok.ofIdx_idx ht
        have ho := op.idx_lt
        refine ⟨by
          rw [show modesPerRegs = 157 from rfl, show toksPerSlot = 13 from rfl] at *; omega, ?_⟩
        have ht13 : t < 13 := htl
        have e1 : (1 + (op.idx * 3 + args.length) * 13 + t - 1) / (3 * 13) = op.idx := by omega
        have e2 : (1 + (op.idx * 3 + args.length) * 13 + t - 1) / 13 % 3 = args.length := by omega
        have e3 : (1 + (op.idx * 3 + args.length) * 13 + t - 1) % 13 = t := by omega
        have hne : (1 + (op.idx * 3 + args.length) * 13 + t = 0) = False := by
          apply propext; constructor <;> intro h <;> [omega; exact h.elim]
        simp only [Mode.ofIdx, show toksPerSlot = 13 from rfl, hne, ite_false, Mode.key, e1, e2,
          e3, Op.ofIdx_idx, hto]
    · cases h

/-- The key with index `i` is `PState.ofIdx i`. -/
theorem PState.ofIdx_kidx {s : PState} {i : Nat} (h : s.kidx = some i) :
    i < keyCount ∧ PState.ofIdx i = s.key := by
  unfold PState.kidx at h
  split at h
  · next hn =>
    cases hm : s.mode.idx with
    | none => rw [hm] at h; cases h
    | some j =>
      rw [hm] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨hj, hk⟩ := Mode.ofIdx_idx hm
      simp only [modesPerRegs] at hj
      refine ⟨by simp [keyCount, modesPerRegs]; omega, ?_⟩
      simp only [PState.ofIdx, PState.key, modesPerRegs]
      rw [show (s.nregs * 157 + j) / 157 = s.nregs by omega,
        show (s.nregs * 157 + j) % 157 = j by omega]
      rw [hk]
  · cases h

/-! ## `slNext` on keys -/

theorem slAt_key (F : Array Nat) (s : PState) : slAt F s.key = slAt F s := by
  unfold slAt
  rw [PState.kidx_key]
  rcases hm : s.mode with _ | ⟨op, args, tok⟩ | bits
  · simp [PState.key, hm, Mode.key]
  · cases op <;> simp [PState.key, hm, Mode.key]
  · simp [PState.key, hm, Mode.key]

theorem slAt_map_key (F : Array Nat) (o : Option PState) :
    (match o with | none => 0 | some s' => slAt F s') =
      (match o.map PState.key with | none => 0 | some s' => slAt F s') := by
  cases o <;> simp [slAt_key]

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
  rcases l with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, l⟩⟩⟩⟩ <;> cases op <;> (try cases a1) <;>
    (try cases a2) <;> (try cases a3) <;>
    simp only [Op.build, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    simp_all [Instr.isEq]

/-- `t` adds only instructions without `=` to `s`, or `%`; after `%`, no data yet. -/
theorem feed_straight {s t : PState} {c : Code} (h : feed s c = some t)
    (hne : ∀ args tok, s.mode ≠ .ops .eq args tok) :
    (∃ R, t.done = R ++ s.done ∧ ∀ i ∈ R, i.isEq = false) ∧
      ∀ bits, t.mode = .data bits → bits = [] := by
  have hst : ∀ {u v : PState}, u.start c = some v →
      (∃ R, v.done = R ++ u.done ∧ ∀ i ∈ R, i.isEq = false) ∧
        ∀ bits, v.mode = .data bits → bits = [] := by
    intro u v hv
    unfold PState.start at hv
    split at hv
    · cases hv
      exact ⟨⟨[.halt], rfl, by simp [Instr.isEq]⟩, fun bits hb => by simp at hb; simp [hb]⟩
    · cases ho : opOf c <;>
        simp only [ho, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hv
      subst hv
      exact ⟨⟨[], rfl, by simp⟩, fun bits hb => by simp at hb⟩
  rcases hm : s.mode with _ | ⟨op, args, tok⟩ | bits
  · unfold feed at h; rw [hm] at h; exact hst h
  · have hop : op ≠ .eq := fun he => hne args tok (he ▸ hm)
    rcases feed_ops hm h with ⟨s1, hcl, h⟩ | ⟨hd, hk⟩
    · obtain ⟨⟨R, hR, hRe⟩, hb⟩ := hst h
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
  · simp [feed, hm] at h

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
    exact (loInv_iter h.2 _ _ (loInv_init P G)).2 0 _ _ h.1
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
  · have ho := outcome_holds (progQ B) qFuel []
    split
    · next hh =>
      rw [hh] at ho
      obtain ⟨j, hj⟩ := ho
      have h1 : 1 ≤ hmass (progQ B) ((progQ B).start []) := by
        unfold hmass hmassOf
        refine le_trans ?_ (le_tsum _ [])
        have : HaltsFrom (progQ B) { (progQ B).start [] with input := [] } := ⟨j, hj⟩
        simp [this, weight]
      calc (potD : ℝ≥0∞) = potD * 1 := by simp
        _ ≤ _ := by gcongr
    · next c hc =>
      rw [hc] at ho
      obtain ⟨j, hj, hs⟩ := ho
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

/-- `F` bounds the straight-line mass below every text prefix whose finished code extends `B`,
given a lower bound `q` on the halting mass of `Q = B %`. -/
def LoSound (B : List Instr) (q : Nat) (F : Array Nat) : Prop :=
  ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) → SLFrom B s →
    regsNeeded B ≤ s.nregs →
      weight p * ((q * slAt F s : Nat) : ℝ≥0∞) ≤ tailOf Halts p * (potD * potD)

theorem loSound_zero (B : List Instr) (q : Nat) : LoSound B q (Array.replicate keyCount 0) := by
  intro p s _ hm _ _
  have : slAt (Array.replicate keyCount 0) s = 0 := by
    unfold slAt
    rcases hs : s.mode with _ | ⟨op, args, tok⟩ | bits
    · simp only
      split <;> simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split <;> rfl
    · cases op <;> simp only <;> split <;>
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] <;> split <;> rfl
    · exact absurd hs (hm bits)
  simp [this]

theorem feed_data {s t : PState} {c : Code} (h : feed s c = some t) {bits : List Bool}
    (hb : t.mode = .data bits) : ∃ l, t.done = .halt :: l := by
  have hst : ∀ {u v : PState}, u.start c = some v → v.mode = .data bits →
      ∃ l, v.done = .halt :: l := by
    intro u v hv hvb
    unfold PState.start at hv
    split at hv
    · cases hv; exact ⟨_, rfl⟩
    · cases ho : opOf c <;>
        simp only [ho, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hv
      subst hv; simp at hvb
  rcases hm : s.mode with _ | ⟨op, args, tok⟩ | bits'
  · unfold feed at h; rw [hm] at h; exact hst h hb
  · rcases feed_ops hm h with ⟨s1, -, h⟩ | ⟨-, hk⟩
    · exact hst h hb
    · exact absurd hb (feed_ops_mode hk bits)
  · simp [feed, hm] at h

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

/-- One round of `slStep` keeps the bound: the straight-line mass satisfies the equations that
the round rounds down. -/
theorem slSound_step {B : List Instr} {q : Nat} {F : Array Nat}
    (hq : (q : ℝ≥0∞) ≤ potD * hmass (progQ B) ((progQ B).start []))
    (hB : q = 0 ∨ (B.all fun i => i.regsBelow (progQ B).nregs && i != .halt) = true)
    (h : LoSound B q F) : LoSound B q (slStep F) := by
  intro p s hp hm hsl hn
  have hwf : s.WF := parse_wf hp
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
    have hpc := parse_append_code hp hm c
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
      have hn' : regsNeeded B ≤ t.nregs := le_trans hn (feed_ext hf).2
      by_cases hd : ∃ bits, t.mode = .data bits
      · obtain ⟨bits, hb⟩ := hd
        have hb0 := hdata bits hb
        subst hb0
        have hsl0 : slAt F t = potD := by simp [slAt, hb]
        rw [hsl0]
        rcases hB with hq0 | hBc
        · simp [hq0]
        obtain ⟨l, hl⟩ := feed_data hf hb
        set P : Program := ⟨t.done.reverse.toArray, t.nregs⟩ with hP
        have hdec : decode (p ++ c.toBits) = some (P, []) := by
          simp [decode, hpc, PState.finish, hb, hP]
        have htail := tailOf_eq_hmass hdec (j := 0) (c := P.start []) rfl rfl
        -- `t.done = halt :: l = R1 ++ B` with `R1` starting with `%`.
        obtain ⟨R1, hR1, hR1e⟩ := hsl'
        have hnoh : Instr.halt ∉ B := by
          intro hm'
          have := List.all_eq_true.mp hBc _ hm'
          simp at this
        obtain ⟨R2, rfl⟩ : ∃ R2, R1 = .halt :: R2 := by
          cases R1 with
          | nil =>
            rw [hl] at hR1; simp only [List.nil_append] at hR1
            exact absurd (hR1 ▸ List.mem_cons_self) hnoh
          | cons a R2 =>
            rw [hl] at hR1; simp only [List.cons_append, List.cons.injEq] at hR1
            exact ⟨R2, by rw [hR1.1]⟩
        have hmono := hmass_straight (Bl := B.reverse) (Rl := (Instr.halt :: R2).reverse)
          (n := regsNeeded B) (P := P)
          (by simp [hP, hR1]) (by simpa [hP] using hn')
          (fun i hi => by
            have := List.all_eq_true.mp hBc i (List.mem_reverse.mp hi)
            simp only [Bool.and_eq_true] at this
            exact this.1)
          (fun i hi => hR1e i (List.mem_reverse.mp hi)) (by simp)
        have hQ : progQ B = ⟨(B.reverse ++ [Instr.halt]).toArray, regsNeeded B⟩ := by
          simp [progQ]
        rw [← hQ] at hmono
        rw [htail]
        calc weight (p ++ c.toBits) * ((q * potD : Nat) : ℝ≥0∞)
            = weight (p ++ c.toBits) * (q : ℝ≥0∞) * potD := by push_cast; ring
          _ ≤ weight (p ++ c.toBits) * (potD * hmass P (P.start [])) * potD := by
              gcongr; exact hq.trans (by gcongr)
          _ = _ := by ring
      · simp only [not_exists] at hd
        exact h _ _ (by simpa using hpc) hd hsl' hn'
  -- The sum.
  have h16 : (2 : ℝ≥0∞)⁻¹ ^ 4 * 16 = 1 := by
    rw [show (16 : ℝ≥0∞) = 2 ^ 4 by norm_num, mul_comm]; exact pow_mul_inv_pow 4
  have hle := slStep_le (F := F) hwf hm
  rw [tailOf_eq_codes hp hm, ← List.sum_map_mul_right]
  have hsum := List.sum_le_sum (l := List.finRange 16) fun c _ => hc c
  refine le_trans ?_ hsum
  simp only [weight_append_code, mul_assoc]
  rw [List.sum_map_mul_left, List.sum_map_mul_left]
  gcongr
  have hcast : ((List.finRange 16).map fun c => ((q * (match feed s c with
      | none => 0 | some t => slAt F t) : Nat) : ℝ≥0∞)).sum = (q : ℝ≥0∞) * slNext F s := by
    rw [slNext, cast_foldr, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    push_cast
    rfl
  rw [hcast]
  calc ((q * slAt (slStep F) s : Nat) : ℝ≥0∞)
      = (q : ℝ≥0∞) * (2⁻¹ ^ 4 * 16 * slAt (slStep F) s) := by rw [h16]; push_cast; ring
    _ = 2⁻¹ ^ 4 * ((q : ℝ≥0∞) * ((slAt (slStep F) s * 16 : Nat) : ℝ≥0∞)) := by push_cast; ring
    _ ≤ 2⁻¹ ^ 4 * ((q : ℝ≥0∞) * slNext F s) := by gcongr

theorem slSound_iter {B : List Instr} {q : Nat}
    (hq : (q : ℝ≥0∞) ≤ potD * hmass (progQ B) ((progQ B).start []))
    (hB : q = 0 ∨ (B.all fun i => i.regsBelow (progQ B).nregs && i != .halt) = true) :
    ∀ n F, LoSound B q F → LoSound B q (slIter n F) := by
  intro n
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro F h
    -- Structural recursion or `rw [slIter]` here makes the kernel check very slow;
    -- `eq_def` doesn't.
    rw [show slIter (n + 1) F = slIter n (slStep F) from slIter.eq_def _ _]
    exact ih _ (slSound_step hq hB h)

/-- **The lower bound on open text.** For every number of rounds `n`, the words extending a text
prefix `p` at a symbol boundary weigh at least `2^{-|p|} · potLoWith F prm s / potD`, with `F`
the table after `n` rounds. -/
theorem tailOf_ge_potLoWith (n : Nat) (prm : DBParams) {p : Word} {s : PState}
    (hp : parse p = some ⟨s, 0, 0⟩) (hm : ∀ bits, s.mode ≠ .data bits) :
    weight p * potLoWith (slIter n (Array.replicate keyCount 0)) prm s ≤ tailOf Halts p * potD := by
  set F := slIter n (Array.replicate keyCount 0)
  unfold potLoWith potLoQ
  simp only
  split
  · simp
  split
  · next hn =>
    have hL := slSound_iter (qOf_sound prm s.done) (qOf_check prm s.done) n _
      (loSound_zero s.done (qOf prm s.done)) p s hp hm ⟨[], by simp, by simp⟩ hn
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
theorem tailOf_ge_potLo {prm : DBParams} {p : Word} {s : PState}
    (hp : parse p = some ⟨s, 0, 0⟩) (hm : ∀ bits, s.mode ≠ .data bits) :
    weight p * potLoWith slTable prm s ≤ tailOf Halts p * potD :=
  tailOf_ge_potLoWith slRounds prm hp hm

end Chaitin.U2
