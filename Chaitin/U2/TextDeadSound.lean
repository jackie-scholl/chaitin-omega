import Chaitin.U2.PotentialSound
import Chaitin.U2.TextDead

/-!
# Soundness of the dead check on unfinished text

* `done_prefix_body`: the finished instructions of a text prefix start the body of every
  program that completes it, and its register count is at most the program's.
* `tsucc_dsucc`: on such a program, `tsucc` on the finished body is `dsucc` on the program, for
  the abstract configuration padded with `exact 0` registers (`DConf.pad`); so `dsucc_sound`
  covers it.
* `textDead_sound`: if `textDead T budget s` holds, no word whose parse passes through `s`
  halts, and `tailOf_textDead`: the mass below it is 0.
* `exploreTPX_sound` and `omega2_bounds_potX`: the explorer with a sound text check.
-/

open scoped ENNReal

namespace Chaitin.U2

/-! ## The parser only appends finished instructions -/

/-- `t` comes after `s` in a parse: its finished instructions extend those of `s`, and it has at
least as many registers. -/
def PState.Ext (s t : PState) : Prop := (∃ l, t.done = l ++ s.done) ∧ s.nregs ≤ t.nregs

theorem PState.Ext.refl (s : PState) : s.Ext s := ⟨⟨[], rfl⟩, Nat.le_refl _⟩

theorem PState.Ext.trans {s t u : PState} (h1 : s.Ext t) (h2 : t.Ext u) : s.Ext u := by
  obtain ⟨⟨l1, e1⟩, n1⟩ := h1
  obtain ⟨⟨l2, e2⟩, n2⟩ := h2
  exact ⟨⟨l2 ++ l1, by rw [e2, e1, List.append_assoc]⟩, Nat.le_trans n1 n2⟩

theorem finishTok_nregs {n : Nat} {tok : Tok} {a : Arg} {n' : Nat}
    (h : finishTok n tok = some (a, n')) : n ≤ n' := by
  cases tok with
  | none => simp [finishTok] at h
  | name v =>
    simp only [finishTok, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    split <;> omega
  | num k z =>
    simp only [finishTok, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact Nat.le_refl _

theorem start_ext {s t : PState} {c : Code} (h : s.start c = some t) : s.Ext t := by
  unfold PState.start at h
  split at h
  · cases h; exact ⟨⟨[.halt], rfl⟩, Nat.le_refl _⟩
  · cases ho : opOf c <;> simp [ho] at h
    subst h
    exact PState.Ext.refl _

theorem close_ext {s t : PState} (h : s.close = some t) : s.Ext t := by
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
        simp [hb] at h
        subst h
        exact ⟨⟨[i], rfl⟩, finishTok_nregs ha⟩
  · cases h

theorem feed_ext {s t : PState} {c : Code} (h : feed s c = some t) : s.Ext t := by
  unfold feed at h
  split at h
  · cases h
  · exact start_ext h
  · next op args tok _ =>
    dsimp only at h
    split at h
    · split at h
      · split at h
        · cases h; exact PState.Ext.refl _
        · cases h
      · cases h
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h; exact PState.Ext.refl _
          · split at h
            · cases h
            · cases h; exact PState.Ext.refl _
          · cases h
      · split at h
        · split at h
          · next a n hf =>
            split at h
            · cases h; exact ⟨⟨[], rfl⟩, finishTok_nregs hf⟩
            · cases h
          · cases h
        · cases hcl : s.close with
          | none => simp [hcl] at h
          | some s1 =>
            simp only [hcl, Option.bind_eq_bind, Option.bind_some] at h
            exact (close_ext hcl).trans (start_ext h)

theorem feedBit_ext {x y : BState} {b : Bool} (h : x.feedBit b = some y) : x.ps.Ext y.ps := by
  unfold BState.feedBit at h
  split at h
  · cases h; exact ⟨⟨[], rfl⟩, Nat.le_refl _⟩
  · dsimp only at h
    split at h
    · split at h
      · cases h; exact PState.Ext.refl _
      · cases h
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨t, hf, rfl⟩ := h
        exact feed_ext hf
      · cases h

theorem foldlM_feedBit_ext : ∀ (u : Word) (x y : BState),
    u.foldlM BState.feedBit x = some y → x.ps.Ext y.ps
  | [], x, y, h => by simp at h; subst h; exact PState.Ext.refl _
  | b :: u, x, y, h => by
    rw [List.foldlM_cons] at h
    cases hb : x.feedBit b with
    | none => simp [hb] at h
    | some x' =>
      simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
      exact (feedBit_ext hb).trans (foldlM_feedBit_ext u x' y h)

/-- **The finished code is a prefix of the program.** If a word extending `p` is a program `P`,
the finished instructions at `p` start `P`'s body, and `P` has at least as many registers. -/
theorem done_prefix_body {p : Word} {x : BState} (hp : parse p = some x) {u : Word}
    {P : Program} {d : List Bool} (hd : decode (p ++ u) = some (P, d)) :
    x.ps.done.reverse <+: P.body.toList ∧ x.ps.nregs ≤ P.nregs := by
  unfold decode at hd
  rw [parse_append, hp, Option.bind_some] at hd
  cases hy : u.foldlM BState.feedBit x with
  | none => simp [hy] at hd
  | some y =>
    rw [hy, Option.bind_some] at hd
    obtain ⟨⟨l, hl⟩, hn⟩ := foldlM_feedBit_ext u x y hy
    unfold PState.finish at hd
    split at hd
    · cases hd
      refine ⟨?_, hn⟩
      rw [List.toList_toArray, hl, List.reverse_append]
      exact List.prefix_append _ _
    · cases hd

/-! ## Padding abstract configurations -/

/-- `a` with `exact 0` registers appended up to `N`. -/
def DConf.pad (N : Nat) (a : DConf) : DConf :=
  ⟨a.pc, a.regs ++ Array.replicate (N - a.regs.size) (.exact 0)⟩

theorem DConf.pad_get (N : Nat) (a : DConf) (r : Nat) : (a.pad N).get r = a.get r := by
  simp only [DConf.get, DConf.pad, Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split
  · rfl
  · next h =>
    simp only [Array.getElem?_replicate]
    rw [Array.getElem?_eq_none (by omega)]
    split <;> rfl

theorem DConf.put_size (a : DConf) (r : Nat) (v : DVal) : (a.put r v).regs.size = a.regs.size := by
  simp [DConf.put]

theorem DConf.pad_put {N : Nat} {a : DConf} {r : Nat} (h : r < a.regs.size) (v : DVal) :
    (a.pad N).put r v = (a.put r v).pad N := by
  simp only [DConf.put, DConf.pad, Array.size_setIfInBounds, Array.setIfInBounds_append_left h]

theorem DConf.pad_val (N : Nat) (a : DConf) (x : Arg) : (a.pad N).val x = a.val x := by
  cases x <;> simp [DConf.val, DConf.pad_get]

theorem DConf.pad_adv (N : Nat) (a : DConf) : (a.pad N).adv = a.adv.pad N := rfl

theorem DConf.pad_pc (N : Nat) (a : DConf) : (a.pad N).pc = a.pc := rfl

theorem DConf.pad_setPc (N : Nat) (a : DConf) (l : Nat) :
    { a.pad N with pc := l } = DConf.pad N { a with pc := l } := rfl

theorem DConf.tjumps_jumps {a : DConf} {size size' : Nat} {v : DVal} {L : List DConf}
    (h : a.tjumps size v = some L) (hs : size ≤ size') (N : Nat) :
    (a.pad N).jumps size' v = L.map (DConf.pad N) := by
  cases v with
  | exact l =>
    simp only [DConf.tjumps] at h
    split at h
    · cases h
      simp [DConf.jumps, show l < size' by omega, DConf.pad_setPc]
    · cases h
  | ge l => simp [DConf.tjumps] at h

/-! ## `tsucc` is `dsucc` on every completion -/

theorem prefix_getElem? {B : Array Instr} {P : Program} (hB : B.toList <+: P.body.toList)
    {i : Nat} {x : Instr} (h : B[i]? = some x) : P.body[i]? = some x := by
  obtain ⟨l, hl⟩ := hB
  have hi : i < B.toList.length := by
    have := (Array.getElem?_eq_some_iff.mp h).1
    simpa using this
  rw [← Array.getElem?_toList, ← hl, List.getElem?_append_left hi, Array.getElem?_toList, h]

theorem tsucc_dsucc {B : Array Instr} {P : Program} (hB : B.toList <+: P.body.toList)
    {T N : Nat} {a : DConf} {L : List DConf} (h : tsucc B T a = some L) :
    dsucc P T (a.pad N) = some (L.map (DConf.pad N)) := by
  have hsize : B.size ≤ P.body.size := by
    have := hB.length_le
    simpa using this
  unfold tsucc at h
  cases hb : B[a.pc]? with
  | none => simp [hb] at h
  | some i =>
    rw [hb] at h
    have hP := prefix_getElem? hB hb
    simp only at h
    split at h
    · cases h
    next hreg =>
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hreg
    unfold dsucc
    rw [DConf.pad_pc, hP]
    cases i with
    | halt => cases h
    | read r =>
      simp only [Instr.regsBelow, decide_eq_true_eq] at hreg
      simp only [Option.some.injEq] at h ⊢
      subst h
      simp [DConf.pad_put hreg, DConf.pad_adv]
    | set r x =>
      simp only [Instr.regsBelow, Bool.and_eq_true, decide_eq_true_eq] at hreg
      simp only [Option.some.injEq] at h ⊢
      subst h
      simp [DConf.pad_put hreg.1, DConf.pad_adv, DConf.pad_val]
    | add r x =>
      simp only [Instr.regsBelow, Bool.and_eq_true, decide_eq_true_eq] at hreg
      simp only [Option.some.injEq] at h ⊢
      subst h
      simp [DConf.pad_put hreg.1, DConf.pad_adv, DConf.pad_val, DConf.pad_get]
    | eq r x t =>
      simp only [Instr.regsBelow, Bool.and_eq_true, decide_eq_true_eq] at hreg
      obtain ⟨⟨hr, hx⟩, ht⟩ := hreg
      simp only [DConf.pad_get, DConf.pad_val]
      simp only at h
      cases x with
      | const k =>
        by_cases hc : (a.get r).canEq (a.val (.const k)) = true
        · simp only [hc, ↓reduceIte] at h ⊢
          rw [DConf.pad_put hr, DConf.pad_get]
          cases hj : DConf.tjumps (a.put r ((a.get r).meet (a.val (.const k)))) B.size
              ((a.put r ((a.get r).meet (a.val (.const k)))).get t) with
          | none => simp [hj] at h
          | some J =>
            simp only [hj, Option.map_some, Option.some.injEq] at h
            subst h
            rw [DConf.tjumps_jumps hj hsize N]
            by_cases hs : (a.get r).surelyEq (a.val (.const k)) = true <;>
              simp [hs, DConf.pad_put hr, DConf.pad_adv]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at h ⊢
          subst h
          by_cases hs : (a.get r).surelyEq (a.val (.const k)) = true <;>
            simp [hs, DConf.pad_put hr, DConf.pad_adv]
      | reg s =>
        simp only [Arg.regBelow, decide_eq_true_eq] at hx
        have hr1 : ∀ v, s < (a.put r v).regs.size := fun v => by rw [DConf.put_size]; exact hx
        by_cases hc : (a.get r).canEq (a.val (.reg s)) = true
        · simp only [hc, ↓reduceIte] at h ⊢
          rw [DConf.pad_put hr, DConf.pad_put (hr1 _), DConf.pad_get]
          cases hj : DConf.tjumps ((a.put r ((a.get r).meet (a.val (.reg s)))).put s
              ((a.get r).meet (a.val (.reg s)))) B.size
              (((a.put r ((a.get r).meet (a.val (.reg s)))).put s
                ((a.get r).meet (a.val (.reg s)))).get t) with
          | none => simp [hj] at h
          | some J =>
            simp only [hj, Option.map_some, Option.some.injEq] at h
            subst h
            rw [DConf.tjumps_jumps hj hsize N]
            by_cases hs : ((s == r) || (a.get r).surelyEq (a.val (.reg s))) = true <;>
              simp [hs, DConf.pad_put hr, DConf.pad_put (hr1 _), DConf.pad_adv]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at h ⊢
          subst h
          by_cases hs : ((s == r) || (a.get r).surelyEq (a.val (.reg s))) = true <;>
            simp [hs, DConf.pad_put hr, DConf.pad_put (hr1 _), DConf.pad_adv]

/-! ## The check -/

theorem closedFrom_sound {succ : DConf → Option (List DConf)} {budget : Nat} {a0 : DConf}
    (h : closedFrom succ budget a0 = true) :
    ∃ H : DSet, H.has a0 = true ∧
      ∀ a, H.has a = true → ∃ L, succ a = some L ∧ ∀ b ∈ L, H.has b = true := by
  unfold closedFrom at h
  split at h
  · simp at h
  · next H _ =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨h0, hcl⟩ := h
    refine ⟨H, h0, fun a ha => ?_⟩
    unfold wClosed at hcl
    have hm : (a.key, a) ∈ H.toList :=
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (by simpa [DSet.has] using ha)
    have hx := List.all_eq_true.mp hcl _ hm
    dsimp only at hx
    split at hx
    · simp at hx
    · next L hL => exact ⟨L, hL, fun b hb => List.all_eq_true.mp hx b hb⟩

/-- No program whose body starts with `B` and that has at least `n` registers halts, on any
data, if `textDeadBody B n T budget` holds. -/
theorem textDeadBody_sound {B : Array Instr} {n T budget : Nat}
    (h : textDeadBody B n T budget = true) {P : Program} (hB : B.toList <+: P.body.toList)
    (hn : n ≤ P.nregs) (d : List Bool) (m : Nat) : run P m (P.start d) ≠ .halt := by
  obtain ⟨H, h0, hcl⟩ := closedFrom_sound h
  refine run_ne_halt_of_inv (fun c => ∃ a, H.has a = true ∧ (a.pad P.nregs).Rel c)
    ?_ ⟨_, h0, ?_⟩ m
  · rintro c ⟨a, ha, hac⟩
    obtain ⟨L, hL, hLH⟩ := hcl a ha
    obtain ⟨h1, h2⟩ := dsucc_sound hac (tsucc_dsucc hB hL)
    refine ⟨h1, fun c' hc' => ?_⟩
    obtain ⟨a', ha', hr⟩ := h2 c' hc'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha'
    exact ⟨b, hLH b hb, hr⟩
  · refine ⟨rfl, by simp [DConf.pad, textStart, Program.start]; omega, fun r => ?_⟩
    rw [DConf.pad_get]
    simp only [DConf.get, textStart, Config.get, Program.start, Array.getD_eq_getD_getElem?,
      Array.getElem?_replicate]
    split <;> split <;> rfl

/-- **Dead unfinished text.** If `textDead T budget s` holds, no word whose parse passes through
`s` halts. -/
theorem textDead_sound {T budget : Nat} {s : PState} (h : textDead T budget s = true)
    {p : Word} {x : BState} (hp : parse p = some x) (hs : x.ps = s) (u : Word) :
    ¬ Halts (p ++ u) := by
  rintro ⟨P, d, hd, m, hm⟩
  obtain ⟨hpre, hn⟩ := done_prefix_body hp hd
  rw [hs] at hpre hn
  simp only [textDead, Bool.and_eq_true] at h
  exact textDeadBody_sound h.2 (by simpa using hpre) hn d m hm

theorem tailOf_textDead {T budget : Nat} {s : PState} (h : textDead T budget s = true)
    {p : Word} {x : BState} (hp : parse p = some x) (hs : x.ps = s) : tailOf Halts p = 0 :=
  tailOf_of_dead (textDead_sound h hp hs)

/-! ## The explorer with a text check -/

/-- `chk` accepts only parser states of text prefixes below which no word halts. -/
def TextCheck.Sound (chk : TextCheck) : Prop :=
  ∀ p s, parse p = some ⟨s, 0, 0⟩ → chk s = true → ∀ u, ¬ Halts (p ++ u)

theorem TextCheck.sound_false : TextCheck.Sound fun _ => false := by
  intro _ _ _ h
  cases h

theorem textCheckWith_sound (T budget : Nat) : (textCheckWith T budget).Sound := by
  intro p s hp h u
  simp only [textCheckWith, Bool.and_eq_true] at h
  exact textDead_sound h.2 hp rfl u

theorem textCheck_sound : textCheck.Sound := textCheckWith_sound textCap textBudget

theorem textCheckAll_sound : textCheckAll.Sound := by
  intro p s hp h u
  exact textDead_sound h hp rfl u

/-- `exploreTPX` is sound for a sound text check and any `pot` that bounds the mass below open
text, in units of `1 / D`. -/
theorem exploreTPX_sound {dead : DeadCheck} (hdead : dead.Sound) {chk : TextCheck}
    (hchk : chk.Sound) (fuel : Nat) {D : Nat} {pot : PState → Nat}
    (hpot : ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      tailOf Halts p * D ≤ weight p * pot s) (k : Nat) :
    ∀ (b : Nat) (s : PState) (p : Word),
    parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      (exploreTPX dead chk fuel pot k b s).BoundsD D p (p.length + (b + k))
  | b + 4, s, p, hp, hm => by
    rw [exploreTPX]
    have hc : ∀ c : Code, (match feed s c with
        | none => 0
        | some s' =>
          match s'.finish with
          | some (P, d) => exploreDS dead P fuel (b + k) d
          | none => if chk s' then 0 else exploreTPX dead chk fuel pot k b s' : Tally).BoundsD D
            (p ++ c.toBits) (p.length + (b + 4 + k)) := by
      intro c
      have hpc : parse (p ++ c.toBits) = (feed s c).map (⟨·, 0, 0⟩) := by
        rw [parse_append, hp, Option.bind_some, parse_toBits hm]
      have hl : p.length + (b + 4 + k) = (p ++ c.toBits).length + (b + k) := by
        simp [toBits_length]; omega
      cases hf : feed s c with
      | none =>
        rw [hf] at hpc
        exact boundsD_dead (not_halts_of_parse_none hpc) _
      | some s' =>
        rw [hf] at hpc
        simp only
        cases hfin : s'.finish with
        | some x =>
          obtain ⟨P, d⟩ := x
          simp only
          rw [hl, exploreDS_eq]
          refine boundsD_of_bounds (exploreD_sound hdead P fuel (b + k) d _ ?_)
            (exploreD_text _ _ _ _ _)
          simp [decode, hpc, hfin]
        | none =>
          simp only
          have hpc' : parse (p ++ c.toBits) = some ⟨s', 0, 0⟩ := by simpa using hpc
          split
          · next hk => exact boundsD_dead (hchk _ _ hpc' hk) _
          · rw [hl]
            refine exploreTPX_sound hdead hchk fuel hpot k b s' _ hpc' ?_
            intro bits h
            simp [PState.finish, h] at hfin
    rw [Tally.BoundsD, tailOf_eq_codes hp hm, cast_foldr_add Tally.halt rfl Tally.add_halt,
      cast_foldr_add (Tally.hiScaled D) (Tally.zero_hiScaled D) (Tally.add_hiScaled D)]
    simp only [← List.sum_map_mul_right]
    exact ⟨List.sum_le_sum fun c _ => (hc c).1, List.sum_le_sum fun c _ => (hc c).2⟩
  | 0, s, p, hp, hm | 1, s, p, hp, hm | 2, s, p, hp, hm | 3, s, p, hp, hm =>
    exploreTP_sound.leaf hpot _ s p hp hm (by simp [exploreTPX])

/-- Bounds on `Ω_U2` from `exploreTPX`, for a sound text check and any `pot` that bounds the
mass below open text in units of `1 / D`. -/
theorem omega2_bounds_potXOf {dead : DeadCheck} (hdead : dead.Sound) {chk : TextCheck}
    (hchk : chk.Sound) (fuel r k : Nat) {D : Nat} (hD : 0 < D) {pot : PState → Nat}
    (hpot : ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      tailOf Halts p * D ≤ weight p * pot s) :
    let t := exploreTPX dead chk fuel pot k r PState.init
    (t.halt : ℝ≥0∞) / 2 ^ (r + k) ≤ Ω_U2 ∧
      Ω_U2 ≤ ((t.halt + t.data + t.undec + (t.text + D - 1) / D : Nat) : ℝ≥0∞) / 2 ^ (r + k) := by
  have hs := exploreTPX_sound hdead hchk fuel hpot k r PState.init [] rfl
    (by intro bits h; cases h)
  simp only [List.length_nil, zero_add] at hs
  exact omega2_bounds_of_boundsD hD hs

/-- **Bounds on `Ω_U2` with the potential and a text check**, for any sound check `chk`, the
check for unreachable `%` capped at `T` and searching for at most `budget` steps, and a data
margin of `k` bits: `lo / 2^(r+k) ≤ Ω_U2 ≤ hi / 2^(r+k)`. -/
theorem omega2_bounds_potX_with {chk : TextCheck} (hchk : chk.Sound) (T budget fuel r k lo hi : Nat)
    (h : let t := u2TallyPotXWith chk T budget fuel r k; (t.halt, t.hiPot) = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ (r + k) ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ (r + k) := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact omega2_bounds_potXOf deadFrom_check_sound hchk fuel r k (by simp [potD])
    (fun _ _ hp hm => tailOf_le_pot (mkPotTable potRounds) hp hm)

/-- **Bounds on `Ω_U2` with the potential and the dead check on unfinished text** (`textCheck`),
and a data margin of `k` bits: `lo / 2^(r+k) ≤ Ω_U2 ≤ hi / 2^(r+k)`. -/
theorem omega2_bounds_potX (fuel r k lo hi : Nat) (h : u2BoundsPotX fuel r k = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ (r + k) ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ (r + k) :=
  omega2_bounds_potX_with textCheck_sound deadCap deadBudget fuel r k lo hi h

end Chaitin.U2
