import Chaitin.Bounds
import Chaitin.Potential

/-!
# The potential bound on `tail`

`tail_le_pot`: if `parse p = some s`, then `tail p · tailE ≤ 2^{-|p|} · pot s`, where `pot`
is `Tables.potIf tb tb.ok` for any tables `tb`. For tables that pass `Tables.ok` this is the
per-state bound of `Chaitin.Potential`; otherwise `pot = tailE` and it is `tail_le_weight`.

The proof is by induction on a length cutoff, like `kraft_bounded`: `tailN n p` counts the
halting words that extend `p` by at most `n` bits. In program mode `p` itself doesn't halt, so
`tailN (n+1) p` is the sum over the two next bits, and `Tables.ok` gives
`pot (s after 0) + pot (s after 1) ≤ 2 · pot s` (`pot_step`). `feed_norm` transfers that
inequality from the keys the tables were checked on to the parser's actual states.
-/

open scoped ENNReal

namespace Chaitin

/-! ## `feed` on keys -/

theorem Op.slots_length_le (op : Op) : op.slots.length ≤ 3 := by cases op <;> decide

theorem slot_norm (op : Op) (l : Nat) :
    (op.slots[min l 3]?).getD .reg = (op.slots[l]?).getD .reg := by
  rcases Nat.lt_or_ge l 3 with h | h
  · rw [Nat.min_eq_left h.le]
  · have h3 := op.slots_length_le
    rw [Nat.min_eq_right h, List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem Mode.idx_norm (m : Mode) : m.norm.idx = m.idx := by
  cases m with
  | idle => rfl
  | data => rfl
  | ops op args tok =>
    have ht : tok.norm.idx = tok.idx := by
      cases tok with
      | none => rfl
      | reg => rfl
      | num n z => cases z <;> simp [Tok.norm, Tok.idx]
    simp only [Mode.norm, Mode.idx, List.length_replicate, ht]
    omega

theorem Tok.finish_norm {tok : Tok} {a : Arg} (h : tok.finish = some a) :
    ∃ a', tok.norm.finish = some a' ∧ (∀ r, a = .reg r → a' = .reg 0) ∧
      (∀ n, a = .num n → ∃ m, a' = .num m) := by
  cases tok with
  | none => simp [Tok.finish] at h
  | reg r => simp only [Tok.finish, Option.some.injEq] at h; subst h; simp [Tok.norm, Tok.finish]
  | num n z =>
    simp only [Tok.finish, Option.some.injEq] at h; subst h
    cases z <;> simp [Tok.norm, Tok.finish]

/-- An instruction that builds on a state also builds on its key. -/
theorem build_norm {op : Op} {args : List Arg} {a a' : Arg} {i : Instr}
    (h : op.build (args ++ [a]) = some i) (hr : ∀ r, a = .reg r → a' = .reg 0)
    (hn : ∀ n, a = .num n → ∃ m, a' = .num m) :
    ∃ i', op.build (List.replicate (min args.length 3) (.reg 0) ++ [a']) = some i' := by
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩ <;>
    cases op <;> (try cases a1) <;> (try cases a2) <;> cases a <;>
    simp [Op.build] at h <;>
    first
    | (obtain ⟨m, rfl⟩ := hn _ rfl; simp [Op.build])
    | (rw [hr _ rfl]; simp [Op.build])

theorem opcode_norm {s s' : PState} {c : Code} (h : s.opcode c = some s') (t : PState) :
    ∃ t', t.opcode c = some t' ∧ ((t'.mode = t.mode ∧ s'.mode = s.mode) ∨ t'.mode = s'.mode) := by
  unfold PState.opcode at h ⊢
  split at h
  · cases h; simp
  · cases h; simp
  · simp at h

theorem close_norm {s s' : PState} {op : Op} {args : List Arg} {tok : Tok}
    (hm : s.mode = .ops op args tok) (h : s.close = some s') (t : PState)
    (ht : t.mode = (Mode.ops op args tok).norm) :
    s'.mode = .idle ∧ ∃ t', t.close = some t' ∧ t'.mode = .idle := by
  unfold PState.close at h ⊢
  rw [hm] at h
  rw [ht]
  simp only [Mode.norm] at h ⊢
  cases ha : tok.finish with
  | none => simp [ha] at h
  | some a =>
    rw [ha] at h
    cases hb : op.build (args ++ [a]) with
    | none => simp [hb] at h
    | some i =>
      simp [hb] at h
      subst h
      obtain ⟨a', ha', hr, hn⟩ := Tok.finish_norm ha
      obtain ⟨i', hi'⟩ := build_norm hb hr hn
      simp [ha', hi']

theorem min3 (a : Nat) : min (min a 3) 3 = min a 3 := by omega

/-- Whatever `feed` accepts on a state, it accepts on the state's key, with the same key
afterwards. -/
theorem feed_norm {s s' : PState} {c : Code} (h : feed s c = some s') :
    ∃ t, feed s.norm c = some t ∧ t.mode.norm = s'.mode.norm := by
  rcases hm : s.mode with _ | ⟨op, args, tok⟩ | bits
  · have hn : s.norm.mode = .idle := by simp [PState.norm, hm, Mode.norm]
    unfold feed at h ⊢
    rw [hm] at h; rw [hn]
    simp only at h ⊢
    split at h
    · next h37 => cases h; simp [h37, Mode.norm]
    · next h37 =>
      obtain ⟨t', ht', hor⟩ := opcode_norm h s.norm
      refine ⟨t', by simp [h37, ht'], ?_⟩
      rcases hor with ⟨h1, h2⟩ | h1
      · simp [h1, h2, hn, hm, Mode.norm]
      · simp [h1]
  · have hn : s.norm.mode = .ops op (List.replicate (min args.length 3) (.reg 0)) tok.norm := by
      simp [PState.norm, hm, Mode.norm]
    have hslot := slot_norm op args.length
    have hlen := op.slots_length_le
    unfold feed at h ⊢
    rw [hm] at h; rw [hn]
    simp only [List.length_replicate, hslot] at h ⊢
    by_cases hd : c.isDigit = true
    · simp only [hd, ↓reduceIte] at h ⊢
      cases tok <;> simp [Tok.norm] at h ⊢
      · obtain ⟨h1, rfl⟩ := h
        exact ⟨h1, by simp [Mode.norm, Tok.norm]⟩
      · obtain ⟨rfl, h2, rfl⟩ := h
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_right (fun h' => by have := h2 h'.1; omega)]
        refine ⟨_, rfl, ?_⟩
        simp only [Mode.norm, Tok.norm, Bool.false_eq_true, ↓reduceIte, List.length_replicate,
          Mode.ops.injEq, Tok.num.injEq, true_and, and_true]
        exact ⟨by rw [min3], by omega⟩
    by_cases hl : c.isLetter = true
    · simp only [hd, hl, ↓reduceIte] at h ⊢
      have hr : c.val - 97 < 26 := by
        simp only [Code.isLetter, Bool.and_eq_true, decide_eq_true_eq] at hl; omega
      have h26 : s.norm.nregs = 26 := rfl
      cases tok <;> simp [Tok.norm] at h ⊢
      obtain ⟨h1, h2⟩ := h
      have hs' : s'.mode = .ops op args (.reg (c.val - 97)) := by
        split at h2
        · cases h2; rfl
        · split at h2
          · cases h2; rfl
          · simp at h2
      refine ⟨_, ⟨h1, by rw [h26]; simp only [hr, ↓reduceIte]; rfl⟩, ?_⟩
      simp [hs', Mode.norm, Tok.norm]
    simp only [Bool.not_eq_true] at hd hl
    simp only [hd, hl, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hc : c.val = 44
    · simp only [hc, ↓reduceIte] at h ⊢
      cases ha : tok.finish with
      | none => simp [ha] at h
      | some a =>
        obtain ⟨a', ha', -, -⟩ := Tok.finish_norm ha
        rw [ha] at h
        rw [ha']
        by_cases hlt : args.length + 1 < op.slots.length
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
          subst h
          have hlt' : min args.length 3 + 1 < op.slots.length := by omega
          refine ⟨_, by simp only [hlt', ↓reduceIte]; rfl, ?_⟩
          simp only [Mode.norm, List.length_append, List.length_replicate, List.length_singleton,
            Mode.ops.injEq, true_and, and_true]
          congr 1
          omega
        · simp [hlt] at h
    · simp only [hc, ↓reduceIte] at h ⊢
      cases hcl : s.close with
      | none => simp [hcl] at h
      | some s1 =>
        obtain ⟨hs1, t1, ht1, ht1m⟩ := close_norm hm hcl s.norm (by rw [hn]; rfl)
        simp only [hcl, bind, Option.bind] at h
        simp only [ht1, bind, Option.bind]
        by_cases h37 : c.val = 37
        · simp only [h37, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [h37, ↓reduceIte]
          exact ⟨_, rfl, rfl⟩
        · simp only [h37, ↓reduceIte] at h ⊢
          obtain ⟨t', ht', hor⟩ := opcode_norm h t1
          refine ⟨t', ht', ?_⟩
          rcases hor with ⟨h1, h2⟩ | h1
          · rw [h1, h2, hs1, ht1m]
          · rw [h1]
  · simp [feed, hm] at h

end Chaitin

namespace Chaitin

theorem Mode.norm_mem_allModes (m : Mode) (hm : ∀ b, m ≠ .data b) : m.norm ∈ allModes := by
  cases m with
  | idle => simp [allModes, Mode.norm]
  | data b => exact absurd rfl (hm b)
  | ops op args tok =>
    simp only [allModes, Mode.norm, List.mem_cons, reduceCtorEq, List.mem_flatMap, List.mem_map,
      List.mem_range, false_or]
    refine ⟨op, by cases op <;> simp [allOps], min args.length 3, by omega, tok.norm, ?_, rfl⟩
    cases tok with
    | none => simp [allToks, Tok.norm]
    | reg => simp [allToks, Tok.norm]
    | num n z => cases z <;> simp [allToks, Tok.norm]

theorem PState.norm_mem {s : PState} (hm : ∀ b, s.mode ≠ .data b) : s.norm ∈ allKeys :=
  List.mem_map_of_mem (s.mode.norm_mem_allModes hm)

/-! ## Well-formed bit states -/

/-- The partial character has fewer than 7 bits. -/
def BState.WF (s : BState) : Prop := s.n < 7 ∧ s.acc < 2 ^ s.n

theorem BState.feedBit_wf {s t : BState} {b : Bool} (hs : s.WF) (h : s.feedBit b = some t) :
    t.WF := by
  by_cases hp : s.InProgram
  · rw [BState.feedBit_prog hp] at h
    split at h
    · split at h
      · cases h
        refine ⟨by omega, ?_⟩
        rw [pow_succ]
        have := hs.2
        cases b <;> simp [Bool.toNat] <;> omega
      · simp at h
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, _, rfl⟩ := h
        constructor <;> simp
      · simp at h
  · simp only [BState.InProgram, ne_eq, not_forall, not_not] at hp
    obtain ⟨bits, hb⟩ := hp
    unfold BState.feedBit at h
    rw [hb] at h
    cases h
    exact hs

theorem foldlM_wf : ∀ (w : Word) (s t : BState), s.WF → w.foldlM BState.feedBit s = some t →
    t.WF := by
  intro w
  induction w with
  | nil => intro s t hs h; simp at h; exact h ▸ hs
  | cons b w ih =>
    intro s t hs h
    simp only [List.foldlM_cons] at h
    cases h1 : s.feedBit b with
    | none => simp [h1] at h
    | some s1 => rw [h1] at h; exact ih s1 t (BState.feedBit_wf hs h1) h

theorem parse_wf {p : Word} {s : BState} (h : parse p = some s) : s.WF :=
  foldlM_wf p _ _ ⟨by decide, by decide⟩ h

/-! ## One step of the potential -/

theorem Tables.pot_prog (tb : Tables) {s : BState} (hs : s.InProgram) :
    tb.pot s = 2 ^ s.n * tb.q s.ps.mode.idx s.n s.acc := by
  unfold Tables.pot
  split
  · next b hb => exact absurd hb (hs b)
  · rw [pow2_eq]

theorem Tables.pot_data (tb : Tables) {s : BState} (hs : ¬ s.InProgram) : tb.pot s = tailE := by
  simp only [BState.InProgram, ne_eq, not_forall, not_not] at hs
  obtain ⟨b, hb⟩ := hs
  simp [Tables.pot, hb]

/-- The facts `Tables.ok` checks, at the key of `s`. -/
theorem Tables.keyOk_of_ok (tb : Tables) (hok : tb.ok = true) {s : BState} (hs : s.InProgram) :
    (∀ n < 6, ∀ acc < 2 ^ n, tb.q s.ps.mode.idx (n + 1) (2 * acc) +
      tb.q s.ps.mode.idx (n + 1) (2 * acc + 1) ≤ tb.q s.ps.mode.idx n acc) ∧
    (∀ acc < 64, tb.tf s.ps.norm (2 * acc) + tb.tf s.ps.norm (2 * acc + 1) ≤
      tb.q s.ps.mode.idx 6 acc) := by
  have hk := List.all_eq_true.mp hok _ (PState.norm_mem hs)
  have hidx : s.ps.norm.mode.idx = s.ps.mode.idx := Mode.idx_norm _
  simp only [Tables.keyOk, hidx, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hk
  exact hk

/-- At the last bit of a character, the potential after it is `128` times the table entry the
check used. -/
theorem Tables.pot_after_char (tb : Tables) {ps ps' : PState} {c : Code}
    (h : feed ps c = some ps') : tb.pot ⟨ps', 0, 0⟩ = 128 * tb.tf ps.norm c.val := by
  obtain ⟨t, ht, htn⟩ := feed_norm h
  simp only [Tables.tf, c.isLt, ↓reduceDIte, Fin.eta, ht]
  rcases hm : ps'.mode with _ | ⟨op, args, tok⟩ | bits
  · have : t.mode = .idle := by
      rw [hm] at htn; cases h' : t.mode <;> simp_all [Mode.norm]
    have hi := Mode.idx_norm t.mode
    rw [htn, hm, ← hm, Mode.idx_norm] at hi
    simp [Tables.pot, hm, this, Tables.q, pow2]
  · have : ∃ op' args' tok', t.mode = .ops op' args' tok' := by
      rw [hm] at htn; cases h' : t.mode <;> simp_all [Mode.norm]
    obtain ⟨op', args', tok', ht'⟩ := this
    have hi := Mode.idx_norm t.mode
    rw [htn, hm, ← hm, Mode.idx_norm] at hi
    simp [Tables.pot, hm, ht', Tables.q, pow2]
    rw [← hm, ← ht', hi]
  · have : ∃ b, t.mode = .data b := by
      rw [hm] at htn; cases h' : t.mode <;> simp_all [Mode.norm]
    obtain ⟨b, hb⟩ := this
    simp [Tables.pot, hm, hb, tailE]

def potOpt (tb : Tables) (o : Option BState) : Nat := (o.map tb.pot).getD 0

theorem pot_step (tb : Tables) (hok : tb.ok = true) {s : BState} (hs : s.InProgram)
    (hwf : s.WF) : potOpt tb (s.feedBit false) + potOpt tb (s.feedBit true) ≤ 2 * tb.pot s := by
  obtain ⟨hA, hB⟩ := tb.keyOk_of_ok hok hs
  rw [tb.pot_prog hs]
  by_cases hn : s.n + 1 < 7
  · have hb : ∀ b : Bool, potOpt tb (s.feedBit b) ≤
        2 ^ (s.n + 1) * tb.q s.ps.mode.idx (s.n + 1) (2 * s.acc + b.toNat) := by
      intro b
      rw [BState.feedBit_prog hs b]
      simp only [hn, ↓reduceIte]
      split
      · simp only [potOpt, Option.map_some, Option.getD_some]
        rw [tb.pot_prog (s := ⟨s.ps, s.n + 1, 2 * s.acc + b.toNat⟩) hs]
      · simp [potOpt]
    have := hA s.n (by omega) s.acc hwf.2
    have h0 := hb false
    have h1 := hb true
    simp only [Bool.toNat_false, Bool.toNat_true, add_zero] at h0 h1
    calc _ ≤ 2 ^ (s.n + 1) * tb.q s.ps.mode.idx (s.n + 1) (2 * s.acc) +
          2 ^ (s.n + 1) * tb.q s.ps.mode.idx (s.n + 1) (2 * s.acc + 1) := Nat.add_le_add h0 h1
      _ ≤ 2 ^ (s.n + 1) * tb.q s.ps.mode.idx s.n s.acc := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ this
      _ = _ := by rw [pow_succ]; ring
  · have h6 : s.n = 6 := by have := hwf.1; omega
    have hacc : s.acc < 64 := by have := hwf.2; rw [h6] at this; simpa using this
    have hb : ∀ b : Bool, potOpt tb (s.feedBit b) ≤ 128 * tb.tf s.ps.norm (2 * s.acc + b.toNat) := by
      intro b
      rw [BState.feedBit_prog hs b]
      simp only [hn, ↓reduceIte]
      split
      · next hlt =>
        cases hf : feed s.ps ⟨2 * s.acc + b.toNat, hlt⟩ with
        | none => simp [potOpt]
        | some ps' =>
          simp only [potOpt, Option.map_some, Option.getD_some]
          rw [tb.pot_after_char hf]
      · simp [potOpt]
    have h0 := hb false
    have h1 := hb true
    simp only [Bool.toNat_false, Bool.toNat_true, add_zero] at h0 h1
    have := hB s.acc hacc
    rw [h6]
    omega

/-! ## The bound -/

open Classical in
/-- The halting mass of the words extending `p` by at most `n` bits. -/
noncomputable def tailN (n : Nat) (p : Word) : ℝ≥0∞ :=
  ∑' u : Word, if Halts (p ++ u) ∧ u.length ≤ n then weight (p ++ u) else 0

theorem tailN_le_tail (n : Nat) (p : Word) : tailN n p ≤ tail p :=
  tsum_le_tsum fun u => by split_ifs <;> simp_all

open Classical in
theorem tailN_succ (n : Nat) (p : Word) :
    tailN (n + 1) p = (if Halts p then weight p else 0) +
      (tailN n (p ++ [false]) + tailN n (p ++ [true])) := by
  classical
  rw [tailN, tsum_word]
  simp [tailN]

theorem tail_le_of_tailN {p : Word} {x : ℝ≥0∞} (h : ∀ n, tailN n p ≤ x) : tail p ≤ x := by
  classical
  rw [tail, tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  calc ∑ u ∈ F, (if Halts (p ++ u) then weight (p ++ u) else 0)
      = ∑ u ∈ F, (if Halts (p ++ u) ∧ u.length ≤ F.sup List.length then weight (p ++ u)
          else 0) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have : u.length ≤ F.sup List.length := Finset.le_sup (f := List.length) hu
        simp [this]
    _ ≤ tailN (F.sup List.length) p := sum_le_tsum _
    _ ≤ x := h _

theorem not_halts_of_parse_none {p : Word} (h : parse p = none) (u : Word) : ¬ Halts (p ++ u) :=
  fun ⟨_, _, hd, _⟩ => by simp [decode, parse_append, h] at hd

theorem not_halts_of_prog {p : Word} {s : BState} (hp : parse p = some s) (hs : s.InProgram) :
    ¬ Halts p := by
  rintro ⟨P, d, hd, _⟩
  simp only [decode, hp, Option.bind_some, BState.finish, PState.finish] at hd
  split at hd
  · next b hb => exact hs b hb
  · simp at hd

theorem tailN_le_pot (tb : Tables) (hok : tb.ok = true) :
    ∀ n p s, parse p = some s → s.WF → tailN n p * tailE ≤ weight p * tb.pot s := by
  intro n
  induction n with
  | zero =>
    intro p s hp hwf
    by_cases hd : s.InProgram
    · have : tailN 0 p = 0 := tsum_eq_zero_iff.mpr fun u => by
        rcases u with _ | ⟨b, u⟩
        · simp [not_halts_of_prog hp hd]
        · simp
      simp [this]
    · rw [tb.pot_data hd]
      gcongr
      exact (tailN_le_tail _ _).trans (tail_le_weight p)
  | succ n ih =>
    intro p s hp hwf
    by_cases hd : s.InProgram
    · rw [tailN_succ]
      simp only [not_halts_of_prog hp hd, ↓reduceIte, zero_add]
      have hb : ∀ b, tailN n (p ++ [b]) * tailE ≤
          weight p * 2⁻¹ * (potOpt tb (s.feedBit b) : ℝ≥0∞) := by
        intro b
        have hpb : parse (p ++ [b]) = s.feedBit b := by simp [parse_append, hp]
        cases hf : s.feedBit b with
        | none =>
          have : tailN n (p ++ [b]) = 0 := tsum_eq_zero_iff.mpr fun u => by
            have hu := not_halts_of_parse_none (hpb.trans hf) u
            simp only [List.append_assoc, List.singleton_append] at hu
            simp [hu]
          simp [this]
        | some t =>
          have := ih (p ++ [b]) t (hpb.trans hf) (BState.feedBit_wf hwf hf)
          simpa [weight_snoc, potOpt] using this
      have hstep : (potOpt tb (s.feedBit false) + potOpt tb (s.feedBit true) : ℝ≥0∞) ≤
          2 * tb.pot s := by exact_mod_cast pot_step tb hok hd hwf
      calc (tailN n (p ++ [false]) + tailN n (p ++ [true])) * tailE
          ≤ weight p * 2⁻¹ * potOpt tb (s.feedBit false) +
              weight p * 2⁻¹ * potOpt tb (s.feedBit true) := by
            rw [add_mul]; exact add_le_add (hb false) (hb true)
        _ = weight p * (2⁻¹ * (potOpt tb (s.feedBit false) + potOpt tb (s.feedBit true) :
              ℝ≥0∞)) := by ring
        _ ≤ weight p * (2⁻¹ * (2 * tb.pot s)) := by gcongr
        _ = weight p * tb.pot s := by
            rw [← mul_assoc 2⁻¹, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    · rw [tb.pot_data hd]
      gcongr
      exact (tailN_le_tail _ _).trans (tail_le_weight p)

theorem tailE_ne_zero : (tailE : ℝ≥0∞) ≠ 0 := by simp [tailE, tailDt]

/-- **The potential bound.** For any tables, the words extending `p` weigh at most
`2^{-|p|} · pot s / tailE`, where `s` is the parser state of `p`. -/
theorem tail_le_pot (tb : Tables) {p : Word} {s : BState} (hp : parse p = some s) :
    tail p * tailE ≤ weight p * tb.potIf tb.ok s := by
  unfold Tables.potIf
  split
  · next hok =>
    have hne : (tailE : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have : tail p ≤ weight p * tb.pot s / tailE := tail_le_of_tailN fun n =>
      (ENNReal.le_div_iff_mul_le (Or.inl tailE_ne_zero) (Or.inl hne)).mpr
        (tailN_le_pot tb hok n p s hp (parse_wf hp))
    exact (ENNReal.le_div_iff_mul_le (Or.inl tailE_ne_zero) (Or.inl hne)).mp this
  · gcongr
    exact tail_le_weight p

/-- Certified bounds on Ω from exploring every word of at most `r` bits, with the potential bound
on the prefixes left open. -/
theorem omega_bounds (C : Classifier) (r lo hi : Nat) (h : tailBounds C.f r = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ r ≤ Ω ∧ Ω ≤ (hi : ℝ≥0∞) / (tailE * 2 ^ r) := by
  have := omega_bounds_of C ((mkTables tailRounds).potIf (mkTables tailRounds).ok) tailE
    (fun p s hp => tail_le_pot _ hp) r
  simp only [tailBounds, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨this.1, ?_⟩
  have h2 : (2 : ℝ≥0∞) ^ r ≠ 0 := by simp
  have h2' : (2 : ℝ≥0∞) ^ r ≠ ⊤ := by simp
  have hm := (ENNReal.le_div_iff_mul_le (Or.inl h2) (Or.inl h2')).mp this.2
  rw [ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero tailE_ne_zero h2))
    (Or.inl (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h2')), ← mul_assoc]
  exact hm

end Chaitin
