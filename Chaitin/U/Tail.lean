import Chaitin.U.Omega
import Chaitin.U.Potential

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# The potential bound on `tail`

`tail_le_pot`: if `parse p = some s`, then `tail p · tailE ≤ 2^{-|p|} · pot s`, where `pot`
is `Tables.potIf tb tb.ok` for any tables `tb`. For tables that pass `Tables.ok` this is the
per-state bound of `Chaitin.U.Potential`; otherwise `pot = tailE` and it is `tail_le_weight`.

The proof is by induction on a length cutoff, like `kraft_bounded`: `tailN n p` counts the
halting words that extend `p` by at most `n` bits. In program mode `p` itself doesn't halt, so
`tailN (n+1) p` is the sum over the two next bits, and `Tables.ok` gives
`pot (s after 0) + pot (s after 1) ≤ 2 · pot s` (`pot_step`). `feed_norm` transfers that
inequality from the keys the tables were checked on to the parser's actual states.
-/

open scoped ENNReal

namespace Chaitin.U

/-! ## `feed` on keys -/

theorem Op.slots_length_le (op : Op) : op.slots.length ≤ 3 := by cases op <;> decide

/-- At most 2 finished operands: `,` needs another slot after it, and an opcode has at most 3. -/
def PState.FewArgs (s : PState) : Prop :=
  ∀ op args tok, s.mode = .ops op args tok → args.length ≤ 2

theorem PState.opcode_fewArgs {s s' : PState} {c : Code} (hs : s.FewArgs)
    (h : s.opcode c = some s') : s'.FewArgs := by
  intro op args tok hm
  unfold PState.opcode at h
  split at h
  · cases h; cases hm; simp
  · cases h; exact hs _ _ _ hm
  · cases h

theorem PState.close_idle {s s' : PState} {op : Op} {args : List Arg} {tok : Tok}
    (hm : s.mode = .ops op args tok) (h : s.close = some s') : s'.mode = .idle := by
  unfold PState.close at h
  rw [hm] at h
  cases ha : tok.finish with
  | none => simp [ha] at h
  | some a =>
    cases hb : op.build (args ++ [a]) with
    | none => simp [ha, hb] at h
    | some i => simp [ha, hb] at h; subst h; rfl

theorem feed_fewArgs {s s' : PState} {c : Code} (hs : s.FewArgs) (h : feed s c = some s') :
    s'.FewArgs := by
  unfold feed at h
  rcases hm : s.mode with _ | ⟨op, args, tok⟩ | bits <;> rw [hm] at h <;> simp only at h
  · split at h
    · cases h; intro _ _ _ h; cases h
    · exact PState.opcode_fewArgs hs h
  · have hle := hs _ _ _ hm
    have hsame : ∀ tok', s'.mode = .ops op args tok' → s'.FewArgs := by
      intro tok' h' op' args' tok'' h''
      rw [h'] at h''; cases h''; exact hle
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact hsame _ rfl)
      | (cases h; intro op' args' tok' h'; cases h'; simp only [List.length_append,
          List.length_singleton]; have := op.slots_length_le; omega)
      | (cases hcl : s.close with
          | none => simp [hcl] at h
          | some s1 =>
            simp only [hcl, bind, Option.bind] at h
            have hidle := PState.close_idle hm hcl
            first
              | (cases h; intro _ _ _ h; cases h)
              | exact PState.opcode_fewArgs (fun _ _ _ h' => by rw [hidle] at h'; cases h') h)
  · cases h

theorem BState.feedBit_fewArgs {s t : BState} {b : Bool} (hs : s.ps.FewArgs)
    (h : s.feedBit b = some t) : t.ps.FewArgs := by
  unfold BState.feedBit at h
  split at h
  · cases h; intro _ _ _ h; cases h
  · dsimp only at h
    split at h
    · split at h
      · cases h; exact hs
      · cases h
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨ps', hf, rfl⟩ := h
        exact feed_fewArgs hs hf
      · cases h

theorem parse_fewArgs {p : Word} {s : BState} (hp : parse p = some s) : s.ps.FewArgs := by
  induction p using List.reverseRecOn generalizing s with
  | nil => cases hp; intro _ _ _ h; cases h
  | append_singleton p b ih =>
    rw [parse_append] at hp
    cases h1 : parse p with
    | none => simp [h1] at hp
    | some s1 =>
      simp only [h1, Option.bind_some, List.foldlM_cons, List.foldlM_nil] at hp
      cases h2 : s1.feedBit b with
      | none => simp [h2] at hp
      | some t => simp [h2] at hp; subst hp; exact BState.feedBit_fewArgs (ih h1) h2

theorem Mode.idx_norm (m : Mode) : m.norm.idx = m.idx := by
  cases m with
  | idle => rfl
  | data => rfl
  | ops op args tok =>
    have ht : tok.norm.idx = tok.idx := by
      cases tok with
      | none => rfl
      | reg => rfl
      | num n => simp [Tok.norm, Tok.idx]
    simp only [Mode.norm, Mode.idx, List.length_replicate, ht]
    omega

theorem Tok.finish_norm {tok : Tok} {a : Arg} (h : tok.finish = some a) :
    ∃ a', tok.norm.finish = some a' ∧ (∀ r, a = .reg r → a' = .reg 0) ∧
      (∀ n, a = .num n → ∃ m, a' = .num m) := by
  cases tok with
  | none => simp [Tok.finish] at h
  | reg r => simp only [Tok.finish, Option.some.injEq] at h; subst h; simp [Tok.norm, Tok.finish]
  | num n =>
    simp only [Tok.finish, Option.some.injEq] at h; subst h
    simp [Tok.norm, Tok.finish]

/-- An instruction that builds on a state also builds on its key. -/
theorem build_norm {op : Op} {args : List Arg} {a a' : Arg} {i : Instr}
    (h : op.build (args ++ [a]) = some i) (hr : ∀ r, a = .reg r → a' = .reg 0)
    (hn : ∀ n, a = .num n → ∃ m, a' = .num m) :
    ∃ i', op.build (List.replicate (min args.length 2) (.reg 0) ++ [a']) = some i' := by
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

/-- Whatever `feed` accepts on a state, it accepts on the state's key, with the same key
afterwards. -/
theorem feed_norm {s s' : PState} {c : Code} (hs : s.FewArgs) (h : feed s c = some s') :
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
  · have hle := hs _ _ _ hm
    have hn : s.norm.mode = .ops op (List.replicate args.length (.reg 0)) tok.norm := by
      simp [PState.norm, hm, Mode.norm, Nat.min_eq_left hle]
    have hlen := op.slots_length_le
    unfold feed at h ⊢
    rw [hm] at h; rw [hn]
    simp only [List.length_replicate] at h ⊢
    by_cases hd : c.isDigit = true
    · simp only [hd, ↓reduceIte] at h ⊢
      cases tok <;> simp [Tok.norm] at h ⊢
      · obtain ⟨h1, rfl⟩ := h
        exact ⟨h1, by simp [Mode.norm, Tok.norm]⟩
      · obtain ⟨h0, h2, rfl⟩ := h
        refine ⟨⟨h0, fun h' => by have := h2 h'; omega⟩, ?_⟩
        simp only [Mode.norm, Tok.norm, List.length_replicate, Mode.ops.injEq, Tok.num.injEq,
          true_and]
        omega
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
          refine ⟨_, by simp only [hlt, ↓reduceIte]; rfl, ?_⟩
          simp only [Mode.norm, List.length_append, List.length_replicate, List.length_singleton]
        · simp [hlt] at h
    · simp only [hc, ↓reduceIte] at h ⊢
      cases hcl : s.close with
      | none => simp [hcl] at h
      | some s1 =>
        obtain ⟨hs1, t1, ht1, ht1m⟩ := close_norm hm hcl s.norm
          (by rw [hn]; simp [Mode.norm, Nat.min_eq_left hle])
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

/-! ## The converse of `feed_norm`

The key replaces finished operands by registers. That changes no instruction's fate because a
parsed state's first finished operand is a register whenever the opcode takes more than one
(the first slot of each such opcode takes only a register). -/

theorem Op.slots_head {op : Op} (h : 1 < op.slots.length) : op.slots[0]? = some .reg := by
  cases op <;> simp_all [Op.slots]

/-- The first finished operand is a register, and a number in progress is not in the first
slot of an opcode with more than one. -/
def PState.ArgsFit (s : PState) : Prop :=
  ∀ op args tok, s.mode = .ops op args tok →
    (∀ a rest, args = a :: rest → ∃ r, a = .reg r) ∧
    (args = [] → 1 < op.slots.length → ∀ n, tok ≠ .num n)

theorem PState.argsFit_of_idle {s : PState} (h : s.mode = .idle) : s.ArgsFit := by
  intro _ _ _ h'; rw [h] at h'; cases h'

theorem PState.opcode_argsFit {s s' : PState} {c : Code} (hs : s.ArgsFit)
    (h : s.opcode c = some s') : s'.ArgsFit := by
  unfold PState.opcode at h
  split at h
  · cases h; intro _ _ _ hm; cases hm; simp
  · cases h; exact hs
  · cases h

theorem feed_argsFit {s s' : PState} {c : Code} (hs : s.ArgsFit) (h : feed s c = some s') :
    s'.ArgsFit := by
  unfold feed at h
  rcases hm : s.mode with _ | ⟨op, args, tok⟩ | bits <;> rw [hm] at h <;> simp only at h
  · split at h
    · cases h; intro _ _ _ h; cases h
    · exact PState.opcode_argsFit hs h
  · obtain ⟨hhead, htok⟩ := hs _ _ _ hm
    have hreg : ∀ t : PState, ∀ r, t.mode = .ops op args (.reg r) → t.ArgsFit := by
      intro t r ht op' args' tok' h'
      rw [ht] at h'; cases h'
      exact ⟨hhead, fun _ _ _ h => by cases h⟩
    split at h
    · split at h
      · split at h
        · cases h
        · next hslot =>
          cases h
          intro op' args' tok' h'
          cases h'
          refine ⟨hhead, fun ha hl _ _ => hslot ?_⟩
          subst ha
          simp [Op.slots_head hl]
      · next n =>
        split at h
        · cases h
        · split at h
          · cases h
          · cases h
            intro op' args' tok' h'
            cases h'
            exact ⟨hhead, fun ha hl _ _ => htok ha hl n rfl⟩
      · cases h
    · split at h
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h; exact hreg _ _ rfl
            · split at h
              · cases h; exact hreg _ _ rfl
              · cases h
        · cases h
      · split at h
        · split at h
          · next a hfin =>
            split at h
            · next hlt =>
              cases h
              intro op' args' tok' h'
              cases h'
              refine ⟨fun a0 rest he => ?_, fun he => by simp at he⟩
              cases args with
              | nil =>
                simp only [List.nil_append, List.cons.injEq] at he
                obtain ⟨rfl, -⟩ := he
                cases tok with
                | none => simp [Tok.finish] at hfin
                | num n => exact absurd rfl (htok rfl (by simpa using hlt) n)
                | reg r => simp only [Tok.finish, Option.some.injEq] at hfin; exact ⟨r, hfin.symm⟩
              | cons b bs =>
                simp only [List.cons_append, List.cons.injEq] at he
                obtain ⟨rfl, -⟩ := he
                exact hhead _ _ rfl
            · cases h
          · cases h
        · cases hcl : s.close with
          | none => simp [hcl] at h
          | some s1 =>
            simp only [hcl, bind, Option.bind] at h
            have hidle := PState.close_idle hm hcl
            split at h
            · cases h; intro _ _ _ h; cases h
            · exact PState.opcode_argsFit (PState.argsFit_of_idle hidle) h
  · cases h

theorem BState.feedBit_argsFit {s t : BState} {b : Bool} (hs : s.ps.ArgsFit)
    (h : s.feedBit b = some t) : t.ps.ArgsFit := by
  unfold BState.feedBit at h
  split at h
  · cases h; intro _ _ _ h; cases h
  · dsimp only at h
    split at h
    · split at h
      · cases h; exact hs
      · cases h
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨ps', hf, rfl⟩ := h
        exact feed_argsFit hs hf
      · cases h

theorem PState.opcode_isSome (s : PState) (c : Code) : (s.opcode c).isSome = (opOf c).isSome := by
  unfold PState.opcode
  split <;> simp_all

theorem close_isSome_of_norm {s : PState} {op : Op} {args : List Arg} {tok : Tok}
    (hm : s.mode = .ops op args tok) (hs : s.FewArgs) (hfit : s.ArgsFit)
    (h : s.norm.close.isSome) : s.close.isSome := by
  have hle := hs _ _ _ hm
  obtain ⟨hhead, -⟩ := hfit _ _ _ hm
  have hn : s.norm.mode = .ops op (List.replicate args.length (.reg 0)) tok.norm := by
    simp [PState.norm, hm, Mode.norm, Nat.min_eq_left hle]
  unfold PState.close at h ⊢
  rw [hn] at h
  rw [hm]
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩
  · cases op <;> cases tok <;> simp_all [Op.build, Tok.finish, Tok.norm]
  · obtain ⟨r, rfl⟩ := hhead _ _ rfl
    cases op <;> cases tok <;> simp_all [Op.build, Tok.finish, Tok.norm]
  · obtain ⟨r, rfl⟩ := hhead _ _ rfl
    cases op <;> cases a2 <;> cases tok <;> simp_all [Op.build, Tok.finish, Tok.norm]
  · simp at hle

/-- **The converse of `feed_norm`.** Whatever `feed` accepts on a parsed state's key, it accepts
on the state too, unless it is a letter past the next new register. -/
theorem feed_isSome_of_norm {s : PState} {c : Code} (hs : s.FewArgs) (hfit : s.ArgsFit)
    (hb : s.badLetter c = false) (h : (feed s.norm c).isSome) : (feed s c).isSome := by
  rcases hm : s.mode with _ | ⟨op, args, tok⟩ | bits
  · have hn : s.norm.mode = .idle := by simp [PState.norm, hm, Mode.norm]
    unfold feed at h ⊢
    rw [hn] at h; rw [hm]
    simp only at h ⊢
    split <;> simp_all [PState.opcode_isSome]
  · have hle := hs _ _ _ hm
    have hn : s.norm.mode = .ops op (List.replicate args.length (.reg 0)) tok.norm := by
      simp [PState.norm, hm, Mode.norm, Nat.min_eq_left hle]
    have hcl := close_isSome_of_norm hm hs hfit
    unfold feed at h ⊢
    rw [hn] at h; rw [hm]
    simp only [List.length_replicate] at h ⊢
    by_cases hd : c.isDigit = true
    · simp only [hd, ↓reduceIte] at h ⊢
      cases tok <;> simp_all [Tok.norm]
      split_ifs at h ⊢ <;> simp_all
      omega
    by_cases hl : c.isLetter = true
    · simp only [hd, hl, ↓reduceIte] at h ⊢
      have hr : c.val - 97 ≤ s.nregs := by
        simp only [PState.badLetter, hl, Bool.true_and, decide_eq_false_iff_not] at hb; omega
      cases tok <;> simp_all [Tok.norm, PState.norm]
      split_ifs <;> simp_all
      omega
    simp only [Bool.not_eq_true] at hd hl
    simp only [hd, hl, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hc : c.val = 44
    · simp only [hc, ↓reduceIte] at h ⊢
      cases tok <;> simp_all [Tok.norm, Tok.finish]
    · simp only [hc, ↓reduceIte] at h ⊢
      cases hc1 : s.norm.close with
      | none => simp [hc1] at h
      | some t1 =>
        obtain ⟨s1, hs1⟩ := Option.isSome_iff_exists.mp (hcl (by simp [hc1]))
        simp only [hc1, hs1, bind, Option.bind] at h ⊢
        split <;> simp_all [PState.opcode_isSome]
  · simp [PState.norm, hm, Mode.norm, feed] at h

theorem Mode.norm_mem_allModes (m : Mode) (hm : ∀ b, m ≠ .data b) : m.norm ∈ allModes := by
  cases m with
  | idle => simp [allModes, Mode.norm]
  | data b => exact absurd rfl (hm b)
  | ops op args tok =>
    simp only [allModes, Mode.norm, List.mem_cons, reduceCtorEq, List.mem_flatMap, List.mem_map,
      List.mem_range, false_or]
    refine ⟨op, by cases op <;> simp [allOps], min args.length 2, by omega, tok.norm, ?_, rfl⟩
    cases tok with
    | none => simp [allToks, Tok.norm]
    | reg => simp [allToks, Tok.norm]
    | num n => simp [allToks, Tok.norm]

theorem PState.norm_mem {s : PState} (hm : ∀ b, s.mode ≠ .data b) : s.norm ∈ allKeys :=
  List.mem_map_of_mem (s.mode.norm_mem_allModes hm)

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

theorem succVal_key (T : Array Nat) (i : Nat) : succVal T (2 + i) = T.getD i tailDt := by
  simp [succVal, show 2 + i ≠ 1 by omega]

/-- At the last bit of a character, the potential after it is `128` times the table entry the
check used. -/
theorem Tables.pot_after_char (tb : Tables) {ps ps' : PState} {c : Code} (hps : ps.FewArgs)
    (h : feed ps c = some ps') : tb.pot ⟨ps', 0, 0⟩ = 128 * tb.tf ps.norm c.val := by
  obtain ⟨t, ht, htn⟩ := feed_norm hps h
  simp only [Tables.tf, succCode, c.isLt, ↓reduceDIte, Fin.eta, ht]
  rcases hm : ps'.mode with _ | ⟨op, args, tok⟩ | bits
  · have : t.mode = .idle := by
      rw [hm] at htn; cases h' : t.mode <;> simp_all [Mode.norm]
    have hi := Mode.idx_norm t.mode
    rw [htn, hm, ← hm, Mode.idx_norm] at hi
    simp [Tables.pot, hm, this, Tables.q, pow2, succVal_key, Tables.t]
  · have : ∃ op' args' tok', t.mode = .ops op' args' tok' := by
      rw [hm] at htn; cases h' : t.mode <;> simp_all [Mode.norm]
    obtain ⟨op', args', tok', ht'⟩ := this
    have hi := Mode.idx_norm t.mode
    rw [htn, hm, ← hm, Mode.idx_norm] at hi
    simp [Tables.pot, hm, ht', Tables.q, pow2, succVal_key, Tables.t]
    rw [← hm, ← ht', hi]
  · have : ∃ b, t.mode = .data b := by
      rw [hm] at htn; cases h' : t.mode <;> simp_all [Mode.norm]
    obtain ⟨b, hb⟩ := this
    simp [Tables.pot, hm, hb, tailE, succVal]

def potOpt (tb : Tables) (o : Option BState) : Nat := (o.map tb.pot).getD 0

theorem pot_step (tb : Tables) (hok : tb.ok = true) {s : BState} (hs : s.InProgram)
    (hwf : s.WF) (hfa : s.ps.FewArgs) :
    potOpt tb (s.feedBit false) + potOpt tb (s.feedBit true) ≤ 2 * tb.pot s := by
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
          rw [tb.pot_after_char hfa hf]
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

theorem tail_mul_le_of_tailN {p : Word} {E x : ℝ≥0∞} (h : ∀ n, tailN n p * E ≤ x) :
    tail p * E ≤ x := by
  classical
  rw [tail, ← ENNReal.tsum_mul_right]
  simp_rw [ite_mul, zero_mul]
  refine tsum_le_of_length_le fun n => ?_
  have := h n
  rw [tailN, ← ENNReal.tsum_mul_right] at this
  simpa only [ite_mul, zero_mul] using this

theorem tailN_le_pot_data (tb : Tables) {s : BState} (hd : ¬ s.InProgram) (n : Nat) (p : Word) :
    tailN n p * tailE ≤ weight p * tb.pot s := by
  rw [tb.pot_data hd]
  gcongr
  exact (tailN_le_tail _ _).trans (tail_le_weight p)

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
    · exact tailN_le_pot_data tb hd _ _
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
          2 * tb.pot s := by exact_mod_cast pot_step tb hok hd hwf (parse_fewArgs hp)
      calc (tailN n (p ++ [false]) + tailN n (p ++ [true])) * tailE
          ≤ weight p * 2⁻¹ * potOpt tb (s.feedBit false) +
              weight p * 2⁻¹ * potOpt tb (s.feedBit true) := by
            rw [add_mul]; exact add_le_add (hb false) (hb true)
        _ = weight p * (2⁻¹ * (potOpt tb (s.feedBit false) + potOpt tb (s.feedBit true) :
              ℝ≥0∞)) := by ring
        _ ≤ weight p * (2⁻¹ * (2 * tb.pot s)) := by gcongr
        _ = weight p * tb.pot s := by
            rw [← mul_assoc 2⁻¹, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    · exact tailN_le_pot_data tb hd _ _

/-- **The potential bound.** For any tables, the words extending `p` weigh at most
`2^{-|p|} · pot s / tailE`, where `s` is the parser state of `p`. -/
theorem tail_le_pot (tb : Tables) {p : Word} {s : BState} (hp : parse p = some s) :
    tail p * tailE ≤ weight p * tb.potIf tb.ok s := by
  unfold Tables.potIf
  split
  · next hok => exact tail_mul_le_of_tailN fun n => tailN_le_pot tb hok n p s hp (parse_wf hp)
  · gcongr
    exact tail_le_weight p

end Chaitin.U
