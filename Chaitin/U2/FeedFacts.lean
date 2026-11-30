module

public import Chaitin.U2.Potential

/-!
# Facts about `feed` for the explorers' soundness

`feed` is a long case split; the facts the soundness proofs need about it are read off two
lemmas, so that only these follow its branches:
* `feed_ops`: inside an instruction, `feed` either finishes the instruction and starts the next
  symbol (`close`, then `start`), or keeps the finished code and either extends the operand in
  progress (a letter, or a digit in a slot that takes constants, which is never the first) or
  finishes it as the next operand;
* `feed_map_key`: on a well-formed state (`PState.WF`, true of every parsed state by
  `parse_wf`), `feed` accepts the same symbols as on its key (`PState.key`), with the same keys
  afterwards.

From them: `feed_ext` (the parser only appends finished instructions, used for
`Chaitin.U2.done_prefix_body`), `feed_wf`, and `feed_key`.
-/

@[expose] public section

namespace Chaitin.U2

/-! ## One symbol inside an instruction -/

theorem slots_zero (op : Op) : (op.slots[0]?).getD false = false := by cases op <;> rfl

theorem feed_ops {s t : PState} {c : Code} {op : Op} {args : List Arg} {tok : Tok}
    (hm : s.mode = .ops op args tok) (h : feed s c = some t) :
    (∃ s1, s.close = some s1 ∧ s1.start c = some t) ∨
    (t.done = s.done ∧
      ((t.nregs = s.nregs ∧ ((∃ v, t.mode = .ops op args (.name v)) ∨
          (args ≠ [] ∧ ∃ n z, t.mode = .ops op args (.num n z)))) ∨
        ∃ a, finishTok s.nregs tok = some (a, t.nregs) ∧ t.mode = .ops op (args ++ [a]) .none)) := by
  unfold feed at h
  rw [hm] at h
  simp only at h
  split at h
  · split at h
    · split at h
      · cases h; exact .inr ⟨rfl, .inl ⟨rfl, .inl ⟨_, rfl⟩⟩⟩
      · cases h
    · cases h
  split at h
  · split at h
    · cases h
    · next hc =>
      have hne : args ≠ [] := by
        rintro rfl
        simp [slots_zero] at hc
      split at h
      · cases h; exact .inr ⟨rfl, .inl ⟨rfl, .inr ⟨hne, _, _, rfl⟩⟩⟩
      · split at h
        · cases h
        · cases h; exact .inr ⟨rfl, .inl ⟨rfl, .inr ⟨hne, _, _, rfl⟩⟩⟩
      · cases h
  split at h
  · split at h
    · next a n hf =>
      split at h
      · cases h; exact .inr ⟨rfl, .inr ⟨a, hf, rfl⟩⟩
      · cases h
    · cases h
  · cases hcl : s.close with
    | none => simp [hcl] at h
    | some s1 =>
      simp only [hcl, Option.bind_eq_bind, Option.bind_some] at h
      exact .inl ⟨s1, rfl, h⟩

/-- What `feed` does: at `idle` it starts an instruction, inside one it either finishes it and
starts the next or stays inside it, and in the data it fails. -/
theorem feed_cases {s t : PState} {c : Code} (h : feed s c = some t) :
    (s.mode = .idle ∧ s.start c = some t) ∨
    ∃ op args tok, s.mode = .ops op args tok ∧
      ((∃ s1, s.close = some s1 ∧ s1.start c = some t) ∨
      (t.done = s.done ∧
        ((t.nregs = s.nregs ∧ ((∃ v, t.mode = .ops op args (.name v)) ∨
            (args ≠ [] ∧ ∃ n z, t.mode = .ops op args (.num n z)))) ∨
          ∃ a, finishTok s.nregs tok = some (a, t.nregs) ∧
            t.mode = .ops op (args ++ [a]) .none))) := by
  rcases hm : s.mode with _ | ⟨op, args, tok⟩ | bits
  · unfold feed at h; rw [hm] at h; exact .inl ⟨rfl, h⟩
  · exact .inr ⟨op, args, tok, rfl, feed_ops hm h⟩
  · simp [feed, hm] at h

/-- `start` begins `%` (with no data yet) or an instruction. -/
theorem PState.start_cases {s t : PState} {c : Code} (h : s.start c = some t) :
    t = { s with done := .halt :: s.done, mode := .data [] } ∨
      ∃ op, t = { s with mode := .ops op [] .none } := by
  unfold PState.start at h
  split at h
  · cases h; exact .inl rfl
  · cases ho : opOf c <;>
      simp only [ho, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h
    exact .inr ⟨_, h.symm⟩

/-- Inside an instruction, unless `feed` finishes it, the state stays inside it. -/
theorem feed_ops_mode {s t : PState} {op : Op} {args : List Arg} {tok : Tok}
    (h : (t.nregs = s.nregs ∧ ((∃ v, t.mode = .ops op args (.name v)) ∨
          (args ≠ [] ∧ ∃ n z, t.mode = .ops op args (.num n z)))) ∨
        ∃ a, finishTok s.nregs tok = some (a, t.nregs) ∧ t.mode = .ops op (args ++ [a]) .none) :
    ∀ bits, t.mode ≠ .data bits := by
  rcases h with ⟨-, ⟨v, ht⟩ | ⟨-, n, z, ht⟩⟩ | ⟨a, -, ht⟩ <;> simp [ht]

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
  rcases PState.start_cases h with rfl | ⟨op, rfl⟩
  · exact ⟨⟨[.halt], rfl⟩, Nat.le_refl _⟩
  · exact PState.Ext.refl _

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
        simp only [Option.bind_eq_bind, Option.bind_some, hb, Option.some.injEq] at h
        subst h
        exact ⟨⟨[i], rfl⟩, finishTok_nregs ha⟩
  · cases h

theorem feed_ext {s t : PState} {c : Code} (h : feed s c = some t) : s.Ext t := by
  rcases feed_cases h with ⟨-, h⟩ | ⟨_, _, _, _, ⟨s1, h1, h2⟩ | ⟨hd, ⟨hn, -⟩ | ⟨a, hf, -⟩⟩⟩
  · exact start_ext h
  · exact (close_ext h1).trans (start_ext h2)
  · exact ⟨⟨[], by simp [hd]⟩, Nat.le_of_eq hn.symm⟩
  · exact ⟨⟨[], by simp [hd]⟩, finishTok_nregs hf⟩

theorem feedBit_ext {x y : BState} {b : Bool} (h : x.feedBit b = some y) : x.ps.Ext y.ps := by
  unfold BState.feedBit at h
  split at h
  · cases h; exact ⟨⟨[], rfl⟩, Nat.le_refl _⟩
  · unfold BState.feedProg at h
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
  | [], x, y, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact PState.Ext.refl _
  | b :: u, x, y, h => by
    rw [List.foldlM_cons] at h
    cases hb : x.feedBit b with
    | none => simp [hb] at h
    | some x' =>
      simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
      exact (feedBit_ext hb).trans (foldlM_feedBit_ext u x' y h)

/-! ## Well-formed parser states -/

/-- The first operand of an instruction is a register: no constant is in progress in the first
slot, and a finished first operand is a register. -/
def PState.WF (s : PState) : Prop :=
  ∀ op args tok, s.mode = .ops op args tok →
    (args = [] → ∀ n z, tok ≠ .num n z) ∧ ∀ a ∈ args.head?, ∃ r, a = .reg r

theorem start_wf {s t : PState} {c : Code} (h : s.start c = some t) : t.WF := by
  rcases PState.start_cases h with rfl | ⟨op, rfl⟩
  · intro op args tok hm; cases hm
  · intro op' args tok hm
    simp only [Mode.ops.injEq] at hm
    obtain ⟨-, rfl, rfl⟩ := hm
    simp

theorem feed_wf {s t : PState} {c : Code} (hs : s.WF) (h : feed s c = some t) : t.WF := by
  rcases hm : s.mode with _ | ⟨op, args, tok⟩ | bits
  · unfold feed at h; rw [hm] at h; exact start_wf h
  · have hw := hs op args tok hm
    rcases feed_ops hm h with ⟨s1, -, h2⟩ | ⟨-, ⟨-, ⟨v, ht⟩ | ⟨hne, n, z, ht⟩⟩ | ⟨a, hf, ht⟩⟩
    · exact start_wf h2
    all_goals
      intro op' args' tok' hm'
      rw [ht, Mode.ops.injEq] at hm'
      obtain ⟨rfl, rfl, rfl⟩ := hm'
    · exact ⟨(fun _ _ _ h => by cases h), hw.2⟩
    · exact ⟨fun h => absurd h hne, hw.2⟩
    · refine ⟨(fun _ _ _ h => by cases h), fun x hx => ?_⟩
      cases args with
      | nil =>
        simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx
        cases tok with
        | none => simp [finishTok] at hf
        | name v =>
          simp only [finishTok, Option.some.injEq, Prod.mk.injEq] at hf
          exact ⟨_, hf.1.symm⟩
        | num k z => exact absurd rfl (hw.1 rfl k z)
      | cons a l => exact hw.2 x (by simpa using hx)
  · simp [feed, hm] at h

theorem feedBit_wf {x y : BState} {b : Bool} (hx : x.ps.WF) (h : x.feedBit b = some y) :
    y.ps.WF := by
  unfold BState.feedBit at h
  split at h
  · next bits hm =>
    cases h
    intro op args tok hm'
    simp at hm'
  · unfold BState.feedProg at h
    split at h
    · split at h
      · cases h; exact hx
      · cases h
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨t, hf, rfl⟩ := h
        exact feed_wf hx hf
      · cases h

theorem foldlM_feedBit_wf : ∀ (u : Word) (x y : BState), x.ps.WF →
    u.foldlM BState.feedBit x = some y → y.ps.WF
  | [], x, y, hx, h => by cases h; exact hx
  | b :: u, x, y, hx, h => by
    simp only [List.foldlM_cons] at h
    cases hb : x.feedBit b with
    | none => simp [hb] at h
    | some x' =>
      simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
      exact foldlM_feedBit_wf u x' y (feedBit_wf hx hb) h

theorem parse_wf {p : Word} {x : BState} (hp : parse p = some x) : x.ps.WF :=
  foldlM_feedBit_wf p _ _ (fun _ _ _ h => by cases h) hp

/-! ## `feed` on keys -/

theorem start_key {s t : PState} (h : s.nregs = t.nregs) (c : Code) :
    (s.start c).map PState.key = (t.start c).map PState.key := by
  unfold PState.start
  split
  · simp [PState.key, Mode.key, h]
  · cases opOf c <;> simp [PState.key, Mode.key, h]

/-- On a well-formed state, an instruction builds iff it builds on the key. -/
theorem build_isSome_key {op : Op} {args : List Arg} {a a' : Arg}
    (hw : ∀ x ∈ args.head?, ∃ r, x = .reg r)
    (ha : (∃ r, a = .reg r ∧ a' = .reg r) ∨ (∃ k m, a = .const k ∧ a' = .const m)) :
    (op.build (args ++ [a])).isSome =
      (op.build (List.replicate args.length (.reg 0) ++ [a'])).isSome := by
  rcases ha with ⟨r, rfl, rfl⟩ | ⟨k, m, rfl, rfl⟩ <;>
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩ <;>
    (try obtain ⟨r1, rfl⟩ := hw a1 rfl) <;>
    cases op <;> (try cases a2) <;> simp [Op.build, List.replicate_succ]

theorem finishTok_kind (n : Nat) (tok : Tok) :
    (finishTok n tok = none ∧ finishTok n tok.key = none) ∨
    ∃ a a' m, finishTok n tok = some (a, m) ∧ finishTok n tok.key = some (a', m) ∧
      ((∃ r, a = .reg r ∧ a' = .reg r) ∨ (∃ k m, a = .const k ∧ a' = .const m)) := by
  cases tok with
  | none => exact .inl ⟨rfl, rfl⟩
  | name v => exact .inr ⟨_, _, _, rfl, rfl, .inl ⟨_, rfl, rfl⟩⟩
  | num k z => exact .inr ⟨_, _, _, rfl, rfl, .inr ⟨_, _, rfl, rfl⟩⟩

theorem close_map_key {s : PState} {op : Op} {args : List Arg} {tok : Tok}
    (hm : s.mode = .ops op args tok) (hw : ∀ x ∈ args.head?, ∃ r, x = .reg r) :
    s.close.map PState.nregs = s.key.close.map PState.nregs := by
  unfold PState.close
  have hk : s.key.mode = .ops op (List.replicate args.length (.reg 0)) tok.key := by
    simp [PState.key, hm, Mode.key]
  rw [hm, hk]
  have hnr : s.key.nregs = s.nregs := rfl
  simp only [hnr]
  rcases finishTok_kind s.nregs tok with ⟨h1, h2⟩ | ⟨a, a', m, h1, h2, ha⟩
  · simp [h1, h2]
  · simp only [h1, h2, Option.bind_eq_bind, Option.bind_some]
    have := build_isSome_key (op := op) hw ha
    cases hb : op.build (args ++ [a]) <;>
      cases hb' : op.build (List.replicate args.length (.reg 0) ++ [a']) <;> simp_all

/-- **`feed` on keys**: on a well-formed state, `feed` accepts what it accepts on the key, with
the same keys afterwards. -/
theorem feed_map_key {s : PState} (hs : s.WF) (c : Code) :
    (feed s c).map PState.key = (feed s.key c).map PState.key := by
  have hnr : s.key.nregs = s.nregs := rfl
  rcases hm : s.mode with _ | ⟨op, args, tok⟩ | bits
  · have hk : s.key.mode = .idle := by simp [PState.key, hm, Mode.key]
    unfold feed
    rw [hm, hk]
    exact start_key hnr.symm c
  · have hw := hs op args tok hm
    have hk : s.key.mode = .ops op (List.replicate args.length (.reg 0)) tok.key := by
      simp [PState.key, hm, Mode.key]
    unfold feed
    rw [hm, hk]
    simp only [List.length_replicate, hnr]
    by_cases hl : c.val < 8
    · simp only [hl, ↓reduceIte]
      cases tok <;> simp only [Tok.key] <;> (try split) <;> simp [PState.key, Mode.key, Tok.key]
    simp only [hl, ↓reduceIte]
    by_cases hd : c.val = 14 ∨ c.val = 15
    · simp only [hd, ↓reduceIte]
      split
      · rfl
      · cases tok with
        | name v => rfl
        | none => simp [PState.key, Mode.key, Tok.key]
        | num k z => cases z <;> simp [PState.key, Mode.key, Tok.key]
    simp only [hd, ↓reduceIte]
    by_cases hc : c.val = 9
    · simp only [hc, ↓reduceIte]
      rcases finishTok_kind s.nregs tok with ⟨h1, h2⟩ | ⟨a, a', m, h1, h2, -⟩
      · simp [h1, h2]
      · simp only [h1, h2]
        split <;> simp [PState.key, Mode.key, Tok.key]
    · simp only [hc, ↓reduceIte]
      have hcl := close_map_key hm hw.2
      cases h1 : s.close with
      | none =>
        rw [h1] at hcl
        cases h2 : s.key.close with
        | none => simp
        | some t => rw [h2] at hcl; cases hcl
      | some s1 =>
        rw [h1] at hcl
        cases h2 : s.key.close with
        | none => rw [h2] at hcl; cases hcl
        | some t1 =>
          rw [h2] at hcl
          simp only [Option.map_some, Option.some.injEq] at hcl
          simp only [Option.bind_eq_bind, Option.bind_some]
          exact start_key hcl c
  · simp [feed, hm, PState.key, Mode.key]

/-- Whatever `feed` accepts on a well-formed state, it accepts on the state's key, with the same
key afterwards. -/
theorem feed_key {s s' : PState} (hs : s.WF) {c : Code} (h : feed s c = some s') :
    ∃ t, feed s.key c = some t ∧ t.key = s'.key := by
  have e := feed_map_key hs c
  rw [h] at e
  cases ht : feed s.key c with
  | none => rw [ht] at e; cases e
  | some t => rw [ht] at e; exact ⟨t, rfl, (Option.some.inj e).symm⟩

end Chaitin.U2
