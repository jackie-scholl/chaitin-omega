import Mathlib.Algebra.BigOperators.Fin
import Chaitin.Explore

/-!
# Parser lemmas

`parse` fails on a prefix only if it fails on every extension (`parse_append`), and its early
rejection of partial characters changes nothing (`decode_eq_decodeLazy`). After `%` every
further bit is data (`foldlM_feedBit_data`, `decode_app`, `decode_extend`), and a word whose
parser is still in program text doesn't halt (`not_halts_of_prog`). At a character boundary in
program text, `parse` reads the 7 bits of a character exactly as `feed` reads the character
(`parse_char`), and no word that ends inside the character halts (`not_halts_inside`).
-/

namespace Chaitin

/-! ## `foldlM` over `Option` -/

theorem List.foldlM_option_inv {σ α : Type _} {f : σ → α → Option σ} (I : σ → Prop)
    (hf : ∀ s a t, I s → f s a = some t → I t) :
    ∀ (w : List α) {s t}, I s → w.foldlM f s = some t → I t := by
  intro w
  induction w with
  | nil => intro s t hs h; simp at h; exact h ▸ hs
  | cons a w ih =>
    intro s t hs h
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h⟩ := h
    exact ih (hf s a s1 hs h1) h

theorem List.foldlM_option_mono {σ α : Type _} {f g : σ → α → Option σ}
    (hfg : ∀ s a t, f s a = some t → g s a = some t) :
    ∀ (w : List α) {s t}, w.foldlM f s = some t → w.foldlM g s = some t := by
  intro w
  induction w with
  | nil => intro s t h; simpa using h
  | cons a w ih =>
    intro s t h
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨s1, h1, h⟩ := h
    exact ⟨s1, hfg _ _ _ h1, ih h⟩

/-! ## The parser

`parse` fails on a prefix only if it fails on every extension (`parse_append`), and its early
rejection of partial characters changes nothing (`decode_eq_decodeLazy`). -/

theorem parse_append (p u : Word) :
    parse (p ++ u) = (parse p).bind fun s => u.foldlM BState.feedBit s := by
  simp [parse, List.foldlM_append]

theorem parse_eq_none_append {p : Word} (h : parse p = none) (u : Word) :
    parse (p ++ u) = none := by
  simp [parse_append, h]

theorem not_halts_of_parse_none {p : Word} (h : parse p = none) (u : Word) : ¬ Halts (p ++ u) :=
  fun ⟨_, _, hd, _⟩ => by simp [decode, parse_append, h] at hd

theorem Code.isAlpha_of_not (c : Code) (h : c.isAlpha = false) :
    opOf c = none ∧ c.isDigit = false ∧ c.isLetter = false ∧ c.val ≠ 44 ∧ c.val ≠ 37 := by
  simp only [Code.isAlpha, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, beq_eq_false_iff_ne,
    ne_eq, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem feed_eq_none_of_not_isAlpha (s : PState) (c : Code) (h : c.isAlpha = false) :
    feed s c = none := by
  obtain ⟨hop, hd, hl, h44, h37⟩ := c.isAlpha_of_not h
  have hopc : ∀ t : PState, t.opcode c = none := fun t => by simp [PState.opcode, hop]
  unfold feed
  split
  · rfl
  · simp [h37, hopc]
  · simp only [hd, hl, h44, Bool.false_eq_true, ↓reduceIte, h37, hopc]
    cases s.close <;> rfl

/-- The first `n` bits of an alphabet character are viable if its first `n + 1` bits are. -/
theorem viable_of_succ {n acc : Nat} (b : Bool) (hn : n < 7)
    (h : viable (n + 1) (2 * acc + b.toNat) = true) : viable n acc = true := by
  simp only [viable, List.any_eq_true, beq_iff_eq, Nat.shiftRight_eq_div_pow] at h ⊢
  obtain ⟨c, hc, heq⟩ := h
  refine ⟨c, hc, ?_⟩
  have h7 : 7 - n = (7 - (n + 1)) + 1 := by omega
  rw [h7, pow_succ, ← Nat.div_div_eq_div_mul, heq]
  cases b
  · simp
  · simp; omega

theorem isAlpha_eq_false_of_viable {x : Nat} (hx : x < 128) (h : viable 7 x = false) :
    Code.isAlpha ⟨x, hx⟩ = false := by
  by_contra ha
  simp only [Bool.not_eq_false] at ha
  have hmem : (⟨x, hx⟩ : Code) ∈ alphabet := by simp [alphabet, ha]
  have : viable 7 x = true := by
    simp only [viable, List.any_eq_true, beq_iff_eq]
    exact ⟨_, hmem, by simp⟩
  simp_all

def BState.InProgram (s : BState) : Prop := ∀ bits, s.ps.mode ≠ .data bits

theorem BState.feedBit_prog {s : BState} (hs : s.InProgram) (b : Bool) :
    s.feedBit b =
      if s.n + 1 < 7 then
        if viable (s.n + 1) (2 * s.acc + b.toNat) then some ⟨s.ps, s.n + 1, 2 * s.acc + b.toNat⟩
        else none
      else if h : 2 * s.acc + b.toNat < 128 then (feed s.ps ⟨_, h⟩).map (⟨·, 0, 0⟩)
      else none := by
  unfold BState.feedBit
  split
  · next bits h => exact absurd h (hs bits)
  · rfl

theorem BState.feedBitLazy_prog {s : BState} (hs : s.InProgram) (b : Bool) :
    s.feedBitLazy b =
      if s.n + 1 < 7 then some ⟨s.ps, s.n + 1, 2 * s.acc + b.toNat⟩
      else if h : 2 * s.acc + b.toNat < 128 then (feed s.ps ⟨_, h⟩).map (⟨·, 0, 0⟩)
      else none := by
  unfold BState.feedBitLazy
  split
  · next bits h => exact absurd h (hs bits)
  · rfl

/-- A partial character that no alphabet character starts with. -/
def BState.Doomed (s : BState) : Prop := s.InProgram ∧ s.n < 7 ∧ viable s.n s.acc = false

theorem BState.Doomed.feedBitLazy {s : BState} (h : s.Doomed) (b : Bool) :
    ∀ t, s.feedBitLazy b = some t → t.Doomed := by
  intro t ht
  obtain ⟨hp, hn, hv⟩ := h
  rw [BState.feedBitLazy_prog hp] at ht
  have hv' : viable (s.n + 1) (2 * s.acc + b.toNat) = false := by
    cases h' : viable (s.n + 1) (2 * s.acc + b.toNat)
    · rfl
    · rw [viable_of_succ b hn h'] at hv; exact absurd hv (by simp)
  split at ht
  · next hlt =>
    cases ht
    exact ⟨hp, hlt, hv'⟩
  · next hge =>
    split at ht
    · next hx =>
      have h7 : s.n + 1 = 7 := by omega
      rw [h7] at hv'
      rw [feed_eq_none_of_not_isAlpha _ _ (isAlpha_eq_false_of_viable hx hv')] at ht
      simp at ht
    · simp at ht

theorem BState.Doomed.foldlM {s : BState} (h : s.Doomed) :
    ∀ (w : Word) t, w.foldlM BState.feedBitLazy s = some t → t.Doomed :=
  fun w _ ht => List.foldlM_option_inv BState.Doomed (fun _ b _ hs h => hs.feedBitLazy b _ h) w h ht

theorem BState.Doomed.finish {s : BState} (h : s.Doomed) : s.finish = none := by
  unfold BState.finish PState.finish
  split
  · next bits hb => exact absurd hb (h.1 bits)
  · rfl

/-- Where the eager and lazy readers differ on one bit, the lazy one is doomed. -/
theorem BState.feedBitLazy_cases (s : BState) (b : Bool) (t : BState)
    (h : s.feedBitLazy b = some t) : s.feedBit b = some t ∨ (s.feedBit b = none ∧ t.Doomed) := by
  by_cases hp : s.InProgram
  · rw [BState.feedBitLazy_prog hp] at h
    rw [BState.feedBit_prog hp]
    split at h
    · next hlt =>
      cases h
      simp only [hlt, ↓reduceIte]
      cases hv : viable (s.n + 1) (2 * s.acc + b.toNat)
      · exact Or.inr ⟨rfl, hp, hlt, hv⟩
      · exact Or.inl rfl
    · next hge => simp only [hge, ↓reduceIte]; exact Or.inl h
  · simp only [BState.InProgram, ne_eq, not_forall, not_not] at hp
    obtain ⟨bits, hb⟩ := hp
    left
    unfold BState.feedBitLazy at h
    unfold BState.feedBit
    rw [hb] at h ⊢
    exact h

theorem foldlM_finish_eq (w : Word) : ∀ s : BState,
    (w.foldlM BState.feedBit s).bind BState.finish =
      (w.foldlM BState.feedBitLazy s).bind BState.finish := by
  induction w with
  | nil => intro s; rfl
  | cons b w ih =>
    intro s
    simp only [List.foldlM_cons]
    cases hl : s.feedBitLazy b with
    | none =>
      have : s.feedBit b = none := by
        cases he : s.feedBit b with
        | none => rfl
        | some t =>
          exfalso
          unfold BState.feedBit at he
          unfold BState.feedBitLazy at hl
          split at he
          · next bits hb => rw [hb] at hl; simp at hl
          · next hb =>
            split at hl
            · next bits' hb' => exact hb bits' hb'
            · split at he
              · next hlt => simp only [hlt, ↓reduceIte] at hl; simp at hl
              · next hge => simp only [hge, ↓reduceIte] at hl; rw [hl] at he; simp at he
      simp [this]
    | some t =>
      rcases s.feedBitLazy_cases b t hl with he | ⟨he, hd⟩
      · simp only [he]; exact ih t
      · cases hf : w.foldlM BState.feedBitLazy t with
        | none => simp [he, hf]
        | some t' => simp [he, hf, (hd.foldlM w t' hf).finish]

/-- Rejecting a partial character early rejects nothing that reading whole characters accepts. -/
theorem decode_eq_decodeLazy (w : Word) : decode w = decodeLazy w :=
  foldlM_finish_eq w BState.init

theorem not_halts_of_prog {p : Word} {s : BState} (hp : parse p = some s) (hs : s.InProgram) :
    ¬ Halts p := by
  rintro ⟨P, d, hd, _⟩
  simp only [decode, hp, Option.bind_some, BState.finish, PState.finish] at hd
  split at hd
  · next b hb => exact hs b hb
  · simp at hd

/-! ## Data after `%` -/

/-- After `%`, every further bit is a data bit. -/
theorem foldlM_feedBit_data (s : BState) (bits : List Bool) (hs : s.ps.mode = .data bits) :
    ∀ v : Word, v.foldlM BState.feedBit s =
      some { s with ps := { s.ps with mode := .data (bits ++ v) } } := by
  intro v
  induction v generalizing s bits with
  | nil => cases s with | mk ps n acc => cases ps; simp_all
  | cons b v ih =>
    simp only [List.foldlM_cons]
    have hf : s.feedBit b = some { s with ps := { s.ps with mode := .data (bits ++ [b]) } } := by
      unfold BState.feedBit; rw [hs]
    rw [hf]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ih _ (bits ++ [b]) rfl]
    simp

theorem decode_app {w v : Word} {P : Program} {d : List Bool}
    (hw : decode w = some (P, d)) {P' : Program} {d' : List Bool}
    (hwv : decode (w ++ v) = some (P', d')) : P' = P ∧ d' = d ++ v := by
  unfold decode parse at hw hwv
  cases hs : w.foldlM BState.feedBit BState.init with
  | none => simp [hs] at hw
  | some s =>
    rw [hs] at hw
    simp only [Option.bind_some] at hw
    rw [List.foldlM_append, hs] at hwv
    simp only [Option.bind_eq_bind, Option.bind_some] at hwv
    unfold BState.finish PState.finish at hw
    split at hw
    · next bits hbits =>
      rw [foldlM_feedBit_data s bits hbits v] at hwv
      simp only [Option.bind_some, BState.finish, PState.finish, Option.map_eq_some_iff] at hw hwv
      obtain ⟨P1, h1, h1'⟩ := hw
      obtain ⟨P2, h2, h2'⟩ := hwv
      simp only [Prod.mk.injEq] at h1' h2'
      refine ⟨?_, ?_⟩
      · rw [← h2'.1, ← h1'.1]; simpa [h1] using h2.symm
      · rw [← h2'.2, ← h1'.2]
    · simp at hw

/-- Words extending a word whose program part is complete share its program, and the extra
bits are data. -/
theorem decode_extend {p u : Word} {s : BState} {bits : List Bool} (hp : parse p = some s)
    (hb : s.ps.mode = .data bits) {P : Program} {d : List Bool}
    (h : decode (p ++ u) = some (P, d)) :
    buildProgram s.ps.done s.ps.nregs = some P ∧ d = bits ++ u := by
  unfold decode at h
  rw [parse_append, hp] at h
  simp only [Option.bind_some] at h
  rw [foldlM_feedBit_data s bits hb u] at h
  simp only [Option.bind_some, BState.finish, PState.finish, Option.map_eq_some_iff,
    Prod.mk.injEq] at h
  obtain ⟨P', hP', rfl, rfl⟩ := h
  exact ⟨hP', rfl⟩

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
    t.WF :=
  fun w _ _ hs h => List.foldlM_option_inv BState.WF (fun _ _ _ hs h => BState.feedBit_wf hs h) w hs h

theorem parse_wf {p : Word} {s : BState} (h : parse p = some s) : s.WF :=
  foldlM_wf p _ _ ⟨by decide, by decide⟩ h

/-! ## Reading the 7 bits of a character -/

theorem BState.feedBitLazy_of_feedBit {s t : BState} {b : Bool} (h : s.feedBit b = some t) :
    s.feedBitLazy b = some t := by
  by_cases hp : s.InProgram
  · rw [BState.feedBit_prog hp] at h
    rw [BState.feedBitLazy_prog hp]
    split at h
    · next hlt =>
      simp only [hlt, ↓reduceIte]
      split at h
      · exact h
      · simp at h
    · next hge => simp only [hge, ↓reduceIte]; exact h
  · simp only [BState.InProgram, ne_eq, not_forall, not_not] at hp
    obtain ⟨bits, hb⟩ := hp
    unfold BState.feedBit at h
    unfold BState.feedBitLazy
    rw [hb] at h ⊢
    exact h

theorem foldlM_lazy_of_eager : ∀ (w : Word) (s t : BState),
    w.foldlM BState.feedBit s = some t → w.foldlM BState.feedBitLazy s = some t :=
  fun w _ _ h => List.foldlM_option_mono (fun _ _ _ h => BState.feedBitLazy_of_feedBit h) w h

theorem foldlM_eager_of_lazy : ∀ (w : Word) (s t : BState),
    w.foldlM BState.feedBitLazy s = some t → ¬ t.Doomed → w.foldlM BState.feedBit s = some t := by
  intro w
  induction w with
  | nil => intro s t h _; simpa using h
  | cons b w ih =>
    intro s t h hd
    simp only [List.foldlM_cons] at h ⊢
    cases h1 : s.feedBitLazy b with
    | none => simp [h1] at h
    | some s1 =>
      rw [h1] at h
      rcases s.feedBitLazy_cases b s1 h1 with he | ⟨-, hs1⟩
      · rw [he]; exact ih s1 t h hd
      · exact absurd (hs1.foldlM w t h) hd

/-- The value of a bit string, most significant bit first. -/
def bitsVal (v : Word) : Nat := v.foldl (fun a b => 2 * a + b.toNat) 0

theorem foldlM_lazy_prog : ∀ (v : Word) (ps : PState) (n acc : Nat),
    (∀ bits, ps.mode ≠ .data bits) → n + v.length < 7 →
    v.foldlM BState.feedBitLazy ⟨ps, n, acc⟩ =
      some ⟨ps, n + v.length, v.foldl (fun a b => 2 * a + b.toNat) acc⟩ := by
  intro v
  induction v with
  | nil => intro ps n acc _ _; simp
  | cons b v ih =>
    intro ps n acc hp hn
    simp only [List.length_cons] at hn
    simp only [List.foldlM_cons, List.length_cons, List.foldl_cons]
    rw [BState.feedBitLazy_prog (s := ⟨ps, n, acc⟩) hp]
    simp only [show n + 1 < 7 by omega, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
    rw [ih ps (n + 1) _ hp (by omega)]
    congr 2
    omega

theorem toBits_val : ∀ c : Code, bitsVal c.toBits = c.val ∧ c.toBits.length = 7 := by decide

theorem foldlM_lazy_char (ps : PState) (hp : ∀ bits, ps.mode ≠ .data bits) (c : Code) :
    c.toBits.foldlM BState.feedBitLazy ⟨ps, 0, 0⟩ = (feed ps c).map (⟨·, 0, 0⟩) := by
  obtain ⟨hv, hl⟩ := toBits_val c
  have hne : c.toBits ≠ [] := by intro h; rw [h] at hl; simp at hl
  obtain ⟨u, b, hu⟩ : ∃ u b, c.toBits = u ++ [b] :=
    ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
  have hul : u.length = 6 := by rw [hu] at hl; simpa using hl
  have hval : 2 * u.foldl (fun a b => 2 * a + b.toNat) 0 + b.toNat = c.val := by
    rw [← hv, bitsVal, hu, List.foldl_append]; rfl
  rw [hu, List.foldlM_append, foldlM_lazy_prog u ps 0 0 hp (by omega)]
  simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, hul,
    zero_add]
  rw [BState.feedBitLazy_prog (s := ⟨ps, 6, _⟩) hp]
  simp only [show ¬ (6 + 1 < 7) by omega, ↓reduceIte, hval, c.isLt, ↓reduceDIte, Fin.eta]
  cases feed ps c <;> rfl

theorem not_doomed_boundary (ps : PState) : ¬ (⟨ps, 0, 0⟩ : BState).Doomed := by
  rintro ⟨-, -, h⟩
  simp only at h
  rw [show viable 0 0 = true by decide] at h
  exact Bool.noConfusion h

/-- At a character boundary in program text, reading the 7 bits of `c` is reading `c`. -/
theorem parse_char {p : Word} {s : BState} (hp : parse p = some s) (hs : s.InProgram)
    (hn : s.n = 0) (c : Code) : parse (p ++ c.toBits) = (feed s.ps c).map (⟨·, 0, 0⟩) := by
  have hwf := parse_wf hp
  obtain ⟨ps, n, acc⟩ := s
  simp only at hn
  subst hn
  have hacc : acc = 0 := by have := hwf.2; simp at this; omega
  subst hacc
  have hl := foldlM_lazy_char ps hs c
  rw [parse_append, hp]
  simp only [Option.bind_some]
  cases he : c.toBits.foldlM BState.feedBit ⟨ps, 0, 0⟩ with
  | some t =>
    have := foldlM_lazy_of_eager _ _ _ he
    rw [hl] at this
    exact this.symm
  | none =>
    cases hf : feed ps c with
    | none => rfl
    | some ps' =>
      have := foldlM_eager_of_lazy _ _ _ (hl.trans (by simp [hf])) (not_doomed_boundary ps')
      rw [he] at this
      simp at this

/-- No word that ends inside the character after a boundary in program text halts. -/
theorem not_halts_inside {p : Word} {s : BState} (hp : parse p = some s) (hs : s.InProgram)
    (hn : s.n = 0) {v : Word} (hv : v.length < 7) : ¬ Halts (p ++ v) := by
  cases h : parse (p ++ v) with
  | none => simpa using not_halts_of_parse_none h []
  | some t =>
    apply not_halts_of_prog h
    rw [parse_append, hp] at h
    simp only [Option.bind_some] at h
    obtain ⟨ps, n, acc⟩ := s
    simp only at hn
    have := foldlM_lazy_of_eager v _ t h
    rw [foldlM_lazy_prog v ps n acc hs (by omega)] at this
    cases this
    exact hs

/-! ## Letters past the declared registers -/

theorem feed_badLetter {ps : PState} {c : Code} (h : ps.badLetter c = true) : feed ps c = none := by
  simp only [PState.badLetter, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hr⟩ := h
  have hl' := hl
  simp only [Code.isLetter, Bool.and_eq_true, decide_eq_true_eq] at hl'
  have hd : c.isDigit = false := by simp [Code.isDigit]; omega
  have hop : opOf c = none := by
    unfold opOf
    split <;> first | rfl | omega
  unfold feed
  split
  · rfl
  · simp [show c.val ≠ 37 by omega, PState.opcode, hop]
  · simp only [hd, hl, Bool.false_eq_true, ↓reduceIte]
    split
    all_goals first
      | rfl
      | (split
         · rfl
         · rw [ite_eq_right (by omega), ite_eq_right (by omega)])

end Chaitin
