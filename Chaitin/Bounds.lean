import Mathlib.Algebra.BigOperators.Fin
import Chaitin.Omega
import Chaitin.Decide

/-!
# Certified bounds on Ω

`explore C pot r p` walks the binary tree of words extending `p` down to `r` more bits, asking
the classifier `C` about each node, and returns `(h, q)`: the halting mass it found and a bound
on the rest, where `pot` bounds `tail` at the prefixes it leaves open (`explore_sound`). It
re-parses every prefix, so it is only the specification: the computation that runs is
`exploreS` (in `Chaitin.Decide`), which carries the parser state down the tree. `exploreS_eq`
proves the two equal. `omega_bounds_plain` certifies `Ω`'s bounds with `pot = 1`, that is
`tail p ≤ 2^{-|p|}`; `omega_bounds` (in `Chaitin.Tail`) uses the potential bound.

A `Classifier` is a verdict function bundled with a proof that every verdict is correct.
`Classifier.cycle fuel` handles parser failure, runs to halt/error, and exact-cycle detection;
`Classifier.base fuel` (in `Chaitin.Deciders`) adds unreachable `%` and counters.
Programs it can't settle are patched with `Classifier.override`, which takes a hand-written
proof for one word, in the style of the per-machine certificates in the BB(5) proof.
-/

open scoped ENNReal

namespace Chaitin

/-! ## The parser

`parse` fails on a prefix only if it fails on every extension (`parse_append`), and its early
rejection of partial characters changes nothing (`decode_eq_decodeLazy`). -/

theorem parse_append (p u : Word) :
    parse (p ++ u) = (parse p).bind fun s => u.foldlM BState.feedBit s := by
  simp [parse, List.foldlM_append]

theorem parse_eq_none_append {p : Word} (h : parse p = none) (u : Word) :
    parse (p ++ u) = none := by
  simp [parse_append, h]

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
    ∀ (w : Word) t, w.foldlM BState.feedBitLazy s = some t → t.Doomed := by
  intro w
  induction w generalizing s with
  | nil => intro t ht; simp at ht; exact ht ▸ h
  | cons b w ih =>
    intro t ht
    simp only [List.foldlM_cons] at ht
    cases h1 : s.feedBitLazy b with
    | none => simp [h1] at ht
    | some s1 =>
      rw [h1] at ht
      exact ih (h.feedBitLazy b s1 h1) t ht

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

/-! ## Classifiers -/

/-- No word extending `p` (including `p`) halts. -/
def Dead (p : Word) : Prop := ∀ u, ¬ Halts (p ++ u)

/-- What a verdict claims about `p`. -/
def Verdict.Holds (p : Word) : Verdict → Prop
  | .halts => Halts p
  | .dead => Dead p
  | .split => ¬ Halts p
  | .unknown => True

/-- A verdict function with a proof that every verdict is correct. `f rev s` is the verdict on
the word `p = rev.reverse`, given its parser state `s = parse p`; the explorer keeps both as it
goes, so `f` never re-parses. -/
structure Classifier where
  f : List Bool → BState → Verdict
  sound : ∀ p s, parse p = some s → (f p.reverse s).Holds p

/-- The verdict on a word, parsing it first. A word that doesn't parse is `dead`. -/
def Classifier.verdict (C : Classifier) (p : Word) : Verdict :=
  match parse p with
  | none => .dead
  | some s => C.f p.reverse s

/-- A classifier from a word-level verdict function. It ignores the parser state, so it is
as slow as re-parsing; prefer state-level classifiers for exploring. -/
def Classifier.ofWord (f : Word → Verdict) (h : ∀ p, (f p).Holds p) : Classifier where
  f rev _ := f rev.reverse
  sound p _ _ := by simpa using h p

def overrideF (f : List Bool → BState → Verdict) (rev : List Bool) (v : Verdict)
    (q : List Bool) (s : BState) : Verdict :=
  if q = rev then v else f q s

def Classifier.override (C : Classifier) (p : Word) (v : Verdict) (h : v.Holds p) : Classifier where
  f := overrideF C.f p.reverse v
  sound q s hs := by
    unfold overrideF
    by_cases hq : q = p
    · subst hq; simpa using h
    · have : q.reverse ≠ p.reverse := fun h => hq (List.reverse_injective h)
      simpa [this] using C.sound q s hs

/-! ## Facts about `run` -/

theorem run_add (P : Program) (n m : Nat) (c : Config) :
    run P (n + m) c = match run P n c with
      | .next c' => run P m c'
      | r => r := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.add_right_comm]
    simp only [run]
    cases step P c with
    | next c' => exact ih c'
    | _ => rfl

theorem run_stopped {P : Program} {c : Config} {n m : Nat} {r : Result}
    (hr : ∀ c', r ≠ .next c') (h : run P n c = r) (hnm : n ≤ m) : run P m c = r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [run_add, h]
  cases r <;> simp_all

/-- Two stopped results of the same run agree. -/
theorem run_stop_unique {P : Program} {c : Config} {n m : Nat} {r s : Result}
    (hr : ∀ c', r ≠ .next c') (hs : ∀ c', s ≠ .next c')
    (h1 : run P n c = r) (h2 : run P m c = s) : r = s := by
  rcases Nat.le_total n m with h | h
  · rw [← h2, run_stopped hr h1 h]
  · rw [← h1, run_stopped hs h2 h]

theorem never_halts_of_stop {P : Program} {c : Config} {n : Nat} {r : Result}
    (hr : ∀ c', r ≠ .next c') (hrh : r ≠ .halt) (h : run P n c = r) : ∀ m, run P m c ≠ .halt :=
  fun m hm => hrh (run_stop_unique hr (by simp) h hm)

/-- The run never stops. -/
def Diverges (P : Program) (c : Config) : Prop := ∀ m, ∃ c', run P m c = .next c'

theorem Diverges.not_halt {P : Program} {c : Config} (h : Diverges P c) (m : Nat) :
    run P m c ≠ .halt := by
  obtain ⟨c', hc'⟩ := h m; simp [hc']

theorem diverges_of_period {P : Program} {c : Config} {k : Nat} (hk : 0 < k)
    (h : run P k c = .next c) : Diverges P c := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hmk : m < k
    · cases hm : run P m c with
      | next c' => exact ⟨c', rfl⟩
      | _ => have := run_stopped (by simp) hm hmk.le; simp_all
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hmk)
      rw [run_add, h]
      exact ih j (by omega)

/-- If some input `c` reaches a configuration that diverges, `c` diverges. -/
theorem diverges_of_reach {P : Program} {c d : Config} {j : Nat} (hj : run P j c = .next d)
    (hd : Diverges P d) : Diverges P c := by
  intro m
  by_cases hmj : m ≤ j
  · cases hm : run P m c with
    | next c' => exact ⟨c', rfl⟩
    | _ => have := run_stopped (by simp) hm hmj; simp_all
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hmj)
    rw [run_add, hj]
    exact hd i

theorem run_app_next {P : Program} (v : List Bool) :
    ∀ n c c', run P n c = .next c' → run P n (c.app v) = .next (c'.app v) := by
  intro n
  induction n with
  | zero => intro c c' h; simp [run] at h ⊢; exact congrArg (·.app v) h
  | succ n ih =>
    intro c c' h
    simp only [run] at h ⊢
    cases hs : step P c with
    | next c1 => rw [hs] at h; rw [step_app_next v hs]; exact ih c1 c' h
    | _ => rw [hs] at h; simp at h

theorem run_app_fatal {P : Program} (v : List Bool) :
    ∀ n c, run P n c = .fatal → run P n (c.app v) = .fatal := by
  intro n
  induction n with
  | zero => intro c h; simp [run] at h
  | succ n ih =>
    intro c h
    simp only [run] at h ⊢
    cases hs : step P c with
    | next c1 => rw [hs] at h; rw [step_app_next v hs]; exact ih c1 h
    | fatal => rw [step_app_fatal v hs]
    | _ => rw [hs] at h; simp at h

theorem Diverges.app {P : Program} {c : Config} (h : Diverges P c) (v : List Bool) :
    Diverges P (c.app v) := by
  intro m
  obtain ⟨c', hc'⟩ := h m
  exact ⟨c'.app v, run_app_next v m c c' hc'⟩

/-! ## Soundness of `runCycle` -/

theorem runCycle_stop (P : Program) :
    ∀ n seen c,
      (runCycle P n seen c = .halt → ∃ m, run P m c = .halt) ∧
      (runCycle P n seen c = .fatal → ∃ m, run P m c = .fatal) ∧
      (runCycle P n seen c = .eof → ∃ m, run P m c = .eof) := by
  intro n
  induction n with
  | zero => intro seen c; simp [runCycle]
  | succ n ih =>
    intro seen c
    simp only [runCycle]
    split
    · simp
    · cases hs : step P c with
      | next c' =>
        obtain ⟨h1, h2, h3⟩ := ih (c :: seen) c'
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · obtain ⟨m, hm⟩ := h1 h; exact ⟨m + 1, by simp [run, hs, hm]⟩
        · obtain ⟨m, hm⟩ := h2 h; exact ⟨m + 1, by simp [run, hs, hm]⟩
        · obtain ⟨m, hm⟩ := h3 h; exact ⟨m + 1, by simp [run, hs, hm]⟩
      | halt => exact ⟨fun _ => ⟨1, by simp [run, hs]⟩, by simp, by simp⟩
      | fatal => exact ⟨by simp, fun _ => ⟨1, by simp [run, hs]⟩, by simp⟩
      | eof => exact ⟨by simp, by simp, fun _ => ⟨1, by simp [run, hs]⟩⟩

theorem runCycle_loops (P : Program) :
    ∀ n seen c, runCycle P n seen c = .loops →
      (∀ x ∈ seen, ∃ k, 0 < k ∧ run P k x = .next c) → Diverges P c := by
  intro n
  induction n with
  | zero => intro seen c h; simp [runCycle] at h
  | succ n ih =>
    intro seen c h hinv
    simp only [runCycle] at h
    split at h
    · next hc =>
      obtain ⟨k, hk, hrun⟩ := hinv c hc
      exact diverges_of_period hk hrun
    · cases hs : step P c with
      | next c' =>
        rw [hs] at h
        have hd : Diverges P c' := by
          refine ih (c :: seen) c' h fun x hx => ?_
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨1, by omega, by simp [run, hs]⟩
          · obtain ⟨k, hk, hrun⟩ := hinv x hx
            refine ⟨k + 1, by omega, ?_⟩
            rw [run_add, hrun]
            simp [run, hs]
        exact diverges_of_reach (j := 1) (by simp [run, hs]) hd
      | _ => rw [hs] at h; simp at h

/-! ## Soundness of the base classifier -/

theorem start_app (P : Program) (d e : List Bool) : P.start (d ++ e) = (P.start d).app e := rfl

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

theorem classify_sound (fuel : Nat) (p : Word) : (classify fuel p).Holds p := by
  unfold classify
  cases hp : parse p with
  | none =>
    intro u ⟨P, d, hd, _⟩
    simp [decode, parse_append, hp] at hd
  | some s =>
    simp only
    unfold classifyState
    split
    · next bits hb =>
      cases hP : buildProgram s.ps.done s.ps.nregs with
      | none =>
        intro u ⟨P, d, hd, _⟩
        have := (decode_extend hp hb hd).1
        simp [hP] at this
      | some P =>
        simp only
        have hdec : decode p = some (P, bits) := by
          simp [decode, hp, BState.finish, PState.finish, hb, hP]
        have hstop := runCycle_stop P fuel [] (P.start bits)
        have hdead : (∀ m, ∀ e, run P m ((P.start bits).app e) ≠ .halt) → Dead p := by
          intro hne u ⟨P', d, hd, m, hm⟩
          obtain ⟨hP', rfl⟩ := decode_extend hp hb hd
          rw [hP] at hP'; cases hP'
          exact hne m u (by rw [← start_app]; exact hm)
        split
        · next h => exact ⟨P, bits, hdec, hstop.1 h⟩
        · next h =>
          obtain ⟨n, hn⟩ := hstop.2.1 h
          exact hdead fun m e => never_halts_of_stop (by simp) (by simp)
            (run_app_fatal e n _ hn) m
        · next h =>
          have hdiv := runCycle_loops P fuel [] _ h (by simp)
          exact hdead fun m e => (hdiv.app e).not_halt m
        · next h =>
          obtain ⟨n, hn⟩ := hstop.2.2 h
          rintro ⟨P', d, hd, m, hm⟩
          rw [hdec] at hd; cases hd
          exact never_halts_of_stop (by simp) (by simp) hn m hm
        · trivial
    · next hm =>
      rintro ⟨P, d, hd, _⟩
      simp only [decode, hp, Option.bind_some, BState.finish, PState.finish] at hd
      simp at hd

theorem classifyState_sound (fuel : Nat) {p : Word} {s : BState} (hs : parse p = some s) :
    (classifyState fuel s).Holds p := by
  have := classify_sound fuel p
  rwa [classify, hs] at this

/-- Parser failures, completed runs, and exact repeats, each run for at most `fuel` steps.
`Classifier.base` (in `Chaitin.Deciders`) adds the unreachable-`%` and counter deciders. -/
def Classifier.cycle (fuel : Nat) : Classifier where
  f _ s := classifyState fuel s
  sound _ _ hs := classifyState_sound fuel hs

theorem Classifier.verdict_cycle (fuel : Nat) (p : Word) :
    (Classifier.cycle fuel).verdict p = classify fuel p := by
  unfold Classifier.verdict classify
  cases parse p <;> rfl

/-- Re-run one word with more fuel. -/
def Classifier.withFuel (C : Classifier) (p : Word) (fuel : Nat) : Classifier :=
  C.override p (classify fuel p) (classify_sound fuel p)

theorem Classifier.verdict_sound (C : Classifier) (p : Word) : (C.verdict p).Holds p := by
  unfold Classifier.verdict
  cases hs : parse p with
  | none =>
    intro u ⟨P, d, hd, _⟩
    simp [decode, parse_append, hs] at hd
  | some s => exact C.sound p s hs

/-! ## The explorer

`explore C pot r p` returns `(h, q)`: `h` is the mass of the halting words it finds, in units of
`2^{-(|p|+r)}`, and `q` bounds the rest, in units of `2^{-(|p|+r)} / E`, given that `pot` bounds
`tail` in units of `2^{-|p|} / E` (`explore_sound`). -/

def explore (C : Word → Verdict) (pot : Word → Nat) : Nat → Word → Nat × Nat
  | 0, p =>
    match C p with
    | .halts => (1, 0)
    | .dead => (0, 0)
    | _ => (0, pot p)
  | r + 1, p =>
    match C p with
    | .halts => (2 ^ (r + 1), 0)
    | .dead => (0, 0)
    | .unknown => (0, 2 ^ (r + 1) * pot p)
    | .split => addPair (explore C pot r (p ++ [false])) (explore C pot r (p ++ [true]))

theorem weight_snoc (p : Word) (a : Bool) : weight (p ++ [a]) = weight p * 2⁻¹ := by
  simp [weight, pow_succ]

theorem pow_mul_inv_pow (r : Nat) : (2 : ℝ≥0∞) ^ r * 2⁻¹ ^ r = 1 := by
  rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

/-- `pot` bounds `tail` in units of `2^{-|p|} / E`. -/
def PotBound (pot : Word → Nat) (E : Nat) : Prop := ∀ p, tail p * E ≤ weight p * pot p

theorem explore_sound (C : Classifier) {pot : Word → Nat} {E : Nat} (hpot : PotBound pot E) :
    ∀ r p, ((explore C.verdict pot r p).1 : ℝ≥0∞) * (weight p * 2⁻¹ ^ r) ≤ tail p ∧
      tail p * E ≤ (((explore C.verdict pot r p).1 * E + (explore C.verdict pot r p).2 : ℕ) :
        ℝ≥0∞) * (weight p * 2⁻¹ ^ r) := by
  intro r
  induction r with
  | zero =>
    intro p
    have hs := C.verdict_sound p
    simp only [explore, pow_zero, mul_one]
    split
    · next h => rw [h] at hs; simp [tail_of_halts hs, mul_comm]
    · next h => rw [h] at hs; simp [tail_of_dead hs]
    · simpa [mul_comm] using hpot p
  | succ r ih =>
    intro p
    have hs := C.verdict_sound p
    simp only [explore]
    split
    · next h =>
      rw [h] at hs
      rw [tail_of_halts hs]
      push_cast
      refine ⟨?_, ?_⟩
      · rw [mul_left_comm, pow_mul_inv_pow, mul_one]
      · rw [add_zero, mul_comm (_ ^ _ : ℝ≥0∞), mul_assoc, mul_left_comm (_ ^ _ : ℝ≥0∞),
          pow_mul_inv_pow, mul_one, mul_comm]
    · next h => rw [h] at hs; simp [tail_of_dead hs]
    · next h =>
      refine ⟨by simp, (hpot p).trans_eq ?_⟩
      push_cast
      rw [zero_mul, zero_add, mul_comm (_ ^ _ : ℝ≥0∞), mul_assoc, mul_left_comm (_ ^ _ : ℝ≥0∞),
        pow_mul_inv_pow, mul_one, mul_comm]
    · next h =>
      rw [h] at hs
      have hnh : ¬ Halts p := hs
      rw [tail_eq]
      simp only [hnh, ↓reduceIte, zero_add, addPair]
      have hw : ∀ a : Bool, weight p * 2⁻¹ ^ (r + 1) = weight (p ++ [a]) * 2⁻¹ ^ r := by
        intro a; rw [weight_snoc, pow_succ']; ring
      refine ⟨?_, ?_⟩
      · push_cast
        rw [add_mul]
        refine add_le_add ?_ ?_
        · rw [hw false]; exact (ih _).1
        · rw [hw true]; exact (ih _).1
      · have e : ∀ a b c d : Nat, (a + b) * E + (c + d) = (a * E + c) + (b * E + d) := by
          intro a b c d; ring
        rw [e, Nat.cast_add, add_mul, add_mul]
        refine add_le_add ?_ ?_
        · rw [hw false]; exact (ih _).2
        · rw [hw true]; exact (ih _).2

/-! ## The fast explorer equals `explore` -/

/-- `pot` on parser states, as a function of words. -/
def potW (pot : BState → Nat) (p : Word) : Nat :=
  match parse p with
  | none => 0
  | some s => pot s

theorem explore_dead (C : Word → Verdict) (pot : Word → Nat) (r : Nat) (p : Word)
    (h : C p = .dead) : explore C pot r p = (0, 0) := by
  cases r <;> simp [explore, h]

/-- The fast explorer computes the same bounds as `explore`. -/
theorem exploreS_eq (C : Classifier) (pot : BState → Nat) :
    ∀ r p s, parse p = some s → exploreS C.f pot r p.reverse s = explore C.verdict (potW pot) r p := by
  intro r
  induction r with
  | zero =>
    intro p s hs
    simp only [exploreS, explore, Classifier.verdict, potW, hs]
    cases C.f p.reverse s <;> rfl
  | succ r ih =>
    intro p s hs
    have key : ∀ b, ((s.feedBit b).map (exploreS C.f pot r (b :: p.reverse))).getD (0, 0) =
        explore C.verdict (potW pot) r (p ++ [b]) := by
      intro b
      have hpb : parse (p ++ [b]) = s.feedBit b := by simp [parse_append, hs]
      cases hf : s.feedBit b with
      | none =>
        rw [hf] at hpb
        rw [explore_dead _ _ _ _ (by simp [Classifier.verdict, hpb])]
        rfl
      | some s' =>
        rw [hf] at hpb
        simp only [Option.map_some, Option.getD_some]
        rw [← ih (p ++ [b]) s' hpb]
        simp
    simp only [exploreS, explore, Classifier.verdict, potW, hs]
    cases C.f p.reverse s with
    | split => simp only [key]
    | _ => rfl

/-- Bounds on Ω from exploring every word of at most `r` bits, for any `pot` that bounds `tail`
in units of `2^{-|p|} / E`. -/
theorem omega_bounds_of (C : Classifier) (pot : BState → Nat) (E : Nat)
    (hpot : ∀ p s, parse p = some s → tail p * E ≤ weight p * pot s) (r : Nat) :
    ((exploreS C.f pot r [] BState.init).1 : ℝ≥0∞) / 2 ^ r ≤ Ω ∧
      Ω * E ≤ (((exploreS C.f pot r [] BState.init).1 * E +
        (exploreS C.f pot r [] BState.init).2 : ℕ) : ℝ≥0∞) / 2 ^ r := by
  have hp : PotBound (potW pot) E := by
    intro p
    unfold potW
    cases hs : parse p with
    | none =>
      have : tail p = 0 := tail_of_dead fun u ⟨P, d, hd, _⟩ => by
        simp [decode, parse_append, hs] at hd
      simp [this]
    | some s => exact hpot p s hs
  have := explore_sound C hp r []
  rw [← exploreS_eq C pot r [] BState.init rfl, List.reverse_nil] at this
  simpa [weight, Ω, div_eq_mul_inv, ENNReal.inv_pow] using this

/-- Certified bounds on Ω from exploring every word of at most `r` bits, counting the full
weight `2^{-|p|}` of every prefix `p` left open. `omega_bounds` (in `Chaitin.Tail`) is tighter. -/
theorem omega_bounds_plain (C : Classifier) (r lo hi : Nat) (h : plainBounds C.f r = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ r ≤ Ω ∧ Ω ≤ (hi : ℝ≥0∞) / 2 ^ r := by
  have := omega_bounds_of C (fun _ => 1) 1 (fun p _ _ => by simpa using tail_le_weight p) r
  simp only [plainBounds, Prod.mk.injEq] at h
  rw [← h.1, ← h.2]
  simpa using this

/-! ## Lower bounds from explicit halting words -/

theorem weight_le_omega_of_finset (F : Finset Word) (hF : ∀ w ∈ F, Halts w) :
    ∑ w ∈ F, weight w ≤ Ω := by
  classical
  calc ∑ w ∈ F, weight w = ∑ w ∈ F, (if Halts w then weight w else 0) :=
        Finset.sum_congr rfl fun w hw => by simp [hF w hw]
    _ ≤ ∑' w, (if Halts w then weight w else 0) := sum_le_tsum _
    _ = Ω := by simp [Ω, tail]

/-! ## Hand proofs of non-halting -/

/-- A set of configurations, closed under `step` and avoiding stops, that contains the start. -/
theorem not_halts_of_closed {w : Word} {P : Program} {d : List Bool}
    (hd : decode w = some (P, d)) (I : Config → Prop) (h0 : I (P.start d))
    (hI : ∀ c, I c → ∃ c', step P c = .next c' ∧ I c') : ¬ Halts w := by
  rintro ⟨P', d', hd', m, hm⟩
  rw [hd] at hd'; cases hd'
  have : ∀ m c, I c → ∃ c', run P m c = .next c' ∧ I c' := by
    intro m
    induction m with
    | zero => intro c hc; exact ⟨c, rfl, hc⟩
    | succ m ih =>
      intro c hc
      obtain ⟨c1, h1, hc1⟩ := hI c hc
      simp only [run, h1]
      exact ih c1 hc1
  obtain ⟨c', hc', -⟩ := this m _ h0
  simp [hc'] at hm

end Chaitin
