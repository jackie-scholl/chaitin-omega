import Mathlib.Algebra.BigOperators.Fin
import Chaitin.Omega
import Chaitin.Decide

/-!
# Certified bounds on Ω

`explore C r p` walks the tree of words extending `p` down to `r` more characters, asking the
classifier `C` about each node, and returns `(lo, hi)` with
`lo · 128^{-(|p|+r)} ≤ tail p ≤ hi · 128^{-(|p|+r)}` (`explore_sound`). It re-parses every
prefix and tries all 128 characters, so it is only the specification: the computation that
runs is `exploreS` (in `Chaitin.Decide`), which carries the parser state down the tree and
tries only the 48 alphabet characters. `exploreS_eq` proves the two equal, and `omega_bounds`
certifies `Ω`'s bounds from `exploreS`.

A `Classifier` is a verdict function bundled with a proof that every verdict is correct. The
base one is `Classifier.base fuel` (parser failure, run to halt/error, exact-cycle detection).
Programs it can't settle are patched with `Classifier.override`, which takes a hand-written
proof for one word, in the style of the per-machine certificates in the BB(5) proof.
-/

open scoped ENNReal

namespace Chaitin

/-- No word extending `p` (including `p`) halts. -/
def Dead (p : Word) : Prop := ∀ u, ¬ Halts (p ++ u)

/-- What a verdict claims about `p`. -/
def Verdict.Holds (p : Word) : Verdict → Prop
  | .halts => Halts p
  | .dead => Dead p
  | .split => ¬ Halts p
  | .unknown => True

/-- A verdict function with a proof that every verdict is correct. `f rev s` is the verdict on
the word `p = rev.reverse`, given its parser state `s = parseState p`; the explorer keeps both
as it goes, so `f` never re-parses. -/
structure Classifier where
  f : List Code → PState → Verdict
  sound : ∀ p s, parseState p = some s → (f p.reverse s).Holds p

/-- The verdict on a word, parsing it first. A word that doesn't parse is `dead`. -/
def Classifier.verdict (C : Classifier) (p : Word) : Verdict :=
  match parseState p with
  | none => .dead
  | some s => C.f p.reverse s

/-- A classifier from a word-level verdict function. It ignores the parser state, so it is
as slow as re-parsing; prefer state-level classifiers for exploring. -/
def Classifier.ofWord (f : Word → Verdict) (h : ∀ p, (f p).Holds p) : Classifier where
  f rev _ := f rev.reverse
  sound p _ _ := by simpa using h p

def overrideF (f : List Code → PState → Verdict) (rev : List Code) (v : Verdict)
    (q : List Code) (s : PState) : Verdict :=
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

theorem parseState_append (p u : Word) :
    parseState (p ++ u) = (parseState p).bind fun s => u.foldlM feed s := by
  simp [parseState, List.foldlM_append]

theorem start_app (P : Program) (d e : List Bool) : P.start (d ++ e) = (P.start d).app e := rfl

/-- Words extending a word whose program part is complete share its program. -/
theorem decode_extend {p u : Word} {s : PState} {bits : List Bool} (hp : parseState p = some s)
    (hb : s.mode = .data bits) {P : Program} {d : List Bool}
    (h : decode (p ++ u) = some (P, d)) :
    buildProgram s.done s.nregs = some P ∧ ∃ e, d = bits ++ e := by
  unfold decode at h
  rw [parseState_append, hp] at h
  simp only [Option.bind_some] at h
  cases hu : u.foldlM feed s with
  | none => simp [hu] at h
  | some s' =>
    rw [hu] at h
    obtain ⟨e, -, rfl⟩ := foldlM_feed_data s bits hb u s' hu
    simp only [Option.bind_some, PState.finish, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨P', hP', rfl, rfl⟩ := h
    exact ⟨hP', e, rfl⟩

theorem classify_sound (fuel : Nat) (p : Word) : (classify fuel p).Holds p := by
  unfold classify
  cases hp : parseState p with
  | none =>
    intro u ⟨P, d, hd, _⟩
    simp [decode, parseState_append, hp] at hd
  | some s =>
    simp only
    unfold classifyState
    split
    · next bits hb =>
      cases hP : buildProgram s.done s.nregs with
      | none =>
        intro u ⟨P, d, hd, _⟩
        have := (decode_extend hp hb hd).1
        simp [hP] at this
      | some P =>
        simp only
        have hdec : decode p = some (P, bits) := by
          simp [decode, hp, PState.finish, hb, hP]
        have hstop := runCycle_stop P fuel [] (P.start bits)
        have hdead : (∀ m, ∀ e, run P m ((P.start bits).app e) ≠ .halt) → Dead p := by
          intro hne u ⟨P', d, hd, m, hm⟩
          obtain ⟨hP', e, rfl⟩ := decode_extend hp hb hd
          rw [hP] at hP'; cases hP'
          exact hne m e (by rw [← start_app]; exact hm)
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
      simp only [decode, hp, Option.bind_some, PState.finish] at hd
      simp at hd

theorem classifyState_sound (fuel : Nat) {p : Word} {s : PState} (hs : parseState p = some s) :
    (classifyState fuel s).Holds p := by
  have := classify_sound fuel p
  rwa [classify, hs] at this

/-- Parser failures, completed runs, and exact repeats, each run for at most `fuel` steps. -/
def Classifier.base (fuel : Nat) : Classifier where
  f := baseVerdict fuel
  sound _ _ hs := classifyState_sound fuel hs

theorem Classifier.verdict_base (fuel : Nat) (p : Word) :
    (Classifier.base fuel).verdict p = classify fuel p := by
  unfold Classifier.verdict classify
  cases parseState p <;> rfl

/-- Re-run one word with more fuel. -/
def Classifier.withFuel (C : Classifier) (p : Word) (fuel : Nat) : Classifier :=
  C.override p (classify fuel p) (classify_sound fuel p)

theorem Classifier.verdict_sound (C : Classifier) (p : Word) : (C.verdict p).Holds p := by
  unfold Classifier.verdict
  cases hs : parseState p with
  | none =>
    intro u ⟨P, d, hd, _⟩
    simp [decode, parseState_append, hs] at hd
  | some s => exact C.sound p s hs

/-! ## The explorer -/

def explore (C : Word → Verdict) : Nat → Word → Nat × Nat
  | 0, p =>
    match C p with
    | .halts => (1, 1)
    | .dead => (0, 0)
    | _ => (0, 1)
  | r + 1, p =>
    match C p with
    | .halts => (128 ^ (r + 1), 128 ^ (r + 1))
    | .dead => (0, 0)
    | .unknown => (0, 128 ^ (r + 1))
    | .split => ∑ a : Code, explore C r (p ++ [a])

theorem weight_snoc (p : Word) (a : Code) : weight (p ++ [a]) = weight p * 128⁻¹ := by
  simp [weight, pow_succ]

theorem pow_mul_inv_pow (r : Nat) : (128 : ℝ≥0∞) ^ r * 128⁻¹ ^ r = 1 := by
  rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

open Classical in
theorem explore_sound (C : Classifier) :
    ∀ r p, ((explore C.verdict r p).1 : ℝ≥0∞) * (weight p * 128⁻¹ ^ r) ≤ tail p ∧
      tail p ≤ ((explore C.verdict r p).2 : ℝ≥0∞) * (weight p * 128⁻¹ ^ r) := by
  intro r
  induction r with
  | zero =>
    intro p
    have hs := C.verdict_sound p
    simp only [explore, pow_zero, mul_one]
    split
    · next h => rw [h] at hs; simp [tail_of_halts hs]
    · next h => rw [h] at hs; simp [tail_of_dead hs]
    · simp [tail_le_weight]
  | succ r ih =>
    intro p
    have hs := C.verdict_sound p
    simp only [explore]
    split
    · next h =>
      rw [h] at hs
      rw [tail_of_halts hs]
      push_cast
      rw [mul_left_comm, pow_mul_inv_pow, mul_one]
      exact ⟨le_rfl, le_rfl⟩
    · next h => rw [h] at hs; simp [tail_of_dead hs]
    · next h =>
      refine ⟨by simp, (tail_le_weight p).trans_eq ?_⟩
      push_cast
      rw [mul_left_comm, pow_mul_inv_pow, mul_one]
    · next h =>
      rw [h] at hs
      have hnh : ¬ Halts p := hs
      rw [tail_eq]
      simp only [hnh, ↓reduceIte, zero_add, Prod.fst_sum, Prod.snd_sum]
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
      have hw : ∀ a : Code, weight p * 128⁻¹ ^ (r + 1) = weight (p ++ [a]) * 128⁻¹ ^ r := by
        intro a; rw [weight_snoc, pow_succ']; ring
      constructor
      · refine Finset.sum_le_sum fun a _ => ?_
        rw [hw a]; exact (ih (p ++ [a])).1
      · refine Finset.sum_le_sum fun a _ => ?_
        rw [hw a]; exact (ih (p ++ [a])).2

/-! ## The fast explorer equals `explore` -/

theorem Code.isAlpha_of_not (c : Code) (h : c.isAlpha = false) :
    opOf c = none ∧ c.isDigit = false ∧ c.isLetter = false ∧ c.val ≠ 44 ∧ c.val ≠ 37 := by
  simp only [Code.isAlpha, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, beq_eq_false_iff_ne,
    ne_eq, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem feed_eq_none_of_not_isAlpha (s : PState) (c : Code) (h : c.isAlpha = false) :
    feed s c = none := by
  obtain ⟨hop, hd, hl, h44, h37⟩ := c.isAlpha_of_not h
  have hbit : bitOf c = none := by
    unfold bitOf
    have : c.val ≠ 48 ∧ c.val ≠ 49 := by
      simp only [Code.isDigit, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hd; omega
    simp [this.1, this.2]
  have hopc : ∀ t : PState, t.opcode c = none := fun t => by simp [PState.opcode, hop]
  unfold feed
  split
  · simp [hbit]
  · simp [h37, hopc]
  · simp only [hd, hl, h44, Bool.false_eq_true, ↓reduceIte, h37, hopc]
    cases s.close <;> rfl

theorem foldl_addPair (f : Nat × Nat → Code → Nat × Nat) (g : Code → Nat × Nat)
    (hf : ∀ acc a, f acc a = addPair acc (g a)) :
    ∀ (l : List Code) (init : Nat × Nat), l.foldl f init = init + (l.map g).sum := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons a l ih =>
    intro init
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc, hf]
    rfl

theorem sum_alphabet (g : Code → Nat × Nat) (hg : ∀ a, a.isAlpha = false → g a = 0) :
    (alphabet.map g).sum = ∑ a : Code, g a := by
  rw [Fin.sum_univ_def, alphabet]
  induction (List.finRange 128) with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : Code.isAlpha a
    · simp [ha, ih]
    · simp [ha, ih, hg a (by simpa using ha)]

theorem explore_dead (C : Word → Verdict) (r : Nat) (p : Word) (h : C p = .dead) :
    explore C r p = (0, 0) := by
  cases r <;> simp [explore, h]

/-- The fast explorer computes the same bounds as `explore`. -/
theorem exploreS_eq (C : Classifier) :
    ∀ r p s, parseState p = some s → exploreS C.f r p.reverse s = explore C.verdict r p := by
  intro r
  induction r with
  | zero =>
    intro p s hs
    simp only [exploreS, explore, Classifier.verdict, hs]
    cases C.f p.reverse s <;> rfl
  | succ r ih =>
    intro p s hs
    simp only [exploreS, explore, Classifier.verdict, hs]
    cases hv : C.f p.reverse s with
    | split =>
      simp only
      rw [foldl_addPair _ (fun a => explore C.verdict r (p ++ [a])), sum_alphabet, Prod.mk_zero_zero, zero_add]
      · intro a ha
        have hpa : parseState (p ++ [a]) = none := by
          simp [parseState_append, hs, feed_eq_none_of_not_isAlpha s a ha]
        exact explore_dead _ _ _ (by simp [Classifier.verdict, hpa])
      intro acc a
      have hpa : parseState (p ++ [a]) = feed s a := by
        simp [parseState_append, hs]
      cases hf : feed s a with
      | none =>
        rw [hf] at hpa
        rw [explore_dead _ _ _ (by simp [Classifier.verdict, hpa])]
        simp [addPair]
      | some s' =>
        rw [hf] at hpa
        simp only [← ih (p ++ [a]) s' hpa, List.reverse_append, List.reverse_singleton,
          List.singleton_append]
    | _ => rfl

/-- Certified bounds on Ω from exploring every word of at most `r` characters. -/
theorem omega_bounds (C : Classifier) (r lo hi : Nat)
    (h : exploreS C.f r [] PState.init = (lo, hi)) :
    (lo : ℝ≥0∞) / 128 ^ r ≤ Ω ∧ Ω ≤ (hi : ℝ≥0∞) / 128 ^ r := by
  have := explore_sound C r []
  rw [← exploreS_eq C r [] PState.init rfl, List.reverse_nil, h] at this
  simpa [weight, Ω, div_eq_mul_inv, ENNReal.inv_pow] using this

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
