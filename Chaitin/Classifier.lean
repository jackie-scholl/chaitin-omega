import Chaitin.Run
import Chaitin.ParseFacts

/-!
# Classifiers

Verdicts (`Verdict.Holds`), the soundness of `runCycle` and of `classify`, on which the certified
bounds on Ω (`Chaitin.CharStep`) rest, and hand proofs of non-halting (`not_halts_of_closed`).

A `Classifier` is a verdict function bundled with a proof that every verdict is correct.
`Classifier.cycle fuel` handles parser failure, runs to halt/error, and exact-cycle detection;
`Classifier.base fuel` (in `Chaitin.Deciders`) adds unreachable `%` and counters.
Programs it can't settle are patched with `Classifier.override`, which takes a hand-written
proof for one word, in the style of the per-machine certificates in the BB(5) proof.
-/

namespace Chaitin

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
        obtain ⟨h1, h2, h3⟩ := ih (if P.readsAt c then [] else c :: seen) c'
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
          refine ih _ c' h fun x hx => ?_
          split at hx
          · simp at hx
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

/-- A complete program none of whose data extensions halts: no extension of the word halts. -/
theorem dead_of_data_extension {p : Word} {s : BState} {bits : List Bool}
    (hp : parse p = some s) (hb : s.ps.mode = .data bits) {P : Program}
    (hP : buildProgram s.ps.done s.ps.nregs = some P)
    (h : ∀ u m, run P m ((P.start bits).app u) ≠ .halt) : Dead p := by
  intro u ⟨P', d, hd, m, hm⟩
  obtain ⟨hP', rfl⟩ := decode_extend hp hb hd
  rw [hP] at hP'; cases hP'
  exact h u m (by rw [← start_app]; exact hm)

theorem classify_sound (fuel : Nat) (p : Word) : (classify fuel p).Holds p := by
  unfold classify
  cases hp : parse p with
  | none => exact not_halts_of_parse_none hp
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
        have hdead := dead_of_data_extension hp hb hP
        split
        · next h => exact ⟨P, bits, hdec, hstop.1 h⟩
        · next h =>
          obtain ⟨n, hn⟩ := hstop.2.1 h
          exact hdead fun e m => never_halts_of_stop (r := .fatal) (by simp) (by simp)
            (by rw [run_app e n _ (by simp [hn]), hn]; rfl) m
        · next h =>
          have hdiv := runCycle_loops P fuel [] _ h (by simp)
          exact hdead fun e m => (hdiv.app e).not_halt m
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

/-- Re-run one word with more fuel. -/
def Classifier.withFuel (C : Classifier) (p : Word) (fuel : Nat) : Classifier :=
  C.override p (classify fuel p) (classify_sound fuel p)

theorem Classifier.verdict_sound (C : Classifier) (p : Word) : (C.verdict p).Holds p := by
  unfold Classifier.verdict
  cases hs : parse p with
  | none => exact not_halts_of_parse_none hs
  | some s => exact C.sound p s hs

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
