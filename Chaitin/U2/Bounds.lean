import Mathlib.Tactic.FinCases
import Chaitin.U2.Omega
import Chaitin.U2.Explore
import Chaitin.U2.DeadSound

/-!
# Soundness of the plain U2 explorer

`omega2_bounds_plain fuel r lo hi h` turns `u2BoundsPlain fuel r = (lo, hi)`
(`Chaitin.U2.Explore`) into `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r`, and `omega2_bounds_plain_dead_with`
does the same with `deadFrom`. The steps:
* `brent_holds`: each outcome of `brent` is what the run does (`Outcome.Holds`);
* `tailOf_eq_codes`: at a symbol boundary in program text, the mass below a prefix is the sum
  over the 16 symbols, since no word ends inside a symbol (`not_halts_partial`), and
  `parse_toBits`: the 4 bits of a symbol parse as `feed` does;
* `exploreD_sound` and `exploreT_sound`, by induction on the bits left; an open prefix counts
  its full weight (`tailOf_le_weight`).
-/

open scoped ENNReal

namespace Chaitin.U2

/-! ## `brent` -/

/-- What an outcome of `brent` says about the run from `c0`. -/
def Outcome.Holds (P : Program) (c0 : Config) : Outcome → Prop
  | .halt => ∃ j, run P j c0 = .halt
  | .fatal => ∃ j, run P j c0 = .fatal
  | .eof c => ∃ j, run P j c0 = .next c ∧ step P c = .eof
  | .loops => ∃ j c k, run P j c0 = .next c ∧ 0 < k ∧ run P k c = .next c
  | .undecided c => ∃ j, run P j c0 = .next c

theorem brent_holds (P : Program) (c0 : Config) : ∀ n sp c pow lam j i,
    run P j c0 = .next sp → run P i sp = .next c → (brent P n sp c pow lam).Holds P c0
  | 0, _, _, _, _, j, i, hj, hi => ⟨j + i, by rw [run_add, hj]; exact hi⟩
  | n + 1, sp, c, pow, lam, j, i, hj, hi => by
    have h2 : run P (i + 1) sp = run P 1 c := by rw [run_add, hi]
    have h1 : run P (j + (i + 1)) c0 = run P 1 c := by rw [run_add, hj]; exact h2
    have h0 : run P (j + i) c0 = .next c := by rw [run_add, hj]; exact hi
    simp only [brent]
    cases hs : step P c with
    | next c' =>
      have h1' : run P 1 c = .next c' := by simp [run, hs]
      simp only
      split_ifs with he hp
      · subst he
        exact ⟨j, c', i + 1, hj, by omega, by rw [h2, h1']⟩
      · exact brent_holds P c0 n c' c' _ _ (j + (i + 1)) 0 (by rw [h1, h1']) rfl
      · exact brent_holds P c0 n sp c' _ _ j (i + 1) hj (by rw [h2, h1'])
    | halt => exact ⟨j + (i + 1), by rw [h1]; simp [run, hs]⟩
    | fatal => exact ⟨j + (i + 1), by rw [h1]; simp [run, hs]⟩
    | eof => exact ⟨j + i, h0, hs⟩

theorem outcome_holds (P : Program) (fuel : Nat) (d : List Bool) :
    (outcome P fuel d).Holds P (P.start d) :=
  brent_holds P _ fuel _ _ 1 0 0 0 rfl rfl

/-! ## Resuming at a read past the data -/

def Stop.toOutcome : Stop → Outcome
  | .halt => .halt
  | .fatal => .fatal
  | .eof _ _ c _ _ => .eof c
  | .loops => .loops
  | .undecided c => .undecided c

theorem brent_eq_toOutcome (P : Program) : ∀ n sp c pow lam,
    brent P n sp c pow lam = (brentS P n sp c pow lam).toOutcome
  | 0, _, _, _, _ => rfl
  | n + 1, sp, c, pow, lam => by
    simp only [brent, brentS]
    cases step P c with
    | next c' =>
      simp only
      split_ifs
      · rfl
      · exact brent_eq_toOutcome P n _ _ _ _
      · exact brent_eq_toOutcome P n _ _ _ _
    | halt => rfl
    | fatal => rfl
    | eof => rfl

theorem Config.app_inj {c c' : Config} {u : List Bool} : c.app u = c'.app u ↔ c = c' := by
  constructor
  · intro h
    cases c
    cases c'
    simp only [Config.app, Config.mk.injEq, List.append_cancel_right_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  · rintro rfl
    rfl

/-- Where `brentS` stops at a read past the data, `brent` on longer data goes on from the same
state. -/
theorem brent_app_of_eof (P : Program) : ∀ {n sp c pow lam m sp' c' pow' lam'},
    brentS P n sp c pow lam = .eof m sp' c' pow' lam' → ∀ u,
      brent P n (sp.app u) (c.app u) pow lam = brent P m (sp'.app u) (c'.app u) pow' lam'
  | 0, _, _, _, _, _, _, _, _, _, h, _ => by cases h
  | n + 1, sp, c, pow, lam, m, sp', c', pow', lam', h, u => by
    simp only [brentS] at h
    cases hs : step P c with
    | next c'' =>
      rw [hs] at h
      have hs' : step P (c.app u) = .next (c''.app u) := by
        rw [step_app P c u (by simp [hs]), hs]; rfl
      simp only [brent, hs', Config.app_inj]
      simp only at h
      split_ifs at h ⊢ <;> first | cases h | exact brent_app_of_eof P h u
    | halt => rw [hs] at h; cases h
    | fatal => rw [hs] at h; cases h
    | eof => rw [hs] at h; cases h; rfl

theorem Config.push_app (c : Config) (x : Bool) (u : List Bool) :
    (c.push x).app u = c.app (x :: u) := by
  simp [Config.push, Config.app]

/-- The state `(n, sp, c, pow, lam)` of `brent` is the run of `P` on the data `d`, for every
extension of `d`. -/
def RunAt (P : Program) (fuel : Nat) (d : List Bool) (n : Nat) (sp c : Config) (pow lam : Nat) :
    Prop :=
  ∀ u, brent P fuel (P.start (d ++ u)) (P.start (d ++ u)) 1 0 =
    brent P n (sp.app u) (c.app u) pow lam

theorem RunAt.start (P : Program) (fuel : Nat) (d : List Bool) :
    RunAt P fuel d fuel (P.start d) (P.start d) 1 0 :=
  fun _ => by rw [Program.start_append]

theorem RunAt.outcome {P : Program} {fuel : Nat} {d : List Bool} {n : Nat} {sp c : Config}
    {pow lam : Nat} (h : RunAt P fuel d n sp c pow lam) :
    U2.outcome P fuel d = (brentS P n sp c pow lam).toOutcome := by
  have := h []
  simp only [List.append_nil] at this
  rw [U2.outcome, this, brent_eq_toOutcome]
  cases sp; cases c; simp [Config.app]

/-- At a read past the data, the run on each longer data resumes from the state of `brentS`. -/
theorem RunAt.push {P : Program} {fuel : Nat} {d : List Bool} {n : Nat} {sp c : Config}
    {pow lam : Nat} (h : RunAt P fuel d n sp c pow lam) {m : Nat} {sp' c' : Config}
    {pow' lam' : Nat} (hb : brentS P n sp c pow lam = .eof m sp' c' pow' lam') (x : Bool) :
    RunAt P fuel (d ++ [x]) m (sp'.push x) (c'.push x) pow' lam' := fun u => by
  rw [List.append_assoc, List.singleton_append, h, Config.push_app, Config.push_app]
  exact brent_app_of_eof P hb (x :: u)

theorem exploreDR_eq {dead : DeadCheck} {P : Program} {fuel : Nat} : ∀ b d n sp c pow lam,
    RunAt P fuel d n sp c pow lam →
    exploreDR dead P b n sp c pow lam = exploreD dead P fuel b d := by
  intro b
  induction b with
  | zero =>
    intro d n sp c pow lam hI
    rw [exploreDR, exploreD, hI.outcome]
    cases brentS P n sp c pow lam <;> rfl
  | succ b ih =>
    intro d n sp c pow lam hI
    rw [exploreDR, exploreD, hI.outcome]
    cases hb : brentS P n sp c pow lam with
    | eof m sp' c' pow' lam' =>
      simp only [Stop.toOutcome]
      split
      · rfl
      · rw [ih _ _ _ _ _ _ (hI.push hb false), ih _ _ _ _ _ _ (hI.push hb true)]
    | _ => rfl

theorem exploreDS_eq (dead : DeadCheck) (P : Program) (fuel b : Nat) (d : List Bool) :
    exploreDS dead P fuel b d = exploreD dead P fuel b d :=
  exploreDR_eq b d fuel _ _ 1 0 (RunAt.start P fuel d)

/-! ## Data prefixes -/

section Data

variable {p : Word} {P : Program} {d : List Bool} (hd : decode p = some (P, d))
include hd

theorem halts_of_outcome_halt {fuel : Nat} (ho : outcome P fuel d = .halt) : Halts p := by
  have h := outcome_holds P fuel d
  rw [ho] at h
  obtain ⟨j, hj⟩ := h
  exact ⟨P, d, hd, j, hj⟩

theorem not_halts_of_outcome_eof {fuel : Nat} {c : Config} (ho : outcome P fuel d = .eof c) :
    ¬ Halts p := by
  have h := outcome_holds P fuel d
  rw [ho] at h
  obtain ⟨j, hj, hs⟩ := h
  have he : run P (j + 1) (P.start d) = .eof := by rw [run_add, hj]; simp [run, hs]
  exact not_halts_of_decode hd (run_ne_halt_of_final he (.inr rfl))

/-- A run that reaches `c`, from which no run halts on any input, halts on no extension. -/
theorem dead_of_reaches {j : Nat} {c : Config} (hj : run P j (P.start d) = .next c)
    (hc : ∀ input m, run P m ⟨c.pc, c.regs, input⟩ ≠ .halt) (u : Word) : ¬ Halts (p ++ u) := by
  rw [halts_append_iff hd]
  rintro ⟨m, hm⟩
  have hj' : run P j ((P.start d).app u) = .next (c.app u) := by
    rw [run_app P u j _ (by simp [hj]), hj]; rfl
  exact run_ne_halt_of_next hj' (hc (c.input ++ u)) m hm

theorem dead_of_outcome_eof {fuel : Nat} {c : Config} (ho : outcome P fuel d = .eof c)
    (hc : ∀ input m, run P m ⟨c.pc, c.regs, input⟩ ≠ .halt) (u : Word) : ¬ Halts (p ++ u) := by
  have h := outcome_holds P fuel d
  rw [ho] at h
  obtain ⟨j, hj, -⟩ := h
  exact dead_of_reaches hd hj hc u

theorem dead_of_outcome_undecided {fuel : Nat} {c : Config}
    (ho : outcome P fuel d = .undecided c)
    (hc : ∀ input m, run P m ⟨c.pc, c.regs, input⟩ ≠ .halt) (u : Word) : ¬ Halts (p ++ u) := by
  have h := outcome_holds P fuel d
  rw [ho] at h
  obtain ⟨j, hj⟩ := h
  exact dead_of_reaches hd hj hc u

theorem dead_of_outcome_fatal {fuel : Nat} (ho : outcome P fuel d = .fatal) (u : Word) :
    ¬ Halts (p ++ u) := by
  have h := outcome_holds P fuel d
  rw [ho] at h
  obtain ⟨j, hj⟩ := h
  rw [halts_append_iff hd]
  rintro ⟨m, hm⟩
  have hf : run P j ((P.start d).app u) = .fatal := by
    rw [run_app P u j _ (by simp [hj]), hj]; rfl
  exact run_ne_halt_of_final hf (.inl rfl) m hm

theorem dead_of_outcome_loops {fuel : Nat} (ho : outcome P fuel d = .loops) (u : Word) :
    ¬ Halts (p ++ u) := by
  have h := outcome_holds P fuel d
  rw [ho] at h
  obtain ⟨j, c, k, hj, hk, hc⟩ := h
  rw [halts_append_iff hd]
  rintro ⟨m, hm⟩
  have hj' : run P j ((P.start d).app u) = .next (c.app u) := by
    rw [run_app P u j _ (by simp [hj]), hj]; rfl
  have hc' : run P k (c.app u) = .next (c.app u) := by
    rw [run_app P u k _ (by simp [hc]), hc]; rfl
  exact run_ne_halt_of_next hj' (run_ne_halt_of_cycle hk hc') m hm

end Data

/-! ## Program text -/

theorem feedBit_text {s : PState} (hm : ∀ bits, s.mode ≠ .data bits) (n acc : Nat) (b : Bool) :
    BState.feedBit ⟨s, n, acc⟩ b =
      if n + 1 < 4 then
        (if viable s (n + 1) (2 * acc + b.toNat) then some ⟨s, n + 1, 2 * acc + b.toNat⟩
          else none)
      else if h : 2 * acc + b.toNat < 16 then (feed s ⟨_, h⟩).map (⟨·, 0, 0⟩) else none := by
  unfold BState.feedBit
  cases hmd : s.mode with
  | data bits => exact absurd hmd (hm bits)
  | _ => rfl

/-- Fewer than 4 bits after a symbol boundary leave the parser inside the symbol. -/
theorem foldlM_partial {s : PState} (hm : ∀ bits, s.mode ≠ .data bits) :
    ∀ (q : Word) (n acc : Nat), n + q.length < 4 → ∀ t,
      q.foldlM BState.feedBit ⟨s, n, acc⟩ = some t → t.ps = s := by
  intro q
  induction q with
  | nil => intro n acc _ t ht; simp at ht; rw [← ht]
  | cons b q ih =>
    intro n acc hl t ht
    simp only [List.length_cons] at hl
    rw [List.foldlM_cons, feedBit_text hm, ite_eq_left (by omega)] at ht
    split_ifs at ht
    · exact ih (n + 1) _ (by omega) t (by simpa using ht)
    · simp at ht

theorem not_halts_partial {p : Word} {s : PState} (hp : parse p = some ⟨s, 0, 0⟩)
    (hm : ∀ bits, s.mode ≠ .data bits) (q : Word) (hq : q.length < 4) : ¬ Halts (p ++ q) := by
  apply not_halts_of_decode_none
  unfold decode
  rw [parse_append, hp]
  simp only [Option.bind_some]
  cases ht : q.foldlM BState.feedBit ⟨s, 0, 0⟩ with
  | none => rfl
  | some t =>
    have := foldlM_partial hm q 0 0 (by omega) t ht
    simp only [Option.bind_some, PState.finish, this]

theorem viable_of_feed {s : PState} {c : Code} {x : PState} (h : feed s c = some x) (n : Nat) :
    viable s n (c.val >>> (4 - n)) = true := by
  unfold viable
  rw [List.any_eq_true]
  exact ⟨c, List.mem_finRange c, by simp [h]⟩

theorem toBits_eq (c : Code) : c.toBits =
    [decide (c.val / 8 % 2 = 1), decide (c.val / 4 % 2 = 1), decide (c.val / 2 % 2 = 1),
      decide (c.val % 2 = 1)] := by
  fin_cases c <;> decide

/-- After each bit of a symbol, the parser's accumulator holds the leading bits of its code. -/
theorem toBits_acc (c : Code) :
    (decide (c.val / 8 % 2 = 1)).toNat = c.val >>> 3 ∧
    2 * (c.val >>> 3) + (decide (c.val / 4 % 2 = 1)).toNat = c.val >>> 2 ∧
    2 * (c.val >>> 2) + (decide (c.val / 2 % 2 = 1)).toNat = c.val >>> 1 ∧
    2 * (c.val >>> 1) + (decide (c.val % 2 = 1)).toNat = c.val := by
  revert c
  decide

theorem parse_toBits {s : PState} (hm : ∀ bits, s.mode ≠ .data bits) (c : Code) :
    c.toBits.foldlM BState.feedBit ⟨s, 0, 0⟩ = (feed s c).map (⟨·, 0, 0⟩) := by
  obtain ⟨e1, e2, e3, e4⟩ := toBits_acc c
  rw [toBits_eq]
  cases hf : feed s c with
  | none => simp [feedBit_text hm, e1, e2, e3, e4, hf]
  | some x =>
    have h1 := viable_of_feed hf 1
    have h2 := viable_of_feed hf 2
    have h3 := viable_of_feed hf 3
    simp only [Nat.reduceSub] at h1 h2 h3
    simp [feedBit_text hm, e1, e2, e3, e4, h1, h2, h3, hf]

theorem parse_append_code {p : Word} {s : PState} (hp : parse p = some ⟨s, 0, 0⟩)
    (hm : ∀ bits, s.mode ≠ .data bits) (c : Code) :
    parse (p ++ c.toBits) = (feed s c).map (⟨·, 0, 0⟩) := by
  rw [parse_append, hp, Option.bind_some, parse_toBits hm]

theorem length_append_code (p : Word) (c : Code) (b : Nat) :
    p.length + (b + 4) = (p ++ c.toBits).length + b := by
  simp [Code.toBits_length]; omega

theorem PState.finish_eq_none_iff {s : PState} : s.finish = none ↔ ∀ bits, s.mode ≠ .data bits := by
  unfold PState.finish
  split <;> simp_all

/-! ## Splitting the mass over the next symbol -/

/-- Every bit string of length `k`, in lexicographic order. -/
def bitStrings : Nat → List Word
  | 0 => [[]]
  | k + 1 => (bitStrings k).map (false :: ·) ++ (bitStrings k).map (true :: ·)

theorem tailOf_eq_bitStrings (S : Word → Prop) : ∀ k p, (∀ v : Word, v.length < k → ¬ S (p ++ v)) →
    tailOf S p = ((bitStrings k).map fun v => tailOf S (p ++ v)).sum := by
  intro k
  induction k with
  | zero => intro p _; simp [bitStrings]
  | succ k ih =>
    intro p h
    rw [tailOf_eq, ite_eq_right (by simpa using h [] (by simp)), zero_add,
      ih (p ++ [false]) (fun v hv => by simpa using h (false :: v) (by simp; omega)),
      ih (p ++ [true]) (fun v hv => by simpa using h (true :: v) (by simp; omega))]
    simp only [bitStrings, List.map_append, List.map_map, List.sum_append, Function.comp_def,
      List.append_assoc, List.singleton_append]

theorem bitStrings_four : bitStrings 4 = (List.finRange 16).map Code.toBits := by decide

theorem tailOf_eq_codes {p : Word} {s : PState} (hp : parse p = some ⟨s, 0, 0⟩)
    (hm : ∀ bits, s.mode ≠ .data bits) :
    tailOf Halts p = ((List.finRange 16).map fun c => tailOf Halts (p ++ Code.toBits c)).sum := by
  rw [tailOf_eq_bitStrings Halts 4 p (not_halts_partial hp hm), bitStrings_four, List.map_map]
  rfl


/-! ## Data prefixes in the explorer -/

theorem weight_eq (p : Word) (b : Nat) : weight p = 2 ^ b * 2⁻¹ ^ (p.length + b) := by
  rw [weight, pow_add, mul_left_comm, pow_mul_inv_pow, mul_one]

/-- The bounds a tally gives on the mass below `p`, in units of `2^{-r}`. -/
def PlainTally.Bounds (t : PlainTally) (p : Word) (r : Nat) : Prop :=
  (t.halt : ℝ≥0∞) * 2⁻¹ ^ r ≤ tailOf Halts p ∧ tailOf Halts p ≤ (t.hi : ℝ≥0∞) * 2⁻¹ ^ r

theorem PlainTally.add_halt (a b : PlainTally) : (a + b).halt = a.halt + b.halt := rfl

theorem PlainTally.add_hi (a b : PlainTally) : (a + b).hi = a.hi + b.hi := by
  show a.halt + b.halt + (a.text + b.text) + (a.data + b.data) + (a.undec + b.undec) =
    a.halt + a.text + a.data + a.undec + (b.halt + b.text + b.data + b.undec)
  omega

theorem plainBounds_open (p : Word) (b : Nat) (t : PlainTally) (h0 : t.halt = 0) (hb : 2 ^ b ≤ t.hi) :
    t.Bounds p (p.length + b) := by
  refine ⟨by simp [h0], (tailOf_le_weight halts_prefixFree p).trans ?_⟩
  rw [weight_eq p b]
  gcongr
  exact_mod_cast hb

theorem plainBounds_dead {p : Word} (h : ∀ u, ¬ Halts (p ++ u)) (r : Nat) : (0 : PlainTally).Bounds p r := by
  rw [PlainTally.Bounds, tailOf_of_dead h]
  exact ⟨by simp [show (0 : PlainTally).halt = 0 from rfl], by simp⟩

/-- `dead` accepts only configurations from which no run halts, on any input. -/
def DeadCheck.Sound (dead : DeadCheck) : Prop :=
  ∀ P pc regs, dead P pc regs = true → ∀ input m, run P m ⟨pc, regs, input⟩ ≠ .halt

theorem DeadCheck.sound_false : DeadCheck.Sound fun _ _ _ => false := by
  intro _ _ _ h
  cases h

theorem exploreD_sound {dead : DeadCheck} (hdead : dead.Sound) (P : Program) (fuel : Nat) :
    ∀ (b : Nat) (d : List Bool) (p : Word),
    decode p = some (P, d) → (exploreD dead P fuel b d).Bounds p (p.length + b)
  | b, d, p, hd => by
    unfold exploreD
    cases ho : outcome P fuel d with
    | halt =>
      simp only
      rw [PlainTally.Bounds, tailOf_of_mem halts_prefixFree (halts_of_outcome_halt hd ho),
        weight_eq p b]
      simp [PlainTally.hi]
    | fatal => exact plainBounds_dead (dead_of_outcome_fatal hd ho) _
    | loops => exact plainBounds_dead (dead_of_outcome_loops hd ho) _
    | undecided c =>
      simp only
      split
      · next hc => exact plainBounds_dead (dead_of_outcome_undecided hd ho (hdead _ _ _ hc)) _
      · exact plainBounds_open p b _ rfl (by simp [PlainTally.hi])
    | eof c =>
      simp only
      split
      · next hc => exact plainBounds_dead (dead_of_outcome_eof hd ho (hdead _ _ _ hc)) _
      match b with
      | 0 => exact plainBounds_open p 0 _ rfl (by simp [PlainTally.hi])
      | b + 1 =>
        have h0 := exploreD_sound hdead P fuel b (d ++ [false]) (p ++ [false]) (decode_append hd _)
        have h1 := exploreD_sound hdead P fuel b (d ++ [true]) (p ++ [true]) (decode_append hd _)
        simp only [List.length_append, List.length_singleton,
          show p.length + 1 + b = p.length + (b + 1) by omega] at h0 h1
        rw [PlainTally.Bounds, tailOf_eq, ite_eq_right (not_halts_of_outcome_eof hd ho), zero_add,
          PlainTally.add_halt, PlainTally.add_hi]
        push_cast
        rw [add_mul, add_mul]
        exact ⟨add_le_add h0.1 h1.1, add_le_add h0.2 h1.2⟩

/-! ## The text explorer -/

/-- An additive `g` turns a sum of the explorers into a sum in `ℝ≥0∞`. -/
theorem cast_foldr_add {α M : Type} [Add M] [Zero M] (g : M → Nat) (h0 : g 0 = 0)
    (hadd : ∀ a b, g (a + b) = g a + g b) (l : List α) (f : α → M) :
    ((g (l.foldr (init := 0) fun c acc => f c + acc) : Nat) : ℝ≥0∞) =
      (l.map fun c => (g (f c) : ℝ≥0∞)).sum := by
  induction l with
  | nil => simp [h0]
  | cons c l ih => simp [hadd, ih]

theorem cast_foldr {α : Type} (l : List α) (f : α → Nat) :
    (((l.foldr (init := 0) fun c acc => f c + acc) : Nat) : ℝ≥0∞) =
      (l.map fun c => (f c : ℝ≥0∞)).sum :=
  cast_foldr_add id rfl (fun _ _ => rfl) l f

/-- The plain explorer bounds the mass below every text prefix at a symbol boundary. -/
theorem exploreT_sound {dead : DeadCheck} (hdead : dead.Sound) (fuel : Nat) :
    ∀ (b : Nat) (s : PState) (p : Word),
    parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      (exploreT dead fuel b s).Bounds p (p.length + b)
  | b + 4, s, p, hp, hm => by
    rw [exploreT]
    have hc : ∀ c : Code, (match feed s c with
        | none => 0
        | some s' =>
          match s'.finish with
          | some (P, d) => exploreD dead P fuel b d
          | none => exploreT dead fuel b s' : PlainTally).Bounds (p ++ c.toBits)
            (p.length + (b + 4)) := by
      intro c
      have hpc := parse_append_code hp hm c
      have hl := length_append_code p c b
      cases hf : feed s c with
      | none =>
        rw [hf] at hpc
        exact plainBounds_dead (not_halts_of_parse_none hpc) _
      | some s' =>
        rw [hf] at hpc
        simp only
        cases hfin : s'.finish with
        | some x =>
          obtain ⟨P, d⟩ := x
          simp only
          rw [hl]
          exact exploreD_sound hdead P fuel b d _ (by simp [decode, hpc, hfin])
        | none =>
          simp only
          rw [hl]
          exact exploreT_sound hdead fuel b s' _ (by simpa using hpc)
            (PState.finish_eq_none_iff.mp hfin)
    rw [PlainTally.Bounds, tailOf_eq_codes hp hm, cast_foldr_add PlainTally.halt rfl PlainTally.add_halt,
      cast_foldr_add PlainTally.hi rfl PlainTally.add_hi]
    simp only [← List.sum_map_mul_right]
    exact ⟨List.sum_le_sum fun c _ => (hc c).1, List.sum_le_sum fun c _ => (hc c).2⟩
  | 0, s, p, _, _ | 1, s, p, _, _ | 2, s, p, _, _ | 3, s, p, _, _ => by
    simp only [exploreT]
    exact plainBounds_open p _ _ rfl (by simp [PlainTally.hi])

theorem omega2_bounds_plain_of {dead : DeadCheck} (hdead : dead.Sound) (fuel r : Nat) :
    let t := exploreT dead fuel r PState.init
    (t.halt : ℝ≥0∞) / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ (t.hi : ℝ≥0∞) / 2 ^ r := by
  have hs := exploreT_sound hdead fuel r PState.init [] rfl (by intro bits h; cases h)
  simp only [List.length_nil, zero_add] at hs
  simp only [Ω_U2, div_eq_mul_inv, ENNReal.inv_pow]
  exact hs

/-- Plain bounds on `Ω_U2` from the explorer: `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r`. -/
theorem omega2_bounds_plain (fuel r lo hi : Nat) (h : u2BoundsPlain fuel r = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ r := by
  simp only [u2BoundsPlain, u2TallyPlain, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact omega2_bounds_plain_of DeadCheck.sound_false fuel r

theorem deadFrom_check_sound {T budget : Nat} : DeadCheck.Sound fun P pc regs =>
    deadFrom P T budget pc regs :=
  fun _ _ _ h => deadFrom_sound h

/-- Bounds on `Ω_U2` from the explorer with the check for unreachable `%` (`deadFrom`), capped
at `T` and searching for at most `budget` steps: `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r`. -/
theorem omega2_bounds_plain_dead_with (T budget fuel r lo hi : Nat)
    (h : u2BoundsPlainDeadWith T budget fuel r = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ r := by
  simp only [u2BoundsPlainDeadWith, u2TallyPlainDeadWith, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact omega2_bounds_plain_of deadFrom_check_sound fuel r

/-- Bounds on `Ω_U2` from the explorer with the check for unreachable `%` (`deadFrom`):
`lo / 2^r ≤ Ω_U2 ≤ hi / 2^r`. -/
theorem omega2_bounds_plain_dead (fuel r lo hi : Nat) (h : u2BoundsPlainDead fuel r = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ r :=
  omega2_bounds_plain_dead_with deadCap deadBudget fuel r lo hi h

end Chaitin.U2
