import Mathlib.Tactic.FinCases
import Chaitin.U2.Omega
import Chaitin.U2.Explore
import Chaitin.U2.DeadSound

/-!
# Soundness of the U2 explorer

`omega2_bounds fuel r lo hi h` turns `u2Bounds fuel r = (lo, hi)` (`Chaitin.U2.Explore`) into
`lo / 2^r ≤ Ω_U2 ≤ hi / 2^r`, and `omega2_bounds_dead_with` does the same with `deadFrom`. The
steps:
* `brent_holds`: each outcome of `brent` is what the run does (`Outcome.Holds`);
* `tailOf_eq_codes`: at a symbol boundary in program text, the mass below a prefix is the sum
  over the 16 symbols, since no word ends inside a symbol (`not_halts_partial`), and
  `parse_toBits`: the 4 bits of a symbol parse as `feed` does;
* `exploreD_sound` and `exploreTP_sound`, by induction on the bits left. `exploreTP_sound` holds
  for any `pot` that bounds the mass below open text in units of `1 / D` (`Tally.BoundsD`); the
  plain explorer is the case `D = 1`, `pot = 1` (`exploreT_eq`), where the bound is
  `tailOf_le_weight`, and `Chaitin.U2.PotentialSound` applies it with the potential table.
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

theorem exploreDR_eq {dead : DeadCheck} {P : Program} {fuel : Nat} : ∀ b d n sp c pow lam,
    (∀ u, brent P fuel (P.start (d ++ u)) (P.start (d ++ u)) 1 0 =
      brent P n (sp.app u) (c.app u) pow lam) →
    exploreDR dead P b n sp c pow lam = exploreD dead P fuel b d := by
  intro b
  induction b with
  | zero =>
    intro d n sp c pow lam hI
    have ho : outcome P fuel d = (brentS P n sp c pow lam).toOutcome := by
      have := hI []
      simp only [List.append_nil] at this
      rw [outcome, this, brent_eq_toOutcome]
      cases sp; cases c; simp [Config.app]
    rw [exploreDR, exploreD, ho]
    cases brentS P n sp c pow lam <;> rfl
  | succ b ih =>
    intro d n sp c pow lam hI
    have ho : outcome P fuel d = (brentS P n sp c pow lam).toOutcome := by
      have := hI []
      simp only [List.append_nil] at this
      rw [outcome, this, brent_eq_toOutcome]
      cases sp; cases c; simp [Config.app]
    rw [exploreDR, exploreD, ho]
    cases hb : brentS P n sp c pow lam with
    | eof m sp' c' pow' lam' =>
      simp only [Stop.toOutcome]
      split
      · rfl
      · have hx : ∀ x : Bool, exploreDR dead P b m (sp'.push x) (c'.push x) pow' lam' =
            exploreD dead P fuel b (d ++ [x]) := fun x => ih _ _ _ _ _ _ fun u => by
          rw [List.append_assoc, List.singleton_append, hI, Config.push_app, Config.push_app]
          exact brent_app_of_eof P hb (x :: u)
        rw [hx, hx]
    | _ => rfl

theorem exploreDS_eq (dead : DeadCheck) (P : Program) (fuel b : Nat) (d : List Bool) :
    exploreDS dead P fuel b d = exploreD dead P fuel b d :=
  exploreDR_eq b d fuel _ _ 1 0 fun _ => by rw [Program.start_append]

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
def Tally.Bounds (t : Tally) (p : Word) (r : Nat) : Prop :=
  (t.halt : ℝ≥0∞) * 2⁻¹ ^ r ≤ tailOf Halts p ∧ tailOf Halts p ≤ (t.hi : ℝ≥0∞) * 2⁻¹ ^ r

theorem Tally.add_halt (a b : Tally) : (a + b).halt = a.halt + b.halt := rfl

theorem Tally.add_hi (a b : Tally) : (a + b).hi = a.hi + b.hi := by
  show a.halt + b.halt + (a.text + b.text) + (a.data + b.data) + (a.undec + b.undec) =
    a.halt + a.text + a.data + a.undec + (b.halt + b.text + b.data + b.undec)
  omega

theorem bounds_open (p : Word) (b : Nat) (t : Tally) (h0 : t.halt = 0) (hb : 2 ^ b ≤ t.hi) :
    t.Bounds p (p.length + b) := by
  refine ⟨by simp [h0], (tailOf_le_weight halts_prefixFree p).trans ?_⟩
  rw [weight_eq p b]
  gcongr
  exact_mod_cast hb

theorem bounds_dead {p : Word} (h : ∀ u, ¬ Halts (p ++ u)) (r : Nat) : (0 : Tally).Bounds p r := by
  rw [Tally.Bounds, tailOf_of_dead h]
  exact ⟨by simp [show (0 : Tally).halt = 0 from rfl], by simp⟩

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
      rw [Tally.Bounds, tailOf_of_mem halts_prefixFree (halts_of_outcome_halt hd ho),
        weight_eq p b]
      simp [Tally.hi]
    | fatal => exact bounds_dead (dead_of_outcome_fatal hd ho) _
    | loops => exact bounds_dead (dead_of_outcome_loops hd ho) _
    | undecided c =>
      simp only
      split
      · next hc => exact bounds_dead (dead_of_outcome_undecided hd ho (hdead _ _ _ hc)) _
      · exact bounds_open p b _ rfl (by simp [Tally.hi])
    | eof c =>
      simp only
      split
      · next hc => exact bounds_dead (dead_of_outcome_eof hd ho (hdead _ _ _ hc)) _
      match b with
      | 0 => exact bounds_open p 0 _ rfl (by simp [Tally.hi])
      | b + 1 =>
        have h0 := exploreD_sound hdead P fuel b (d ++ [false]) (p ++ [false]) (decode_append hd _)
        have h1 := exploreD_sound hdead P fuel b (d ++ [true]) (p ++ [true]) (decode_append hd _)
        simp only [List.length_append, List.length_singleton,
          show p.length + 1 + b = p.length + (b + 1) by omega] at h0 h1
        rw [Tally.Bounds, tailOf_eq, ite_eq_right (not_halts_of_outcome_eof hd ho), zero_add,
          Tally.add_halt, Tally.add_hi]
        push_cast
        rw [add_mul, add_mul]
        exact ⟨add_le_add h0.1 h1.1, add_le_add h0.2 h1.2⟩

theorem exploreD_text (dead : DeadCheck) (P : Program) (fuel : Nat) :
    ∀ b d, (exploreD dead P fuel b d).text = 0
  | b, d => by
    unfold exploreD
    split <;> (try split) <;> try rfl
    match b with
    | 0 => rfl
    | b + 1 =>
      show (exploreD dead P fuel b _).text + (exploreD dead P fuel b _).text = 0
      rw [exploreD_text dead P fuel b, exploreD_text dead P fuel b]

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

theorem toBits_length (c : Code) : c.toBits.length = 4 := by simp [Code.toBits]

/-- The upper bound of a tally of `exploreTP` with a potential in units of `1 / D`, in units of
`2^{-r} / D`: the open text as it is, and the rest scaled by `D`. -/
def Tally.hiScaled (D : Nat) (t : Tally) : Nat := D * (t.halt + t.data + t.undec) + t.text

/-- The bounds a tally of `exploreTP` gives on the mass below `p`, with a potential in units of
`1 / D`. -/
def Tally.BoundsD (D : Nat) (t : Tally) (p : Word) (r : Nat) : Prop :=
  (t.halt : ℝ≥0∞) * 2⁻¹ ^ r ≤ tailOf Halts p ∧
    tailOf Halts p * D ≤ (t.hiScaled D : ℝ≥0∞) * 2⁻¹ ^ r

theorem Tally.zero_hiScaled (D : Nat) : (0 : Tally).hiScaled D = 0 := by
  show D * (0 + 0 + 0) + 0 = 0
  simp

theorem Tally.add_hiScaled (D : Nat) (a b : Tally) :
    (a + b).hiScaled D = a.hiScaled D + b.hiScaled D := by
  show D * (a.halt + b.halt + (a.data + b.data) + (a.undec + b.undec)) + (a.text + b.text) =
    D * (a.halt + a.data + a.undec) + a.text + (D * (b.halt + b.data + b.undec) + b.text)
  ring

theorem boundsD_of_bounds {D : Nat} {t : Tally} {p : Word} {r : Nat} (h : t.Bounds p r)
    (ht : t.text = 0) : t.BoundsD D p r := by
  refine ⟨h.1, ?_⟩
  calc tailOf Halts p * D ≤ (t.hi : ℝ≥0∞) * 2⁻¹ ^ r * D := by gcongr; exact h.2
    _ = (t.hiScaled D : ℝ≥0∞) * 2⁻¹ ^ r := by
        simp only [Tally.hiScaled, Tally.hi, ht, add_zero]
        push_cast
        ring

theorem boundsD_dead {D : Nat} {p : Word} (h : ∀ u, ¬ Halts (p ++ u)) (r : Nat) :
    (0 : Tally).BoundsD D p r :=
  boundsD_of_bounds (bounds_dead h r) rfl

/-- The explorer is sound for any `pot` that bounds the mass below open text, in units of
`1 / D`. -/
theorem exploreTP_sound {dead : DeadCheck} (hdead : dead.Sound) (fuel : Nat) {D : Nat}
    {pot : PState → Nat}
    (hpot : ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      tailOf Halts p * D ≤ weight p * pot s) (k : Nat) :
    ∀ (b : Nat) (s : PState) (p : Word),
    parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      (exploreTP dead fuel pot k b s).BoundsD D p (p.length + (b + k))
  | b + 4, s, p, hp, hm => by
    rw [exploreTP]
    have hc : ∀ c : Code, (match feed s c with
        | none => 0
        | some s' =>
          match s'.finish with
          | some (P, d) => exploreDS dead P fuel (b + k) d
          | none => exploreTP dead fuel pot k b s' : Tally).BoundsD D (p ++ c.toBits)
            (p.length + (b + 4 + k)) := by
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
          rw [hl]
          refine exploreTP_sound hdead fuel hpot k b s' _ (by simpa using hpc) ?_
          intro bits h
          simp [PState.finish, h] at hfin
    rw [Tally.BoundsD, tailOf_eq_codes hp hm, cast_foldr_add Tally.halt rfl Tally.add_halt,
      cast_foldr_add (Tally.hiScaled D) (Tally.zero_hiScaled D) (Tally.add_hiScaled D)]
    simp only [← List.sum_map_mul_right]
    exact ⟨List.sum_le_sum fun c _ => (hc c).1, List.sum_le_sum fun c _ => (hc c).2⟩
  | 0, s, p, hp, hm | 1, s, p, hp, hm | 2, s, p, hp, hm | 3, s, p, hp, hm =>
    leaf _ s p hp hm (by simp [exploreTP])
where
  leaf (b : Nat) (s : PState) (p : Word) (hp : parse p = some ⟨s, 0, 0⟩)
      (hm : ∀ bits, s.mode ≠ .data bits) {t : Tally} (ht : t = ⟨0, 2 ^ b * pot s, 0, 0⟩) :
      t.BoundsD D p (p.length + b) := by
    subst ht
    refine ⟨by simp, (hpot p s hp hm).trans_eq ?_⟩
    simp only [Tally.hiScaled, add_zero, mul_zero, zero_add]
    rw [weight_eq p b]
    push_cast
    ring

theorem Tally.hiScaled_le {D : Nat} (hD : 0 < D) (t : Tally) :
    t.hiScaled D ≤ D * (t.halt + t.data + t.undec + (t.text + D - 1) / D) := by
  have h1 := Nat.div_add_mod (t.text + D - 1) D
  have h2 := Nat.mod_lt (t.text + D - 1) hD
  rw [Tally.hiScaled, Nat.mul_add D (t.halt + t.data + t.undec)]
  omega

/-- Bounds on `Ω_U2` from any tally that bounds the mass below the empty word, rounding the open
text up to whole units of `2^{-n}`. -/
theorem omega2_bounds_of_boundsD {D : Nat} (hD : 0 < D) {t : Tally} {n : Nat}
    (hs : t.BoundsD D [] n) :
    (t.halt : ℝ≥0∞) / 2 ^ n ≤ Ω_U2 ∧
      Ω_U2 ≤ ((t.halt + t.data + t.undec + (t.text + D - 1) / D : Nat) : ℝ≥0∞) / 2 ^ n := by
  simp only [Ω_U2, div_eq_mul_inv, ENNReal.inv_pow]
  refine ⟨hs.1, ?_⟩
  have hD0 : (D : ℝ≥0∞) ≠ 0 := by exact_mod_cast hD.ne'
  have hDt : (D : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine (ENNReal.mul_le_mul_iff_left hD0 hDt).mp ?_
  calc _ ≤ (t.hiScaled D : ℝ≥0∞) * 2⁻¹ ^ n := hs.2
    _ ≤ ((D * (t.halt + t.data + t.undec + (t.text + D - 1) / D) : Nat) : ℝ≥0∞) * 2⁻¹ ^ n := by
        gcongr; exact t.hiScaled_le hD
    _ = _ := by push_cast; ring

/-- Bounds on `Ω_U2` from `exploreTP`, for any `pot` that bounds the mass below open text in
units of `1 / D`. -/
theorem omega2_bounds_potOf {dead : DeadCheck} (hdead : dead.Sound) (fuel r k : Nat) {D : Nat}
    (hD : 0 < D) {pot : PState → Nat}
    (hpot : ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      tailOf Halts p * D ≤ weight p * pot s) :
    let t := exploreTP dead fuel pot k r PState.init
    (t.halt : ℝ≥0∞) / 2 ^ (r + k) ≤ Ω_U2 ∧
      Ω_U2 ≤ ((t.halt + t.data + t.undec + (t.text + D - 1) / D : Nat) : ℝ≥0∞) / 2 ^ (r + k) := by
  have hs := exploreTP_sound hdead fuel hpot k r PState.init [] rfl (by intro bits h; cases h)
  simp only [List.length_nil, zero_add] at hs
  exact omega2_bounds_of_boundsD hD hs

/-! ## The plain explorer -/

theorem exploreT_eq (dead : DeadCheck) (fuel : Nat) :
    ∀ b s, exploreT dead fuel b s = exploreTP dead fuel (fun _ => 1) 0 b s
  | b + 4, s => by
    rw [exploreT, exploreTP]
    congr 1
    funext c acc
    congr 1
    cases feed s c with
    | none => rfl
    | some s' =>
      simp only
      cases s'.finish with
      | some x => exact (exploreDS_eq _ _ _ _ _).symm
      | none => exact exploreT_eq dead fuel b s'
  | 0, _ | 1, _ | 2, _ | 3, _ => by simp [exploreT, exploreTP]

theorem omega2_bounds_of {dead : DeadCheck} (hdead : dead.Sound) (fuel r : Nat) :
    let t := exploreT dead fuel r PState.init
    (t.halt : ℝ≥0∞) / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ (t.hi : ℝ≥0∞) / 2 ^ r := by
  have h := omega2_bounds_potOf hdead fuel r 0 Nat.one_pos (pot := fun _ => 1)
    fun p _ _ _ => by simpa using tailOf_le_weight halts_prefixFree p
  simp only [Nat.add_sub_cancel, Nat.div_one, Nat.add_zero] at h
  simp only [exploreT_eq]
  have he : ∀ t : Tally, t.halt + t.data + t.undec + t.text = t.hi := fun t => by
    simp only [Tally.hi]; omega
  rw [he] at h
  exact h

/-- Plain bounds on `Ω_U2` from the explorer: `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r`. -/
theorem omega2_bounds (fuel r lo hi : Nat) (h : u2Bounds fuel r = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ r := by
  simp only [u2Bounds, u2Tally, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact omega2_bounds_of DeadCheck.sound_false fuel r

theorem deadFrom_check_sound {T budget : Nat} : DeadCheck.Sound fun P pc regs =>
    deadFrom P T budget pc regs :=
  fun _ _ _ h => deadFrom_sound h

/-- Bounds on `Ω_U2` from the explorer with the check for unreachable `%` (`deadFrom`), capped
at `T` and searching for at most `budget` steps: `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r`. -/
theorem omega2_bounds_dead_with (T budget fuel r lo hi : Nat)
    (h : u2BoundsDeadWith T budget fuel r = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ r := by
  simp only [u2BoundsDeadWith, u2TallyDeadWith, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact omega2_bounds_of deadFrom_check_sound fuel r

/-- Bounds on `Ω_U2` from the explorer with the check for unreachable `%` (`deadFrom`):
`lo / 2^r ≤ Ω_U2 ≤ hi / 2^r`. -/
theorem omega2_bounds_dead (fuel r lo hi : Nat) (h : u2BoundsDead fuel r = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ r :=
  omega2_bounds_dead_with deadCap deadBudget fuel r lo hi h

end Chaitin.U2
