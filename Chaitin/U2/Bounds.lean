import Chaitin.U2.Omega
import Chaitin.U2.Explore
import Chaitin.U2.DeadSound

/-!
# Soundness of the plain U2 explorer

`omega2_bounds_plain fuel r lo hi h` turns `u2BoundsPlain fuel r = (lo, hi)`
(`Chaitin.U2.Explore`) into `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r`, and `omega2_bounds_plain_dead_with`
does the same with `deadFrom`. The steps:
* `brentS_holds`: each outcome of `brentS` is what the run does (`Outcome.Holds`);
* `tailOf_eq_codes`: at a symbol boundary in program text, the mass below a prefix is the sum
  over the 16 symbols, since no word ends inside a symbol (`not_halts_partial`), and the 4 bits
  of a symbol parse as `feed` reads it (`foldlM_toBits`, `Chaitin.U2.ParseFacts`);
* `Tally.Bounds`: what a tally (`Chaitin.U2.Tally`, in units of `2^{-n} / D`) bounds below a
  prefix, built from the leaves (`bounds_leaf`, `bounds_open`, `bounds_dead`) and the splits
  (`bounds_codes`, `Tally.Bounds.add`); `omega2_bounds_of_tally` turns it into bounds on `Ω_U2`.
  The plain explorer uses `D = 1`, the combined one (`Chaitin.U2.BestSound`) `D = potD`;
* `exploreD_sound` and `exploreT_sound`, by induction on the bits left; an open prefix counts
  its full weight (`tailOf_le_weight`).
-/

open scoped ENNReal

namespace Chaitin.U2

/-! ## `brentS` -/

/-- What an outcome of `brentS` says about the run from `c0`. -/
def Outcome.Holds (P : Program) (c0 : Config) : Outcome → Prop
  | .halt => ∃ j, run P j c0 = .halt
  | .fatal => ∃ j, run P j c0 = .fatal
  | .eof c => ∃ j, run P j c0 = .next c ∧ step P c = .eof
  | .loops => ∃ j c k, run P j c0 = .next c ∧ 0 < k ∧ run P k c = .next c
  | .undecided c => ∃ j, run P j c0 = .next c

theorem brentS_holds (P : Program) (c0 : Config) : ∀ n sp c pow lam j i,
    run P j c0 = .next sp → run P i sp = .next c → (brentS P n sp c pow lam).toOutcome.Holds P c0
  | 0, _, _, _, _, j, i, hj, hi => ⟨j + i, by rw [run_add, hj]; exact hi⟩
  | n + 1, sp, c, pow, lam, j, i, hj, hi => by
    have h2 : run P (i + 1) sp = run P 1 c := by rw [run_add, hi]
    have h1 : run P (j + (i + 1)) c0 = run P 1 c := by rw [run_add, hj]; exact h2
    have h0 : run P (j + i) c0 = .next c := by rw [run_add, hj]; exact hi
    simp only [brentS]
    cases hs : step P c with
    | next c' =>
      have h1' : run P 1 c = .next c' := by simp [run, hs]
      simp only
      split_ifs with he hp
      · subst he
        exact ⟨j, c', i + 1, hj, by omega, by rw [h2, h1']⟩
      · exact brentS_holds P c0 n c' c' _ _ (j + (i + 1)) 0 (by rw [h1, h1']) rfl
      · exact brentS_holds P c0 n sp c' _ _ j (i + 1) hj (by rw [h2, h1'])
    | halt => exact ⟨j + (i + 1), by rw [h1]; simp [run, hs]⟩
    | fatal => exact ⟨j + (i + 1), by rw [h1]; simp [run, hs]⟩
    | eof => exact ⟨j + i, h0, hs⟩

theorem outcome_holds (P : Program) (fuel : Nat) (d : List Bool) :
    (outcome P fuel d).Holds P (P.start d) :=
  brentS_holds P _ fuel _ _ 1 0 0 0 rfl rfl

/-! ## Resuming at a read past the data -/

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

/-- Where `brentS` stops at a read past the data, on longer data it goes on from the same
state. -/
theorem brentS_app_of_eof (P : Program) : ∀ {n sp c pow lam m sp' c' pow' lam'},
    brentS P n sp c pow lam = .eof m sp' c' pow' lam' → ∀ u,
      brentS P n (sp.app u) (c.app u) pow lam = brentS P m (sp'.app u) (c'.app u) pow' lam'
  | 0, _, _, _, _, _, _, _, _, _, h, _ => by cases h
  | n + 1, sp, c, pow, lam, m, sp', c', pow', lam', h, u => by
    simp only [brentS] at h
    cases hs : step P c with
    | next c'' =>
      rw [hs] at h
      have hs' : step P (c.app u) = .next (c''.app u) := by
        rw [step_app P c u (by simp [hs]), hs]; rfl
      simp only [brentS, hs', Config.app_inj]
      simp only at h
      split_ifs at h ⊢ <;> first | cases h | exact brentS_app_of_eof P h u
    | halt => rw [hs] at h; cases h
    | fatal => rw [hs] at h; cases h
    | eof => rw [hs] at h; cases h; rfl

theorem Config.push_app (c : Config) (x : Bool) (u : List Bool) :
    (c.push x).app u = c.app (x :: u) := by
  simp [Config.push, Config.app]

/-- The state `(n, sp, c, pow, lam)` of `brentS` is the run of `P` on the data `d`, for every
extension of `d`. -/
def RunAt (P : Program) (fuel : Nat) (d : List Bool) (n : Nat) (sp c : Config) (pow lam : Nat) :
    Prop :=
  ∀ u, brentS P fuel (P.start (d ++ u)) (P.start (d ++ u)) 1 0 =
    brentS P n (sp.app u) (c.app u) pow lam

theorem RunAt.start (P : Program) (fuel : Nat) (d : List Bool) :
    RunAt P fuel d fuel (P.start d) (P.start d) 1 0 :=
  fun _ => by rw [Program.start_append]

theorem RunAt.outcome {P : Program} {fuel : Nat} {d : List Bool} {n : Nat} {sp c : Config}
    {pow lam : Nat} (h : RunAt P fuel d n sp c pow lam) :
    U2.outcome P fuel d = (brentS P n sp c pow lam).toOutcome := by
  have := h []
  simp only [List.append_nil] at this
  rw [U2.outcome, this]
  cases sp; cases c; simp [Config.app]

/-- At a read past the data, the run on each longer data resumes from the state of `brentS`. -/
theorem RunAt.push {P : Program} {fuel : Nat} {d : List Bool} {n : Nat} {sp c : Config}
    {pow lam : Nat} (h : RunAt P fuel d n sp c pow lam) {m : Nat} {sp' c' : Config}
    {pow' lam' : Nat} (hb : brentS P n sp c pow lam = .eof m sp' c' pow' lam') (x : Bool) :
    RunAt P fuel (d ++ [x]) m (sp'.push x) (c'.push x) pow' lam' := fun u => by
  rw [List.append_assoc, List.singleton_append, h, Config.push_app, Config.push_app]
  exact brentS_app_of_eof P hb (x :: u)

/-! ## Data prefixes -/

/-- `dead` accepts only configurations from which no run halts, on any input: a charge of `0`
that also prunes (`Chaitin.U2.DeadCheck.sound_iff_hmass`). -/
def DeadCheck.Sound (dead : DeadCheck) : Prop :=
  ∀ P pc regs, dead P pc regs = true → ∀ input m, run P m ⟨pc, regs, input⟩ ≠ .halt

theorem DeadCheck.sound_false : DeadCheck.Sound fun _ _ _ => false := by
  intro _ _ _ h
  cases h

theorem Outcome.holds_of_eq {P : Program} {fuel : Nat} {d : List Bool} {o : Outcome}
    (ho : outcome P fuel d = o) : o.Holds P (P.start d) :=
  ho ▸ outcome_holds P fuel d

section Data

variable {p : Word} {P : Program} {d : List Bool} (hd : decode p = some (P, d))
include hd

theorem halts_of_outcome_halt {fuel : Nat} (ho : outcome P fuel d = .halt) : Halts p := by
  obtain ⟨j, hj⟩ := Outcome.holds_of_eq ho
  exact ⟨P, d, hd, j, hj⟩

theorem not_halts_of_outcome_eof {fuel : Nat} {c : Config} (ho : outcome P fuel d = .eof c) :
    ¬ Halts p := by
  obtain ⟨j, hj, hs⟩ := Outcome.holds_of_eq ho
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

/-- A run that reaches a configuration `c` (`.undecided c` or `.eof c`) from which no run halts
halts on no extension. -/
theorem dead_of_outcome {fuel : Nat} {o : Outcome} {c : Config} (ho : outcome P fuel d = o)
    (hoc : o = .undecided c ∨ o = .eof c) (hc : ∀ input m, run P m ⟨c.pc, c.regs, input⟩ ≠ .halt)
    (u : Word) : ¬ Halts (p ++ u) := by
  have h := Outcome.holds_of_eq ho
  rcases hoc with rfl | rfl
  · obtain ⟨j, hj⟩ := h
    exact dead_of_reaches hd hj hc u
  · obtain ⟨j, hj, -⟩ := h
    exact dead_of_reaches hd hj hc u

theorem dead_of_outcome_fatal {fuel : Nat} (ho : outcome P fuel d = .fatal) (u : Word) :
    ¬ Halts (p ++ u) := by
  obtain ⟨j, hj⟩ := Outcome.holds_of_eq ho
  rw [halts_append_iff hd]
  rintro ⟨m, hm⟩
  have hf : run P j ((P.start d).app u) = .fatal := by
    rw [run_app P u j _ (by simp [hj]), hj]; rfl
  exact run_ne_halt_of_final hf (.inl rfl) m hm

theorem dead_of_outcome_loops {fuel : Nat} (ho : outcome P fuel d = .loops) (u : Word) :
    ¬ Halts (p ++ u) := by
  obtain ⟨j, c, k, hj, hk, hc⟩ := Outcome.holds_of_eq ho
  rw [halts_append_iff hd]
  rintro ⟨m, hm⟩
  have hj' : run P j ((P.start d).app u) = .next (c.app u) := by
    rw [run_app P u j _ (by simp [hj]), hj]; rfl
  have hc' : run P k (c.app u) = .next (c.app u) := by
    rw [run_app P u k _ (by simp [hc]), hc]; rfl
  exact run_ne_halt_of_next hj' (run_ne_halt_of_cycle hk hc') m hm

end Data

/-! ## Program text -/

theorem not_halts_partial {p : Word} {s : PState} (ho : OpenText p s) (q : Word)
    (hq : q.length < 4) : ¬ Halts (p ++ q) := by
  apply not_halts_of_decode_none
  unfold decode
  rw [parse_append, ho.parse_eq]
  simp only [Option.bind_some]
  cases ht : q.foldlM BState.feedBit ⟨s, 0, 0⟩ with
  | none => rfl
  | some t =>
    have := foldlM_partial ho.mode_ne q 0 0 (by omega) t ht
    simp only [Option.bind_some, this]
    exact PState.finish_eq_none_iff.mpr ho.mode_ne

/-! ## Splitting the mass over the next symbol -/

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

/-- The mass of any set of halting words below a text prefix at a symbol boundary splits over
its 16 symbols. -/
theorem tailOf_eq_codes_of {S : Word → Prop} (hS : ∀ w, S w → Halts w) {p : Word} {s : PState}
    (ho : OpenText p s) :
    tailOf S p = ((List.finRange 16).map fun c => tailOf S (p ++ Code.toBits c)).sum := by
  rw [tailOf_eq_bitStrings S 4 p (fun v hv h => not_halts_partial ho v hv (hS _ h)),
    bitStrings_four, List.map_map]
  rfl

theorem tailOf_eq_codes {p : Word} {s : PState} (ho : OpenText p s) :
    tailOf Halts p = ((List.finRange 16).map fun c => tailOf Halts (p ++ Code.toBits c)).sum :=
  tailOf_eq_codes_of (fun _ h => h) ho

theorem weight_append_code (p : Word) (c : Code) :
    weight (p ++ c.toBits) = weight p * 2⁻¹ ^ 4 := by
  rw [weight_append, weight, weight, Code.toBits_length]

theorem weight_mul_sum_codes (p : Word) (f : Code → ℝ≥0∞) :
    ((List.finRange 16).map fun c => weight (p ++ c.toBits) * f c).sum =
      weight p * 2⁻¹ ^ 4 * ((List.finRange 16).map f).sum := by
  simp only [weight_append_code]
  rw [List.sum_map_mul_left]

theorem weight_mul_sixteen (p : Word) (v : ℝ≥0∞) :
    weight p * 2⁻¹ ^ 4 * (16 * v) = weight p * v := by
  have h16 : (2 : ℝ≥0∞)⁻¹ ^ 4 * 16 = 1 := by
    rw [show (16 : ℝ≥0∞) = 2 ^ 4 by norm_num, mul_comm]; exact ENNReal.two_pow_mul_inv_two_pow 4
  rw [mul_assoc, ← mul_assoc _ 16, h16, one_mul]

/-- **One symbol of an upper bound.** If `tailOf S` splits over the 16 symbols below `p`, each
child `p c` has `tail · K ≤ 2^{-|p c|} · f c`, and the `f c` sum to at most `16 v`, then
`tail p · K ≤ 2^{-|p|} · v`. -/
theorem tailOf_mul_le_of_codes {S : Word → Prop} {p : Word} {K v : ℝ≥0∞} (f : Code → ℝ≥0∞)
    (htail : tailOf S p = ((List.finRange 16).map fun c => tailOf S (p ++ Code.toBits c)).sum)
    (hc : ∀ c, tailOf S (p ++ c.toBits) * K ≤ weight (p ++ c.toBits) * f c)
    (hsum : ((List.finRange 16).map f).sum ≤ 16 * v) : tailOf S p * K ≤ weight p * v := by
  rw [htail, ← List.sum_map_mul_right]
  calc _ ≤ ((List.finRange 16).map fun c => weight (p ++ c.toBits) * f c).sum :=
        List.sum_le_sum fun c _ => hc c
    _ = weight p * 2⁻¹ ^ 4 * ((List.finRange 16).map f).sum := weight_mul_sum_codes p f
    _ ≤ weight p * 2⁻¹ ^ 4 * (16 * v) := by gcongr
    _ = weight p * v := weight_mul_sixteen p v

/-- **One symbol of a lower bound**, the mirror of `tailOf_mul_le_of_codes`. -/
theorem le_tailOf_mul_of_codes {S : Word → Prop} {p : Word} {K v : ℝ≥0∞} (f : Code → ℝ≥0∞)
    (htail : tailOf S p = ((List.finRange 16).map fun c => tailOf S (p ++ Code.toBits c)).sum)
    (hc : ∀ c, weight (p ++ c.toBits) * f c ≤ tailOf S (p ++ c.toBits) * K)
    (hsum : 16 * v ≤ ((List.finRange 16).map f).sum) : weight p * v ≤ tailOf S p * K := by
  rw [htail, ← List.sum_map_mul_right]
  calc weight p * v = weight p * 2⁻¹ ^ 4 * (16 * v) := (weight_mul_sixteen p v).symm
    _ ≤ weight p * 2⁻¹ ^ 4 * ((List.finRange 16).map f).sum := by gcongr
    _ = _ := (weight_mul_sum_codes p f).symm
    _ ≤ _ := List.sum_le_sum fun c _ => hc c

/-! ## Data prefixes in the explorer -/

private theorem weight_eq (p : Word) (b : Nat) : weight p = 2 ^ b * 2⁻¹ ^ (p.length + b) := by
  rw [weight, pow_add, mul_left_comm, ENNReal.two_pow_mul_inv_two_pow, mul_one]

/-! ## Bounds from a tally -/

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

/-- The bounds a tally gives on the mass below `p`, in units of `2^{-n} / D`. -/
def Tally.Bounds (D : Nat) (t : Tally) (p : Word) (n : Nat) : Prop :=
  (t.loS D : ℝ≥0∞) * 2⁻¹ ^ n ≤ tailOf Halts p * D ∧
    tailOf Halts p * D ≤ (t.hiS D : ℝ≥0∞) * 2⁻¹ ^ n

/-- A tally of no weight, such as a node counter (`Tally.tnode`, `Tally.dnode`), adds nothing to
the bounds. -/
theorem Tally.Bounds.node {D : Nat} {z t : Tally} {p : Word} {n : Nat} (hl : z.loS D = 0)
    (hh : z.hiS D = 0) (h : t.Bounds D p n) : (z + t).Bounds D p n := by
  rw [Tally.Bounds, Tally.loS_add, Tally.hiS_add, hl, hh, Nat.zero_add, Nat.zero_add]
  exact h

theorem Tally.Bounds.add {D : Nat} {a b : Tally} {p : Word} {n : Nat}
    {x y : ℝ≥0∞} (ha : (a.loS D : ℝ≥0∞) * 2⁻¹ ^ n ≤ x * D ∧ x * D ≤ (a.hiS D : ℝ≥0∞) * 2⁻¹ ^ n)
    (hb : (b.loS D : ℝ≥0∞) * 2⁻¹ ^ n ≤ y * D ∧ y * D ≤ (b.hiS D : ℝ≥0∞) * 2⁻¹ ^ n)
    (hp : tailOf Halts p = x + y) : (a + b).Bounds D p n := by
  rw [Tally.Bounds, Tally.loS_add, Tally.hiS_add, hp]
  push_cast
  rw [add_mul, add_mul, add_mul]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem bounds_dead {D : Nat} {t : Tally} {p : Word} (h : ∀ u, ¬ Halts (p ++ u))
    (ht : t.loS D = 0) (n : Nat) : t.Bounds D p n := by
  rw [Tally.Bounds, tailOf_of_dead h, ht]
  simp

/-- A leaf charged `lo` and `hi` in units of `1 / D` of its weight `2^{-|p|} = 2^b · 2^{-n}`. -/
theorem bounds_leaf {D : Nat} {t : Tally} {p : Word} {b : Nat} {lo hi : ℝ≥0∞}
    (h1 : lo * weight p ≤ tailOf Halts p * D) (h2 : tailOf Halts p * D ≤ hi * weight p)
    (hl : (t.loS D : ℝ≥0∞) ≤ 2 ^ b * lo) (hh : 2 ^ b * hi ≤ (t.hiS D : ℝ≥0∞)) :
    t.Bounds D p (p.length + b) := by
  rw [weight_eq p b] at h1 h2
  constructor
  · calc (t.loS D : ℝ≥0∞) * 2⁻¹ ^ (p.length + b) ≤ 2 ^ b * lo * 2⁻¹ ^ (p.length + b) := by
          gcongr
      _ = lo * (2 ^ b * 2⁻¹ ^ (p.length + b)) := by ring
      _ ≤ _ := h1
  · calc tailOf Halts p * D ≤ hi * (2 ^ b * 2⁻¹ ^ (p.length + b)) := h2
      _ = 2 ^ b * hi * 2⁻¹ ^ (p.length + b) := by ring
      _ ≤ _ := by gcongr

/-- A halting word: its weight from below and from above. -/
theorem bounds_halts {D : Nat} {t : Tally} {p : Word} (h : Halts p) (b : Nat)
    (hl : t.loS D ≤ D * 2 ^ b) (hh : D * 2 ^ b ≤ t.hiS D) : t.Bounds D p (p.length + b) := by
  have ht := tailOf_of_mem halts_prefixFree h
  exact bounds_leaf (lo := D) (hi := D) (by rw [ht, mul_comm]) (by rw [ht, mul_comm])
    (by rw [mul_comm]; exact_mod_cast hl) (by rw [mul_comm]; exact_mod_cast hh)

/-- An open leaf: nothing from below, its full weight from above. -/
theorem bounds_open {D : Nat} {t : Tally} (p : Word) (b : Nat) (ht : t.loS D = 0)
    (hb : 2 ^ b * D ≤ t.hiS D) : t.Bounds D p (p.length + b) := by
  refine bounds_leaf (lo := 0) (hi := D) (by simp) ?_ (by simp [ht]) (by exact_mod_cast hb)
  rw [mul_comm]
  gcongr
  exact tailOf_le_weight halts_prefixFree p

section DataLeaves

variable {p : Word} {P : Program} {d : List Bool} (hd : decode p = some (P, d)) {fuel : Nat}
include hd

/-- A data node whose run halts: its full weight. -/
theorem bounds_outcome_halt (ho : outcome P fuel d = .halt) (D b : Nat) :
    (Tally.ofHalt (2 ^ b)).Bounds D p (p.length + b) :=
  bounds_halts (halts_of_outcome_halt hd ho) b (by simp) (by simp)

/-- A data node whose run fails: nothing. -/
theorem bounds_outcome_fatal (ho : outcome P fuel d = .fatal) (D n : Nat) :
    (0 : Tally).Bounds D p n :=
  bounds_dead (dead_of_outcome_fatal hd ho) rfl n

/-- A data node whose run loops: nothing. -/
theorem bounds_outcome_loops (ho : outcome P fuel d = .loops) (D n : Nat) :
    (0 : Tally).Bounds D p n :=
  bounds_dead (dead_of_outcome_loops hd ho) rfl n

/-- A data node whose run reaches a configuration a sound `dead` rejects: nothing. -/
theorem bounds_outcome_dead {dead : DeadCheck} (hdead : dead.Sound) {o : Outcome} {c : Config}
    (ho : outcome P fuel d = o) (hoc : o = .undecided c ∨ o = .eof c)
    (h : dead P c.pc c.regs = true) (D n : Nat) : (0 : Tally).Bounds D p n :=
  bounds_dead (dead_of_outcome hd ho hoc (hdead _ _ _ h)) rfl n

/-- A data node whose run reads past its data splits over the next bit. -/
theorem bounds_data_split {c : Config} (ho : outcome P fuel d = .eof c) {D n : Nat} {a b : Tally}
    (ha : a.Bounds D (p ++ [false]) n) (hb : b.Bounds D (p ++ [true]) n) : (a + b).Bounds D p n :=
  Tally.Bounds.add ha hb <| by
    rw [tailOf_eq, ite_eq_right (not_halts_of_outcome_eof hd ho), zero_add]

end DataLeaves

theorem foldr_add_init {α : Type} (l : List α) (X : α → Tally) (z : Tally) :
    l.foldr (init := z) (fun c acc => X c + acc) =
      l.foldr (init := 0) (fun c acc => X c + acc) + z := by
  induction l with
  | nil => exact (Tally.zero_add z).symm
  | cons c l ih => rw [List.foldr_cons, List.foldr_cons, ih, Tally.add_assoc]

/-- The mass below a text prefix at a symbol boundary splits over its 16 symbols, summed from a
tally `z` of no weight. -/
theorem bounds_codes {D : Nat} {p : Word} {s : PState} (ho : OpenText p s) {n : Nat} {z : Tally}
    (hzl : z.loS D = 0) (hzh : z.hiS D = 0) (X : Code → Tally)
    (hX : ∀ c, (X c).Bounds D (p ++ c.toBits) n) :
    ((List.finRange 16).foldr (init := z) fun c acc => X c + acc).Bounds D p n := by
  rw [foldr_add_init, Tally.Bounds, Tally.loS_add, Tally.hiS_add, hzl, hzh, Nat.add_zero,
    Nat.add_zero, tailOf_eq_codes ho, cast_foldr_add (Tally.loS D) (Tally.loS_zero D)
    (Tally.loS_add D), cast_foldr_add (Tally.hiS D) (Tally.hiS_zero D) (Tally.hiS_add D)]
  simp only [← List.sum_map_mul_right]
  exact ⟨List.sum_le_sum fun c _ => (hX c).1, List.sum_le_sum fun c _ => (hX c).2⟩

theorem foldr_hom {α M : Type} (v : M → Tally) (add : M → M → M)
    (hadd : ∀ a b, v (add a b) = v a + v b) (l : List α) (F : α → M) (z : M) :
    v (l.foldr (init := z) fun c acc => add (F c) acc) =
      l.foldr (init := v z) fun c acc => v (F c) + acc := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.foldr_cons, List.foldr_cons, hadd, ih]

/-- **The walk of the text bounds the mass below its root**, valued by an additive `v` in
tallies: if `skip` holds only where no word halts below (a potential of `0` that also prunes,
`Chaitin.U2.TextCheck.sound_iff_tailOf`), `node` has no weight, every leaf and every complete
program gets bounds, and the states carried down keep an invariant `Inv`, then the walk below
every text prefix at a symbol boundary gets bounds. -/
theorem walkText_bounds {β M : Type} {zero : M} {add : M → M → M} {node : M}
    {skip : PState → Bool} {expand : Nat → β → PState → Bool} {leaf : Nat → β → PState → M}
    {prog : Nat → β → Code → PState → Program → List Bool → M} {next : β → Code → PState → β}
    {D : Nat} (v : M → Tally) (hzero : v zero = 0) (hadd : ∀ a b, v (add a b) = v a + v b)
    (hnode : (v node).loS D = 0 ∧ (v node).hiS D = 0)
    (hskip : ∀ p s, parse p = some ⟨s, 0, 0⟩ → skip s = true → ∀ u, ¬ Halts (p ++ u))
    (Inv : β → PState → Prop)
    (hnext : ∀ x s c s', Inv x s → feed s c = some s' → Inv (next x c s') s')
    (hleaf : ∀ b x s p, Inv x s → OpenText p s → (v (leaf b x s)).Bounds D p (p.length + b))
    (hprog : ∀ b x c s' P d p, s'.finish = some (P, d) → parse p = some ⟨s', 0, 0⟩ →
      decode p = some (P, d) → (v (prog b x c s' P d)).Bounds D p (p.length + b)) :
    ∀ (b : Nat) (x : β) (s : PState) (p : Word), Inv x s → OpenText p s →
      (v (walkText zero add node skip expand leaf prog next b x s)).Bounds D p (p.length + b)
  | b + 4, x, s, p, hx, ho => by
    rw [walkText]
    split
    · rw [foldr_hom v add hadd]
      refine bounds_codes ho hnode.1 hnode.2 _ fun c => ?_
      have hpc := ho.parse_code c
      rw [length_append_code p c b]
      cases hf : feed s c with
      | none =>
        rw [hf] at hpc
        rw [hzero]
        exact bounds_dead (not_halts_of_parse_none hpc) rfl _
      | some s' =>
        rw [hf] at hpc
        have hpc' : parse (p ++ c.toBits) = some ⟨s', 0, 0⟩ := by simpa using hpc
        simp only
        cases hfin : s'.finish with
        | some x' =>
          obtain ⟨P, d⟩ := x'
          exact hprog b x c s' P d _ hfin hpc' (by simp [decode, hpc, hfin])
        | none =>
          simp only
          split
          · next hk =>
            rw [hzero]
            exact bounds_dead (hskip _ _ hpc' hk) rfl _
          · exact walkText_bounds v hzero hadd hnode hskip Inv hnext hleaf hprog b _ s' _
              (hnext x s c s' hx hf) (ho.code hf hfin)
    · exact hleaf _ x s p hx ho
  | 0, x, s, p, hx, ho | 1, x, s, p, hx, ho | 2, x, s, p, hx, ho | 3, x, s, p, hx, ho => by
    simp only [walkText]
    exact hleaf _ x s p hx ho

theorem omega2_bounds_of_tally {D : Nat} (hD : 0 < D) {t : Tally} {n : Nat}
    (hs : t.Bounds D [] n) :
    (t.lo D : ℝ≥0∞) / 2 ^ n ≤ Ω_U2 ∧ Ω_U2 ≤ (t.hi D : ℝ≥0∞) / 2 ^ n := by
  simp only [Ω_U2, div_eq_mul_inv, ENNReal.inv_pow]
  have hD0 : (D : ℝ≥0∞) ≠ 0 := by exact_mod_cast hD.ne'
  have hDt : (D : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hlo : D * t.lo D ≤ t.loS D := by
    have := Nat.div_mul_le_self t.dlo D
    simp only [Tally.lo, Weights.lo, Tally.weights, Tally.loS, Nat.mul_add]
    rw [Nat.mul_comm D (t.dlo / D)]
    omega
  have hhi : t.hiS D ≤ D * t.hi D := by
    have h1 := Nat.div_add_mod (t.text + t.dhi + D - 1) D
    have h2 := Nat.mod_lt (t.text + t.dhi + D - 1) hD
    simp only [Tally.hi, Weights.hi, Tally.weights, Tally.hiS, Nat.mul_add]
    omega
  constructor
  · refine (ENNReal.mul_le_mul_iff_left hD0 hDt).mp ?_
    calc (t.lo D : ℝ≥0∞) * 2⁻¹ ^ n * D = ((D * t.lo D : Nat) : ℝ≥0∞) * 2⁻¹ ^ n := by
          push_cast; ring
      _ ≤ (t.loS D : ℝ≥0∞) * 2⁻¹ ^ n := by gcongr
      _ ≤ _ := hs.1
  · refine (ENNReal.mul_le_mul_iff_left hD0 hDt).mp ?_
    calc tailOf Halts [] * D ≤ (t.hiS D : ℝ≥0∞) * 2⁻¹ ^ n := hs.2
      _ ≤ ((D * t.hi D : Nat) : ℝ≥0∞) * 2⁻¹ ^ n := by gcongr
      _ = _ := by push_cast; ring

/-- `omega2_bounds_of_tally` for bounds below the root as the explorers state them. -/
theorem omega2_bounds_of_root {D : Nat} (hD : 0 < D) {t : Tally} {n : Nat}
    (hs : t.Bounds D [] (([] : Word).length + n)) :
    (t.lo D : ℝ≥0∞) / 2 ^ n ≤ Ω_U2 ∧ Ω_U2 ≤ (t.hi D : ℝ≥0∞) / 2 ^ n := by
  rw [List.length_nil, Nat.zero_add] at hs
  exact omega2_bounds_of_tally hD hs

/-! ## The plain explorer -/

theorem exploreD_sound {dead : DeadCheck} (hdead : dead.Sound) (P : Program) (fuel : Nat) :
    ∀ (b : Nat) (d : List Bool) (p : Word),
    decode p = some (P, d) → (exploreD dead P fuel b d).Bounds 1 p (p.length + b)
  | b, d, p, hd => by
    unfold exploreD
    cases ho : outcome P fuel d with
    | halt => exact bounds_outcome_halt hd ho 1 b
    | fatal => exact bounds_outcome_fatal hd ho 1 _
    | loops => exact bounds_outcome_loops hd ho 1 _
    | undecided c =>
      simp only
      split
      · next hc => exact bounds_outcome_dead hd hdead ho (.inl rfl) hc 1 _
      · exact bounds_open p b rfl (by simp)
    | eof c =>
      simp only
      split
      · next hc => exact bounds_outcome_dead hd hdead ho (.inr rfl) hc 1 _
      match b with
      | 0 => exact bounds_open p 0 rfl (by simp)
      | b + 1 =>
        have h0 := exploreD_sound hdead P fuel b (d ++ [false]) (p ++ [false]) (decode_append hd _)
        have h1 := exploreD_sound hdead P fuel b (d ++ [true]) (p ++ [true]) (decode_append hd _)
        simp only [List.length_append, List.length_singleton,
          show p.length + 1 + b = p.length + (b + 1) by omega] at h0 h1
        exact bounds_data_split hd ho h0 h1

/-- The plain explorer bounds the mass below every text prefix at a symbol boundary. -/
theorem exploreT_sound {dead : DeadCheck} (hdead : dead.Sound) (fuel : Nat) (b : Nat)
    (s : PState) (p : Word) (ho : OpenText p s) :
    (exploreT dead fuel b s).Bounds 1 p (p.length + b) :=
  walkText_bounds id rfl (fun _ _ => rfl) ⟨rfl, rfl⟩ (fun _ _ _ h => (Bool.false_ne_true h).elim)
    (fun _ _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun b _ _ p _ _ => bounds_open p b rfl (by simp))
    (fun b _ _ _ P d _ _ _ hd => exploreD_sound hdead P fuel b d _ hd) b () s p trivial ho

theorem omega2_bounds_plain_of {dead : DeadCheck} (hdead : dead.Sound) (fuel r : Nat) :
    let t := exploreT dead fuel r PState.init
    (t.lo 1 : ℝ≥0∞) / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ (t.hi 1 : ℝ≥0∞) / 2 ^ r := by
  exact omega2_bounds_of_root Nat.one_pos
    (exploreT_sound hdead fuel r PState.init [] OpenText.init)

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
