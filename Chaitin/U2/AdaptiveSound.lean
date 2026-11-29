import Chaitin.U2.Adaptive
import Chaitin.U2.JobsSound

/-!
# Soundness of the adaptive explorer

The only new fact is that a node may stop early: its leaf charge bounds the mass below it. For
open text that is the potential bound of `exploreTP_sound`; for a run that reads past its data
it is `LeafCharge.Sound`, stated with the halting mass `haltMass P c` of the configuration `c`
(`tailOf_eq_weight_mul_haltMass`: the mass below the prefix is its weight times `haltMass`). The
splits are those of `Chaitin.U2.Bounds` (`tailOf_eq_codes`, `tailOf_eq`, the resumed runs of
`brent_app_of_eof`).

* `omega2_bounds_adaptive_with`: `lo / 2^R ≤ Ω_U2 ≤ hi / 2^R` for any sound leaf charge, and
  `omega2_bounds_adaptive` for `u2BoundsA` (the full-weight charge);
* `omega2_bounds_jobsA`: the same for the adaptive values of the jobs of any frontier;
* `u2BoundsA_zero`: with both thresholds `0`, `u2BoundsA` is `u2BoundsPotK` without a data
  margin.
-/

open scoped ENNReal

namespace Chaitin.U2

/-! ## Leaf charges -/

/-- The mass of the data words `u` on which the run from `c`, with `u` appended to its input,
halts. -/
noncomputable def haltMass (P : Program) (c : Config) : ℝ≥0∞ :=
  tailOf (fun u => ∃ m, run P m (c.app u) = .halt) []

/-- `ch P c = (lo, hi)` bounds `D` times the halting mass at every reachable configuration that
reads past its data. -/
def LeafCharge.Sound (D : Nat) (ch : LeafCharge) : Prop :=
  ∀ P d j c, run P j (P.start d) = .next c → step P c = .eof →
    ((ch P c).1 : ℝ≥0∞) ≤ D * haltMass P c ∧ D * haltMass P c ≤ ((ch P c).2 : ℝ≥0∞)

theorem Config.app_app (c : Config) (u v : List Bool) : (c.app u).app v = c.app (u ++ v) := by
  simp [Config.app, List.append_assoc]

theorem haltMass_le_one (P : Program) (c : Config) : haltMass P c ≤ 1 := by
  have h : PrefixFree fun u => ∃ m, run P m (c.app u) = .halt := by
    rintro u v ⟨n, hn⟩ ⟨m, hm⟩
    by_contra hne
    have hf : run P n ((c.app u).app v) = .fatal := by
      rw [run_app P v n _ (by simp [hn]), hn]
      simp [Result.app, hne]
    rw [Config.app_app] at hf
    exact run_ne_halt_of_final hf (.inl rfl) m hm
  unfold haltMass
  simpa [weight] using tailOf_le_weight h []

/-- The mass below a prefix whose run has reached `c` is its weight times the halting mass of
`c`. -/
theorem tailOf_eq_weight_mul_haltMass {p : Word} {P : Program} {d : List Bool} {j : Nat}
    {c : Config} (hd : decode p = some (P, d)) (hj : run P j (P.start d) = .next c) :
    tailOf Halts p = weight p * haltMass P c := by
  classical
  rw [tailOf_eq_weight_mul, haltMass, tailOf]
  congr 1
  refine tsum_congr fun u => ?_
  simp only [List.nil_append]
  refine if_congr ?_ rfl rfl
  rw [halts_append_iff hd]
  have hj' : run P j ((P.start d).app u) = .next (c.app u) := by
    rw [run_app P u j _ (by simp [hj]), hj]; rfl
  constructor
  · rintro ⟨n, hn⟩
    rcases Nat.le_total n j with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [run_add, hn] at hj'
      cases hj'
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [run_add, hj'] at hn
      exact ⟨k, hn⟩
  · rintro ⟨m, hm⟩
    exact ⟨j + m, by rw [run_add, hj']; exact hm⟩

theorem chargeFull_sound (D : Nat) : (chargeFull D).Sound D := by
  intro P _ _ c _ _
  refine ⟨by simp [chargeFull], ?_⟩
  calc (D : ℝ≥0∞) * haltMass P c ≤ D * 1 := by gcongr; exact haltMass_le_one P c
    _ = _ := by simp [chargeFull]

theorem chargeDead_sound (D : Nat) {dead : DeadCheck} (hdead : dead.Sound) :
    (chargeDead D dead).Sound D := by
  intro P _ _ c _ _
  unfold chargeDead
  split
  · next h =>
    have h0 : haltMass P c = 0 := tailOf_of_dead fun u ⟨m, hm⟩ => hdead _ _ _ h _ m hm
    simp [h0]
  · exact (chargeFull_sound D P _ _ c ‹_› ‹_›)

/-! ## Bounds from an adaptive tally -/

/-- The lower bound, in units of `2^{-n} / D`. -/
def ATally.loS (D : Nat) (t : ATally) : Nat := D * t.halt + t.dlo

/-- The upper bound, in units of `2^{-n} / D`. -/
def ATally.hiS (D : Nat) (t : ATally) : Nat := D * (t.halt + t.undec) + t.text + t.dhi

/-- The bounds an adaptive tally gives on the mass below `p`, in units of `2^{-n} / D`. -/
def ATally.BoundsA (D : Nat) (t : ATally) (p : Word) (n : Nat) : Prop :=
  (t.loS D : ℝ≥0∞) * 2⁻¹ ^ n ≤ tailOf Halts p * D ∧
    tailOf Halts p * D ≤ (t.hiS D : ℝ≥0∞) * 2⁻¹ ^ n

theorem ATally.loS_add (D : Nat) (a b : ATally) : (a + b).loS D = a.loS D + b.loS D := by
  show D * (a.halt + b.halt) + (a.dlo + b.dlo) = D * a.halt + a.dlo + (D * b.halt + b.dlo)
  ring

theorem ATally.hiS_add (D : Nat) (a b : ATally) : (a + b).hiS D = a.hiS D + b.hiS D := by
  show D * (a.halt + b.halt + (a.undec + b.undec)) + (a.text + b.text) + (a.dhi + b.dhi) =
    D * (a.halt + a.undec) + a.text + a.dhi + (D * (b.halt + b.undec) + b.text + b.dhi)
  ring

theorem ATally.loS_zero (D : Nat) : (0 : ATally).loS D = 0 := by
  show D * 0 + 0 = 0
  simp

theorem ATally.hiS_zero (D : Nat) : (0 : ATally).hiS D = 0 := by
  show D * (0 + 0) + 0 + 0 = 0
  simp

/-- A node counter adds nothing to the bounds. -/
theorem ATally.BoundsA.node {D : Nat} {t : ATally} {p : Word} {n : Nat} (h : t.BoundsA D p n)
    (x y : Nat) : (⟨0, 0, 0, 0, 0, x, y⟩ + t : ATally).BoundsA D p n := by
  have hl : (⟨0, 0, 0, 0, 0, x, y⟩ + t : ATally).loS D = t.loS D := by
    rw [ATally.loS_add]; simp [ATally.loS]
  have hh : (⟨0, 0, 0, 0, 0, x, y⟩ + t : ATally).hiS D = t.hiS D := by
    rw [ATally.hiS_add]; simp [ATally.hiS]
  rw [ATally.BoundsA, hl, hh]
  exact h

theorem ATally.BoundsA.add {D : Nat} {a b : ATally} {p : Word} {n : Nat}
    {x y : ℝ≥0∞} (ha : (a.loS D : ℝ≥0∞) * 2⁻¹ ^ n ≤ x * D ∧ x * D ≤ (a.hiS D : ℝ≥0∞) * 2⁻¹ ^ n)
    (hb : (b.loS D : ℝ≥0∞) * 2⁻¹ ^ n ≤ y * D ∧ y * D ≤ (b.hiS D : ℝ≥0∞) * 2⁻¹ ^ n)
    (hp : tailOf Halts p = x + y) : (a + b).BoundsA D p n := by
  rw [ATally.BoundsA, ATally.loS_add, ATally.hiS_add, hp]
  push_cast
  rw [add_mul, add_mul, add_mul]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem boundsA_dead {D : Nat} {t : ATally} {p : Word} (h : ∀ u, ¬ Halts (p ++ u))
    (ht : t.loS D = 0) (n : Nat) : t.BoundsA D p n := by
  rw [ATally.BoundsA, tailOf_of_dead h, ht]
  simp

/-- A leaf charged `lo` and `hi` in units of `1 / D` of its weight `2^{-|p|} = 2^b · 2^{-n}`. -/
theorem boundsA_leaf {D : Nat} {t : ATally} {p : Word} {b : Nat} {lo hi : ℝ≥0∞}
    (h1 : lo * weight p ≤ tailOf Halts p * D) (h2 : tailOf Halts p * D ≤ hi * weight p)
    (hl : (t.loS D : ℝ≥0∞) ≤ 2 ^ b * lo) (hh : 2 ^ b * hi ≤ (t.hiS D : ℝ≥0∞)) :
    t.BoundsA D p (p.length + b) := by
  rw [weight_eq p b] at h1 h2
  constructor
  · calc (t.loS D : ℝ≥0∞) * 2⁻¹ ^ (p.length + b) ≤ 2 ^ b * lo * 2⁻¹ ^ (p.length + b) := by
          gcongr
      _ = lo * (2 ^ b * 2⁻¹ ^ (p.length + b)) := by ring
      _ ≤ _ := h1
  · calc tailOf Halts p * D ≤ hi * (2 ^ b * 2⁻¹ ^ (p.length + b)) := h2
      _ = 2 ^ b * hi * 2⁻¹ ^ (p.length + b) := by ring
      _ ≤ _ := by gcongr

/-! ## Data nodes -/

theorem exploreDA_sound {dead : DeadCheck} (hdead : dead.Sound) {D : Nat} {ch : LeafCharge}
    (hch : ch.Sound D) (Ed : Nat) (P : Program) (fuel : Nat) :
    ∀ (b : Nat) (d : List Bool) (n : Nat) (sp c : Config) (pow lam : Nat) (p : Word),
    decode p = some (P, d) →
    (∀ u, brent P fuel (P.start (d ++ u)) (P.start (d ++ u)) 1 0 =
      brent P n (sp.app u) (c.app u) pow lam) →
    (exploreDA dead ch Ed P b n sp c pow lam).BoundsA D p (p.length + b)
  | b, d, n, sp, c, pow, lam, p, hd, hI => by
    have ho : outcome P fuel d = (brentS P n sp c pow lam).toOutcome := by
      have := hI []
      simp only [List.append_nil] at this
      rw [outcome, this, brent_eq_toOutcome]
      cases sp; cases c; simp [Config.app]
    rw [exploreDA]
    cases hb : brentS P n sp c pow lam with
    | halt =>
      rw [hb] at ho
      have ht := tailOf_of_mem halts_prefixFree (halts_of_outcome_halt hd ho)
      refine boundsA_leaf (lo := D) (hi := D) (by rw [ht, mul_comm]) (by rw [ht, mul_comm])
        ?_ ?_ <;> simp [ATally.loS, ATally.hiS, mul_comm]
    | fatal =>
      rw [hb] at ho
      exact boundsA_dead (dead_of_outcome_fatal hd ho) rfl _
    | loops =>
      rw [hb] at ho
      exact boundsA_dead (dead_of_outcome_loops hd ho) rfl _
    | undecided c' =>
      rw [hb] at ho
      simp only
      split
      · next h => exact boundsA_dead (dead_of_outcome_undecided hd ho (hdead _ _ _ h)) rfl _
      · refine boundsA_leaf (lo := 0) (hi := D) (by simp) ?_ (by simp [ATally.loS]) ?_
        · rw [mul_comm]; gcongr; exact tailOf_le_weight halts_prefixFree p
        · simp [ATally.hiS, mul_comm]
    | eof m sp' c' pow' lam' =>
      rw [hb] at ho
      simp only [Stop.toOutcome] at ho
      simp only
      split
      · next h => exact boundsA_dead (dead_of_outcome_eof hd ho (hdead _ _ _ h)) rfl _
      have hh := outcome_holds P fuel d
      rw [ho] at hh
      obtain ⟨j, hj, hs⟩ := hh
      have hq := hch P d j c' hj hs
      have leaf : ∀ (b' : Nat) (t : ATally), (t.loS D : ℝ≥0∞) ≤ 2 ^ b' * (ch P c').1 →
          2 ^ b' * ((ch P c').2 : ℝ≥0∞) ≤ t.hiS D → t.BoundsA D p (p.length + b') := by
        intro b' t hl hh'
        refine boundsA_leaf (lo := (ch P c').1) (hi := (ch P c').2) ?_ ?_ hl hh'
        · rw [tailOf_eq_weight_mul_haltMass hd hj]
          calc ((ch P c').1 : ℝ≥0∞) * weight p = weight p * (ch P c').1 := mul_comm _ _
            _ ≤ weight p * (D * haltMass P c') := by gcongr; exact hq.1
            _ = _ := by ring
        · rw [tailOf_eq_weight_mul_haltMass hd hj]
          calc weight p * haltMass P c' * D = weight p * (D * haltMass P c') := by ring
            _ ≤ weight p * (ch P c').2 := by gcongr; exact hq.2
            _ = _ := mul_comm _ _
      match b with
      | 0 => exact leaf 0 _ (by simp [ATally.loS]) (by simp [ATally.hiS])
      | b + 1 =>
        simp only
        split
        · refine ATally.BoundsA.node ?_ _ _
          have hx : ∀ x : Bool, (exploreDA dead ch Ed P b m (sp'.push x) (c'.push x) pow' lam').BoundsA
              D (p ++ [x]) (p.length + (b + 1)) := fun x => by
            have := exploreDA_sound hdead hch Ed P fuel b (d ++ [x]) m (sp'.push x) (c'.push x) pow' lam'
              (p ++ [x])
              (decode_append hd _) fun u => by
                rw [List.append_assoc, List.singleton_append, hI, Config.push_app, Config.push_app]
                exact brent_app_of_eof P hb (x :: u)
            simpa [show p.length + 1 + b = p.length + (b + 1) by omega] using this
          refine ATally.BoundsA.add (hx false) (hx true) ?_
          rw [tailOf_eq, ite_eq_right (not_halts_of_outcome_eof hd ho), zero_add]
        · exact leaf (b + 1) _ (by simp [ATally.loS]) (by simp [ATally.hiS])

/-! ## Text nodes -/

/-- The mass below a text prefix at a symbol boundary splits over its 16 symbols. -/
theorem boundsA_codes {D : Nat} {p : Word} {s : PState} (hp : parse p = some ⟨s, 0, 0⟩)
    (hm : ∀ bits, s.mode ≠ .data bits) {n : Nat} (X : Code → ATally)
    (hX : ∀ c, (X c).BoundsA D (p ++ c.toBits) n) :
    ((List.finRange 16).foldr (init := 0) fun c acc => X c + acc).BoundsA D p n := by
  rw [ATally.BoundsA, tailOf_eq_codes hp hm, cast_foldr_add (ATally.loS D) (ATally.loS_zero D)
    (ATally.loS_add D), cast_foldr_add (ATally.hiS D) (ATally.hiS_zero D) (ATally.hiS_add D)]
  simp only [← List.sum_map_mul_right]
  exact ⟨List.sum_le_sum fun c _ => (hX c).1, List.sum_le_sum fun c _ => (hX c).2⟩

theorem boundsA_text {D : Nat} {pot : PState → Nat}
    (hpot : ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      tailOf Halts p * D ≤ weight p * pot s)
    {p : Word} {s : PState} (hp : parse p = some ⟨s, 0, 0⟩) (hm : ∀ bits, s.mode ≠ .data bits)
    (b x y : Nat) : (⟨0, 0, 2 ^ b * pot s, 0, 0, x, y⟩ : ATally).BoundsA D p (p.length + b) :=
  boundsA_leaf (lo := 0) (hi := pot s) (by simp) (by rw [mul_comm (pot s : ℝ≥0∞)]; exact hpot p s hp hm)
    (by simp [ATally.loS]) (by simp [ATally.hiS])

theorem exploreTA_sound {dead : DeadCheck} (hdead : dead.Sound) {D : Nat} {ch : LeafCharge}
    (hch : ch.Sound D) (fuel : Nat) {pot : PState → Nat}
    (hpot : ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      tailOf Halts p * D ≤ weight p * pot s) (E Ed : Nat) :
    ∀ (b : Nat) (s : PState) (p : Word),
    parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      (exploreTA dead ch fuel pot E Ed b s).BoundsA D p (p.length + b)
  | b + 4, s, p, hp, hm => by
    rw [exploreTA]
    split
    · refine ATally.BoundsA.node (boundsA_codes hp hm _ fun c => ?_) _ _
      have hpc : parse (p ++ c.toBits) = (feed s c).map (⟨·, 0, 0⟩) := by
        rw [parse_append, hp, Option.bind_some, parse_toBits hm]
      have hl : p.length + (b + 4) = (p ++ c.toBits).length + b := by
        simp [toBits_length]; omega
      rw [hl]
      cases hf : feed s c with
      | none =>
        rw [hf] at hpc
        exact boundsA_dead (not_halts_of_parse_none hpc) rfl _
      | some s' =>
        rw [hf] at hpc
        simp only
        cases hfin : s'.finish with
        | some x =>
          obtain ⟨P, d⟩ := x
          exact exploreDA_sound hdead hch Ed P fuel b d fuel _ _ 1 0 _
            (by simp [decode, hpc, hfin]) fun _ => by rw [Program.start_append]
        | none =>
          refine exploreTA_sound hdead hch fuel hpot E Ed b s' _ (by simpa using hpc) ?_
          intro bits h
          simp [PState.finish, h] at hfin
    · exact boundsA_text hpot hp hm _ _ _
  | 0, s, p, hp, hm | 1, s, p, hp, hm | 2, s, p, hp, hm | 3, s, p, hp, hm => by
    simp only [exploreTA]
    exact boundsA_text hpot hp hm _ _ _

/-! ## Bounds on `Ω_U2` -/

theorem omega2_bounds_of_boundsA {D : Nat} (hD : 0 < D) {t : ATally} {n : Nat}
    (hs : t.BoundsA D [] n) :
    (t.lo D : ℝ≥0∞) / 2 ^ n ≤ Ω_U2 ∧ Ω_U2 ≤ (t.hi D : ℝ≥0∞) / 2 ^ n := by
  simp only [Ω_U2, div_eq_mul_inv, ENNReal.inv_pow]
  have hD0 : (D : ℝ≥0∞) ≠ 0 := by exact_mod_cast hD.ne'
  have hDt : (D : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hlo : D * t.lo D ≤ t.loS D := by
    have := Nat.div_mul_le_self t.dlo D
    simp only [ATally.lo, ATally.loS, Nat.mul_add]
    rw [Nat.mul_comm D (t.dlo / D)]
    omega
  have hhi : t.hiS D ≤ D * t.hi D := by
    have h1 := Nat.div_add_mod (t.text + t.dhi + D - 1) D
    have h2 := Nat.mod_lt (t.text + t.dhi + D - 1) hD
    simp only [ATally.hi, ATally.hiS, Nat.mul_add]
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

theorem u2Pot_sound : ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
    tailOf Halts p * potD ≤ weight p * u2Pot s :=
  fun _ _ hp hm => tailOf_le_pot (mkPotTable potRounds) hp hm

theorem u2Dead_sound : u2Dead.Sound := deadFrom_check_sound

/-- **Adaptive bounds on `Ω_U2`** for any sound leaf charge in units of `1 / potD`. -/
theorem omega2_bounds_adaptive_with {ch : LeafCharge} (hch : ch.Sound potD) (fuel R E Ed : Nat) :
    let t := u2TallyAWith ch fuel R E Ed
    (t.lo potD : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (t.hi potD : ℝ≥0∞) / 2 ^ R := by
  have hs := exploreTA_sound u2Dead_sound hch fuel u2Pot_sound E Ed R PState.init [] rfl
    (by intro bits h; cases h)
  simp only [List.length_nil, zero_add] at hs
  exact omega2_bounds_of_boundsA (by simp [potD]) hs

/-- **Adaptive bounds on `Ω_U2`**: `lo / 2^R ≤ Ω_U2 ≤ hi / 2^R` from `u2BoundsA fuel R E Ed`,
for any thresholds. -/
theorem omega2_bounds_adaptive (fuel R E Ed lo hi : Nat) (h : u2BoundsA fuel R E Ed = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R := by
  simp only [u2BoundsA, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact omega2_bounds_adaptive_with (chargeFull_sound potD) fuel R E Ed

/-! ## Jobs -/

theorem sumTA_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → ATally) :
    sumTA ((l.flatMap g).map f) = l.foldr (init := 0) fun c acc => sumTA ((g c).map f) + acc := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.flatMap_cons, List.map_append, sumTA_append, ih]; rfl

/-- The adaptive values of the jobs of any frontier bound the mass below its root. -/
theorem frontier_boundsA {ch : LeafCharge} (hch : ch.Sound potD) (fuel E Ed : Nat)
    (splits : List (List Nat)) :
    ∀ (b : Nat) (path : List Nat) (s : PState) (p : Word),
    parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      (sumTA ((frontier splits path b s).map (u2JobValA ch fuel E Ed))).BoundsA potD p
        (p.length + b)
  | b + 4, path, s, p, hp, hm => by
    have hs : s.finish = none := by
      unfold PState.finish
      split
      · next bits h => exact absurd h (hm bits)
      · rfl
    rw [frontier]
    split
    · rw [sumTA_flatMap]
      refine boundsA_codes hp hm _ fun c => ?_
      have hpc : parse (p ++ c.toBits) = (feed s c).map (⟨·, 0, 0⟩) := by
        rw [parse_append, hp, Option.bind_some, parse_toBits hm]
      have hl : p.length + (b + 4) = (p ++ c.toBits).length + b := by
        simp [toBits_length]; omega
      rw [hl]
      cases hf : feed s c with
      | none =>
        rw [hf] at hpc
        exact boundsA_dead (not_halts_of_parse_none hpc) rfl _
      | some s' =>
        rw [hf] at hpc
        simp only
        cases hfin : s'.finish with
        | some x =>
          obtain ⟨P, d⟩ := x
          show (u2JobValA ch fuel E Ed _ + 0).BoundsA _ _ _
          rw [ATally.add_zero]
          simp only [u2JobValA, hfin]
          exact exploreDA_sound u2Dead_sound hch Ed P fuel b d fuel _ _ 1 0 _
            (by simp [decode, hpc, hfin]) fun _ => by rw [Program.start_append]
        | none =>
          refine frontier_boundsA hch fuel E Ed splits b _ s' _ (by simpa using hpc) ?_
          intro bits h
          simp [PState.finish, h] at hfin
    · show (u2JobValA ch fuel E Ed _ + 0).BoundsA _ _ _
      rw [ATally.add_zero]
      simp only [u2JobValA, hs]
      exact exploreTA_sound u2Dead_sound hch fuel u2Pot_sound E Ed _ s p hp hm
  | 0, path, s, p, hp, hm | 1, path, s, p, hp, hm | 2, path, s, p, hp, hm
  | 3, path, s, p, hp, hm => by
    have hs : s.finish = none := by
      unfold PState.finish
      split
      · next bits h => exact absurd h (hm bits)
      · rfl
    simp only [frontier]
    show (u2JobValA ch fuel E Ed _ + 0).BoundsA _ _ _
    rw [ATally.add_zero]
    simp only [u2JobValA, hs]
    exact exploreTA_sound u2Dead_sound hch fuel u2Pot_sound E Ed _ s p hp hm

/-- **Adaptive bounds on `Ω_U2` from the jobs** of any frontier, as in `omega2_bounds_adaptive`. -/
theorem omega2_bounds_jobsA {ch : LeafCharge} (hch : ch.Sound potD) {fuel E Ed R : Nat}
    {splits : List (List Nat)} {t : ATally} {lo hi : Nat}
    (h : u2JobsFromA ch fuel E Ed R splits 0 = t) (hlo : t.lo potD = lo) (hhi : t.hi potD = hi) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R := by
  have hs := frontier_boundsA hch fuel E Ed splits R [] PState.init [] rfl
    (by intro bits h; cases h)
  simp only [List.length_nil, zero_add] at hs
  rw [u2JobsFromA, List.drop_zero, ← u2Jobs, h] at *
  subst hlo hhi
  exact omega2_bounds_of_boundsA (by simp [potD]) hs

/-! ## Thresholds `0` -/

/-- `t` is a tally of `exploreTP` with its data at full weight, `D` per unit. -/
def ATally.Agrees (D : Nat) (t : ATally) (u : Tally) : Prop :=
  t.halt = u.halt ∧ t.undec = u.undec ∧ t.text = u.text ∧ t.dlo = 0 ∧ t.dhi = D * u.data

theorem ATally.Agrees.add {D : Nat} {a b : ATally} {u v : Tally} (ha : a.Agrees D u)
    (hb : b.Agrees D v) : (a + b).Agrees D (u + v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  obtain ⟨g1, g2, g3, g4, g5⟩ := hb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show a.halt + b.halt = u.halt + v.halt; omega
  · show a.undec + b.undec = u.undec + v.undec; omega
  · show a.text + b.text = u.text + v.text; omega
  · show a.dlo + b.dlo = 0; omega
  · show a.dhi + b.dhi = D * (u.data + v.data); rw [h5, g5, Nat.mul_add]

theorem ATally.Agrees.node {D : Nat} {a : ATally} {u : Tally} (ha : a.Agrees D u) (x y : Nat) :
    (⟨0, 0, 0, 0, 0, x, y⟩ + a : ATally).Agrees D u := by
  have := ATally.Agrees.add (D := D) (u := 0) (a := ⟨0, 0, 0, 0, 0, x, y⟩)
    ⟨rfl, rfl, rfl, rfl, (Nat.mul_zero D).symm⟩ ha
  rwa [Tally.zero_add] at this

theorem exploreDA_zero (dead : DeadCheck) {D : Nat} (hD : 0 < D) (P : Program) :
    ∀ b n sp c pow lam, (exploreDA dead (chargeFull D) 0 P b n sp c pow lam).Agrees D
      (exploreDR dead P b n sp c pow lam)
  | b, n, sp, c, pow, lam => by
    rw [exploreDA, exploreDR]
    cases brentS P n sp c pow lam with
    | halt => exact ⟨rfl, rfl, rfl, rfl, by simp⟩
    | fatal => exact ⟨rfl, rfl, rfl, rfl, (Nat.mul_zero D).symm⟩
    | loops => exact ⟨rfl, rfl, rfl, rfl, (Nat.mul_zero D).symm⟩
    | undecided c' =>
      simp only
      split
      · exact ⟨rfl, rfl, rfl, rfl, (Nat.mul_zero D).symm⟩
      · exact ⟨rfl, rfl, rfl, rfl, by simp⟩
    | eof m sp' c' pow' lam' =>
      simp only
      split
      · exact ⟨rfl, rfl, rfl, rfl, (Nat.mul_zero D).symm⟩
      match b with
      | 0 => exact ⟨rfl, rfl, rfl, rfl, by simp [chargeFull]⟩
      | b + 1 =>
        simp only [chargeFull, Nat.sub_zero, Nat.zero_le, and_true, hD, ↓reduceIte]
        exact ((exploreDA_zero dead hD P b _ _ _ _ _).add
          (exploreDA_zero dead hD P b _ _ _ _ _)).node _ _

theorem exploreTA_zero (dead : DeadCheck) {D : Nat} (hD : 0 < D) (fuel : Nat)
    (pot : PState → Nat) : ∀ b s,
    (exploreTA dead (chargeFull D) fuel pot 0 0 b s).Agrees D (exploreTP dead fuel pot 0 b s)
  | b + 4, s => by
    rw [exploreTA, exploreTP]
    simp only [Nat.zero_le, ↓reduceIte]
    refine ATally.Agrees.node ?_ _ _
    induction (List.finRange 16) with
    | nil => exact ⟨rfl, rfl, rfl, rfl, (Nat.mul_zero D).symm⟩
    | cons c l ih =>
      simp only [List.foldr_cons]
      refine ATally.Agrees.add ?_ ih
      cases feed s c with
      | none => exact ⟨rfl, rfl, rfl, rfl, (Nat.mul_zero D).symm⟩
      | some s' =>
        simp only
        cases s'.finish with
        | some x => exact exploreDA_zero dead hD _ _ _ _ _ _ _
        | none => exact exploreTA_zero dead hD fuel pot b s'
  | 0, s | 1, s | 2, s | 3, s => by
    simp only [exploreTA, exploreTP]
    exact ⟨rfl, rfl, rfl, rfl, (Nat.mul_zero D).symm⟩

/-- With both thresholds `0`, the adaptive bounds are those of `u2BoundsPotK` without a data
margin. -/
theorem u2BoundsA_zero (fuel R : Nat) : u2BoundsA fuel R 0 0 = u2BoundsPotK fuel R 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    exploreTA_zero u2Dead (D := potD) (by simp [potD]) fuel u2Pot R PState.init
  simp only [u2BoundsA, u2TallyA, u2TallyAWith, u2BoundsPotK, u2BoundsPotWith, u2TallyPotWith,
    ATally.lo, ATally.hi, Tally.hiPot, Prod.mk.injEq]
  rw [show (fun P pc regs => deadFrom P deadCap deadBudget pc regs) = u2Dead from rfl,
    show (mkPotTable potRounds).potIf (mkPotTable potRounds).ok = u2Pot from rfl]
  have hD : 0 < potD := by simp [potD]
  refine ⟨by rw [h1, h4]; simp, ?_⟩
  rw [h1, h2, h3, h5, show (exploreTP u2Dead fuel u2Pot 0 R PState.init).text + potD *
      (exploreTP u2Dead fuel u2Pot 0 R PState.init).data + potD - 1 =
      ((exploreTP u2Dead fuel u2Pot 0 R PState.init).text + potD - 1) +
      (exploreTP u2Dead fuel u2Pot 0 R PState.init).data * potD by
    rw [Nat.mul_comm]; omega, Nat.add_mul_div_right _ _ hD]
  omega

end Chaitin.U2
