import Chaitin.U2.Best
import Chaitin.U2.DataBoundSound
import Chaitin.U2.TextDeadSound
import Chaitin.U2.LowPotSound

/-!
# Soundness of the combined explorer

A node of the combined explorer may stop early: its leaf charge bounds the mass below it. For
open text that is the potential bound (`u2Pot_sound`) and the lower potential; for a run that
reads past its data it is a bound on the halting mass `hmass` (`Chaitin.U2.HaltMass`).
`ATally.BoundsA` says what a tally bounds below a prefix, with the lemmas that build it from the
leaves (`boundsA_leaf`, `boundsA_dead`) and the splits (`boundsA_codes`, `ATally.BoundsA.add`);
`omega2_bounds_of_boundsA` turns it into bounds on `Ω_U2`.

A `Charger` is sound (`Charger.Sound`) when some invariant on its states holds for every state it
builds, is kept by every charge, and makes every bound it gives on the halting mass `hmass`
hold; for `chargerTable` the invariant is `BTable.Sound`.

* `omega2_bounds_best_with`: bounds on `Ω_U2` for any sound text check, sound charger,
  potential that bounds open text from above and lower potential that bounds it from below;
* `omega2_bounds_best` for `u2BoundsBest` (with `potLo`, by `tailOf_ge_potLo` and
  `exploreTextQ_eq`), and `omega2_bounds_jobsBest` for its jobs.
-/

open scoped ENNReal

namespace Chaitin.U2

/-! ## Bounds from a tally -/

/-- The lower bound, in units of `2^{-n} / D`. -/
def ATally.loS (D : Nat) (t : ATally) : Nat := D * t.halt + t.dlo

/-- The upper bound, in units of `2^{-n} / D`. -/
def ATally.hiS (D : Nat) (t : ATally) : Nat := D * (t.halt + t.undec) + t.text + t.dhi

/-- The bounds a tally gives on the mass below `p`, in units of `2^{-n} / D`. -/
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

/-! ## Jobs -/

theorem sumTA_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → ATally) :
    sumTA ((l.flatMap g).map f) = l.foldr (init := 0) fun c acc => sumTA ((g c).map f) + acc := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.flatMap_cons, List.map_append, sumTA_append, ih]; rfl

/-! ## Chargers -/

/-- Some invariant `Good` on the states holds for every state built, is kept by every charge,
and makes every bound given hold, at every configuration with all data read. -/
def Charger.Sound {α : Type} (D : Nat) (ch : Charger α) : Prop :=
  ∃ Good : Program → α → Prop, (∀ P c, Good P (ch.build P c)) ∧
    ∀ P x c, Good P x → Good P (ch.charge P x c).1 ∧
      ∀ d j lo hi, run P j (P.start d) = .next c → c.input = [] →
        (ch.charge P x c).2 = some (lo, hi) →
          (lo : ℝ≥0∞) ≤ D * hmass P c ∧ (D : ℝ≥0∞) * hmass P c ≤ hi

theorem Charger.none_sound (D : Nat) : Charger.none.Sound D :=
  ⟨fun _ _ => True, fun _ _ => trivial, fun _ _ _ _ => ⟨trivial, fun _ _ _ _ _ _ h => by
    cases h⟩⟩

theorem chargerTable_sound (prm : DBParams) : (chargerTable prm).Sound potD := by
  refine ⟨fun P tb => tb.Sound P, fun P c => mkTable_sound P prm c.pc c.regs, ?_⟩
  intro P tb c htb
  simp only [chargerTable]
  split
  · next q hq =>
    refine ⟨htb, fun _ _ lo hi _ _ h => ?_⟩
    cases h
    exact htb c.pc c.regs lo hi hq
  · refine ⟨mkTable_sound P prm c.pc c.regs, fun _ _ lo hi _ _ h => ?_⟩
    exact mkTable_sound P prm c.pc c.regs c.pc c.regs lo hi h

theorem u2Charger_sound : u2Charger.Sound potD := chargerTable_sound dbDefault

/-! ## Data nodes -/

theorem exploreData_sound {α : Type} {dead : DeadCheck} (hdead : dead.Sound) {D : Nat}
    {ch : Charger α} {Good : Program → α → Prop} (hb0 : ∀ P c, Good P (ch.build P c))
    (hch : ∀ P x c, Good P x → Good P (ch.charge P x c).1 ∧
      ∀ d j lo hi, run P j (P.start d) = .next c → c.input = [] →
        (ch.charge P x c).2 = some (lo, hi) →
          (lo : ℝ≥0∞) ≤ D * hmass P c ∧ (D : ℝ≥0∞) * hmass P c ≤ hi)
    (Ed : Nat) (P : Program) (fuel : Nat) :
    ∀ (b : Nat) (d : List Bool) (x : Option α) (n : Nat) (sp c : Config) (pow lam : Nat)
      (p : Word), decode p = some (P, d) → (∀ y, x = some y → Good P y) →
    RunAt P fuel d n sp c pow lam →
    (exploreData dead D ch Ed P x b n sp c pow lam).BoundsA D p (p.length + b)
  | b, d, x, n, sp, c, pow, lam, p, hd, hx, hI => by
    have ho := hI.outcome
    have hst : ∀ c', Good P (ch.state P x c') := by
      intro c'
      cases x with
      | some y => exact hx y rfl
      | none => exact hb0 P c'
    -- A leaf charged `(lo, hi)` at a configuration `c'` with all data read.
    have leaf : ∀ (c' : Config) (j : Nat), run P j (P.start d) = .next c' → c'.input = [] →
        ∀ (lo hi : Nat), (lo : ℝ≥0∞) ≤ D * hmass P c' → (D : ℝ≥0∞) * hmass P c' ≤ hi →
        ∀ (b' : Nat) (t : ATally), (t.loS D : ℝ≥0∞) ≤ 2 ^ b' * lo →
          2 ^ b' * (hi : ℝ≥0∞) ≤ t.hiS D → t.BoundsA D p (p.length + b') := by
      intro c' j hj hin lo hi hl hh b' t htl hth
      refine boundsA_leaf (lo := lo) (hi := hi) ?_ ?_ htl hth
      · rw [tailOf_eq_hmass hd hj hin]
        calc (lo : ℝ≥0∞) * weight p = weight p * lo := mul_comm _ _
          _ ≤ weight p * (D * hmass P c') := by gcongr
          _ = _ := by ring
      · rw [tailOf_eq_hmass hd hj hin]
        calc weight p * hmass P c' * D = weight p * (D * hmass P c') := by ring
          _ ≤ weight p * hi := by gcongr
          _ = _ := mul_comm _ _
    rw [exploreData]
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
      have hh := outcome_holds P fuel d
      rw [ho] at hh
      obtain ⟨j, hj⟩ := hh
      have full : (⟨0, 2 ^ b, 0, 0, 0, 0, 1⟩ : ATally).BoundsA D p (p.length + b) := by
        refine boundsA_leaf (lo := 0) (hi := D) (by simp) ?_ (by simp [ATally.loS]) ?_
        · rw [mul_comm]; gcongr; exact tailOf_le_weight halts_prefixFree p
        · simp [ATally.hiS, mul_comm]
      simp only
      split
      · next h => exact boundsA_dead (dead_of_outcome_undecided hd ho (hdead _ _ _ h)) rfl _
      split
      · next hin =>
        have hin' : c'.input = [] := List.isEmpty_iff.mp hin
        split
        · next q hq =>
          obtain ⟨lo, hi⟩ := q
          obtain ⟨h1, h2⟩ := (hch P _ c' (hst c')).2 d j lo hi hj hin' hq
          exact leaf c' j hj hin' lo hi h1 h2 b _ (by simp [ATally.loS]) (by simp [ATally.hiS])
        · exact full
      · exact full
    | eof m sp' c' pow' lam' =>
      rw [hb] at ho
      simp only [Stop.toOutcome] at ho
      simp only
      split
      · next h => exact boundsA_dead (dead_of_outcome_eof hd ho (hdead _ _ _ h)) rfl _
      have hh := outcome_holds P fuel d
      rw [ho] at hh
      obtain ⟨j, hj, hs⟩ := hh
      have hin := step_eof_input hs
      obtain ⟨hgood, hbd⟩ := hch P _ c' (hst c')
      generalize ch.charge P (ch.state P x c') c' = r at hgood hbd ⊢
      have hq : ((r.2.getD (0, D)).1 : ℝ≥0∞) ≤ D * hmass P c' ∧
          (D : ℝ≥0∞) * hmass P c' ≤ (r.2.getD (0, D)).2 := by
        cases hr : r.2 with
        | some q =>
          obtain ⟨lo, hi⟩ := q
          exact hbd d j lo hi hj hin hr
        | none => exact ⟨by simp, mul_hmass_le_self _ P c'⟩
      generalize r.2.getD (0, D) = q at hq ⊢
      match b with
      | 0 =>
        exact leaf c' j hj hin q.1 q.2 hq.1 hq.2 0 _ (by simp [ATally.loS]) (by simp [ATally.hiS])
      | b + 1 =>
        simp only
        split
        · refine ATally.BoundsA.node ?_ _ _
          have hx' : ∀ z : Bool,
              (exploreData dead D ch Ed P (some r.1) b m (sp'.push z) (c'.push z) pow' lam').BoundsA
                D (p ++ [z]) (p.length + (b + 1)) := fun z => by
            have := exploreData_sound hdead hb0 hch Ed P fuel b (d ++ [z]) (some r.1) m (sp'.push z)
              (c'.push z) pow' lam' (p ++ [z]) (decode_append hd _)
              (fun y hy => by cases hy; exact hgood) (hI.push hb z)
            simpa [show p.length + 1 + b = p.length + (b + 1) by omega] using this
          refine ATally.BoundsA.add (hx' false) (hx' true) ?_
          rw [tailOf_eq, ite_eq_right (not_halts_of_outcome_eof hd ho), zero_add]
        · exact leaf c' j hj hin q.1 q.2 hq.1 hq.2 (b + 1) _ (by simp [ATally.loS])
            (by simp [ATally.hiS])

theorem exploreDataS_sound {α : Type} {dead : DeadCheck} (hdead : dead.Sound) {D : Nat}
    {ch : Charger α} (hch : ch.Sound D) (Ed : Nat) (P : Program) (fuel b : Nat) (d : List Bool)
    (p : Word) (hd : decode p = some (P, d)) :
    (exploreDataS dead D ch Ed P fuel b d).BoundsA D p (p.length + b) := by
  obtain ⟨Good, hb0, hc⟩ := hch
  exact exploreData_sound hdead hb0 hc Ed P fuel b d Option.none fuel _ _ 1 0 p hd
    (fun _ h => by cases h) (RunAt.start P fuel d)

/-! ## Text nodes -/

/-- An open text leaf charged `pot s` from above and `potL s` from below. -/
theorem boundsA_textL {D : Nat} {pot potL : PState → Nat}
    (hpot : ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      tailOf Halts p * D ≤ weight p * pot s)
    (hlo : ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      weight p * potL s ≤ tailOf Halts p * D)
    {p : Word} {s : PState} (hp : parse p = some ⟨s, 0, 0⟩) (hm : ∀ bits, s.mode ≠ .data bits)
    (b x y : Nat) :
    (⟨0, 0, 2 ^ b * pot s, 2 ^ b * potL s, 0, x, y⟩ : ATally).BoundsA D p (p.length + b) :=
  boundsA_leaf (lo := potL s) (hi := pot s) (by rw [mul_comm (potL s : ℝ≥0∞)]; exact hlo p s hp hm)
    (by rw [mul_comm (pot s : ℝ≥0∞)]; exact hpot p s hp hm) (by simp [ATally.loS])
    (by simp [ATally.hiS])

theorem exploreText_sound {α : Type} {dead : DeadCheck} (hdead : dead.Sound) {chk : TextCheck}
    (hchk : chk.Sound) {D : Nat} {ch : Charger α} (hch : ch.Sound D) (fuel : Nat)
    {pot potL : PState → Nat}
    (hpot : ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      tailOf Halts p * D ≤ weight p * pot s)
    (hlo : ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      weight p * potL s ≤ tailOf Halts p * D) (E Ed : Nat) :
    ∀ (b : Nat) (s : PState) (p : Word),
    parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      (exploreText dead chk D ch fuel pot potL E Ed b s).BoundsA D p (p.length + b)
  | b + 4, s, p, hp, hm => by
    rw [exploreText]
    split
    · refine ATally.BoundsA.node (boundsA_codes hp hm _ fun c => ?_) _ _
      have hpc := parse_append_code hp hm c
      rw [length_append_code p c b]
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
          exact exploreDataS_sound hdead hch Ed P fuel b d _ (by simp [decode, hpc, hfin])
        | none =>
          simp only
          have hpc' : parse (p ++ c.toBits) = some ⟨s', 0, 0⟩ := by simpa using hpc
          split
          · next hk => exact boundsA_dead (hchk _ _ hpc' hk) rfl _
          · exact exploreText_sound hdead hchk hch fuel hpot hlo E Ed b s' _ hpc'
              (PState.finish_eq_none_iff.mp hfin)
    · exact boundsA_textL hpot hlo hp hm _ _ _
  | 0, s, p, hp, hm | 1, s, p, hp, hm | 2, s, p, hp, hm | 3, s, p, hp, hm => by
    simp only [exploreText]
    exact boundsA_textL hpot hlo hp hm _ _ _

/-- The cached explorer is `exploreText` with `potLoWith F prm`. -/
theorem exploreTextQ_eq {α : Type} (dead : DeadCheck) (chk : TextCheck) (D : Nat) (ch : Charger α)
    (fuel : Nat) (pot : PState → Nat) (F : Array Nat) (prm : DBParams) (E Ed : Nat) :
    ∀ b (qc : List Instr × Nat) (s : PState), qc = (s.done, qOf prm s.done) →
      exploreTextQ dead chk D ch fuel pot F prm E Ed b qc s =
        exploreText dead chk D ch fuel pot (potLoWith F prm) E Ed b s
  | b + 4, qc, s, hq => by
    rw [exploreTextQ, exploreText]
    split
    · congr 1
      refine congrArg (fun f => List.foldr f 0 (List.finRange 16)) (funext fun c => funext fun acc => ?_)
      congr 1
      cases feed s c with
      | none => rfl
      | some s' =>
        simp only
        cases s'.finish with
        | some x => rfl
        | none =>
          simp only
          split
          · rfl
          · refine exploreTextQ_eq dead chk D ch fuel pot F prm E Ed b _ s' ?_
            unfold qCache
            split
            · next h =>
              rw [hq] at h ⊢
              simp only at h
              rw [h]
            · rfl
    · subst hq
      simp [potLoWith]
  | 0, qc, s, h | 1, qc, s, h | 2, qc, s, h | 3, qc, s, h => by
    subst h
    simp [exploreTextQ, exploreText, potLoWith]

theorem u2TallyBest_eq (fuel R E Ed : Nat) :
    u2TallyBest fuel R E Ed =
      u2TallyBestWith textCheck u2Charger u2Pot (potLoWith slTable dbDefault) fuel R E Ed :=
  exploreTextQ_eq _ _ _ _ _ _ _ _ _ _ R _ PState.init rfl

theorem jobValBestQ_eq {α : Type} (chk : TextCheck) (ch : Charger α) (pot : PState → Nat)
    (F : Array Nat) (prm : DBParams) (fuel E Ed : Nat) (j : Job) :
    jobValBestQ chk ch pot F prm fuel E Ed j = jobValBest chk ch pot (potLoWith F prm) fuel E Ed j := by
  unfold jobValBestQ jobValBest
  split
  · rfl
  · split
    · rfl
    · exact exploreTextQ_eq _ _ _ _ _ _ _ _ _ _ _ _ _ rfl

/-! ## Bounds on `Ω_U2` -/

/-- **Bounds on `Ω_U2` from the combined explorer**, for any sound text check, any sound
charger in units of `1 / potD`, any potential that bounds the mass below open text from above
and any lower potential that bounds it from below. -/
theorem omega2_bounds_best_with {α : Type} {chk : TextCheck} (hchk : chk.Sound)
    {ch : Charger α} (hch : ch.Sound potD) {pot potL : PState → Nat}
    (hpot : ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      tailOf Halts p * potD ≤ weight p * pot s)
    (hlo : ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      weight p * potL s ≤ tailOf Halts p * potD) (fuel R E Ed : Nat) :
    let t := u2TallyBestWith chk ch pot potL fuel R E Ed
    (t.lo potD : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (t.hi potD : ℝ≥0∞) / 2 ^ R := by
  have hs := exploreText_sound u2Dead_sound hchk hch fuel hpot hlo E Ed R PState.init [] rfl
    (by intro bits h; cases h)
  simp only [List.length_nil, zero_add] at hs
  exact omega2_bounds_of_boundsA (by simp [potD]) hs

/-- **Bounds on `Ω_U2` from the combined explorer** (`deadFrom`, `textCheck`, `dataBound` with
one table per program, `u2Pot`, `potLo`): `lo / 2^R ≤ Ω_U2 ≤ hi / 2^R` for any thresholds. -/
theorem omega2_bounds_best (fuel R E Ed lo hi : Nat) (h : u2BoundsBest fuel R E Ed = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R := by
  simp only [u2BoundsBest, u2TallyBest_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact omega2_bounds_best_with textCheck_sound u2Charger_sound u2Pot_sound
    (fun _ _ hp hm => tailOf_ge_potLo hp hm) fuel R E Ed

/-! ## Jobs -/

/-- The combined values of the jobs of any frontier bound the mass below its root. -/
theorem frontier_boundsBest {α : Type} {chk : TextCheck} (hchk : chk.Sound) {ch : Charger α}
    (hch : ch.Sound potD) {pot potL : PState → Nat}
    (hpot : ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      tailOf Halts p * potD ≤ weight p * pot s)
    (hlo : ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      weight p * potL s ≤ tailOf Halts p * potD) (fuel E Ed : Nat) (splits : List (List Nat)) :
    ∀ (b : Nat) (path : List Nat) (s : PState) (p : Word),
    parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      (sumTA ((frontier splits path b s).map (jobValBest chk ch pot potL fuel E Ed))).BoundsA potD p
        (p.length + b)
  | b + 4, path, s, p, hp, hm => by
    rw [frontier]
    split
    · rw [sumTA_flatMap]
      refine boundsA_codes hp hm _ fun c => ?_
      have hpc := parse_append_code hp hm c
      rw [length_append_code p c b]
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
          show (jobValBest chk ch pot potL fuel E Ed _ + 0).BoundsA _ _ _
          rw [ATally.add_zero]
          simp only [jobValBest, hfin]
          exact exploreDataS_sound u2Dead_sound hch Ed P fuel b d _ (by simp [decode, hpc, hfin])
        | none =>
          exact frontier_boundsBest hchk hch hpot hlo fuel E Ed splits b _ s' _ (by simpa using hpc)
            (PState.finish_eq_none_iff.mp hfin)
    · show (jobValBest chk ch pot potL fuel E Ed _ + 0).BoundsA _ _ _
      rw [ATally.add_zero]
      exact job path (b + 4) s p hp hm (PState.finish_eq_none_iff.mpr hm)
  | 0, path, s, p, hp, hm | 1, path, s, p, hp, hm | 2, path, s, p, hp, hm
  | 3, path, s, p, hp, hm => by
    simp only [frontier]
    show (jobValBest chk ch pot potL fuel E Ed _ + 0).BoundsA _ _ _
    rw [ATally.add_zero]
    exact job path _ s p hp hm (PState.finish_eq_none_iff.mpr hm)
where
  job (path : List Nat) (b : Nat) (s : PState) (p : Word) (hp : parse p = some ⟨s, 0, 0⟩)
      (hm : ∀ bits, s.mode ≠ .data bits) (hs : s.finish = none) :
      (jobValBest chk ch pot potL fuel E Ed (path, b, s)).BoundsA potD p (p.length + b) := by
    simp only [jobValBest, hs]
    split
    · next hk => exact boundsA_dead (hchk _ _ hp hk) rfl _
    · exact exploreText_sound u2Dead_sound hchk hch fuel hpot hlo E Ed _ s p hp hm

/-- **Bounds on `Ω_U2` from the combined values of the jobs** of any frontier, as in
`omega2_bounds_best`. -/
theorem omega2_bounds_jobsBest {fuel E Ed R : Nat} {splits : List (List Nat)} {t : ATally}
    {lo hi : Nat} (h : u2JobsFromBest fuel E Ed R splits 0 = t) (hlo : t.lo potD = lo)
    (hhi : t.hi potD = hi) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R := by
  have hs := frontier_boundsBest textCheck_sound u2Charger_sound u2Pot_sound
    (fun _ _ hp hm => tailOf_ge_potLo (prm := dbDefault) hp hm) fuel E Ed splits R []
    PState.init [] rfl (by intro bits h; cases h)
  simp only [List.length_nil, zero_add] at hs
  rw [u2JobsFromBest, List.drop_zero] at h
  have e : sumTA ((frontier splits [] R PState.init).map
      (jobValBest textCheck u2Charger u2Pot (potLoWith slTable dbDefault) fuel E Ed)) = t := by
    rw [← h]
    congr 1
    exact List.map_congr_left fun j _ => (jobValBestQ_eq _ _ _ _ _ _ _ _ j).symm
  rw [e] at hs
  subst hlo hhi
  exact omega2_bounds_of_boundsA (by simp [potD]) hs

end Chaitin.U2
