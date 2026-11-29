import Chaitin.U2.Best
import Chaitin.U2.TextDeadSound
import Chaitin.U2.LowPotSound

/-!
# Soundness of the combined explorer

A node of the combined explorer may stop early: its leaf charge bounds the mass below it. For
open text that is the potential bound (`u2Pot_sound`) and the lower potential; for a run that
reads past its data it is a bound on the halting mass `hmass` (`Chaitin.U2.HaltMass`).
`Tally.Bounds` (`Chaitin.U2.Bounds`) says what a tally bounds below a prefix, with the lemmas
that build it from the leaves (`bounds_leaf`, `bounds_dead`) and the splits (`bounds_codes`,
`Tally.Bounds.add`); `omega2_bounds_of_tally` turns it into bounds on `Ω_U2`.

A `Charger` is sound (`Charger.Sound`) when some invariant on its states holds for every state it
builds, is kept by every charge, and makes every bound it gives on the halting mass `hmass`
hold; for `chargerTable` the invariant is `BTable.Sound`.

The text walk's soundness is `walkText_bounds` (`Chaitin.U2.Bounds`), here with the data nodes
and the open text leaves (`exploreTextWith_sound`), and, for the jobs, with the job values
(`frontier_bounds`).

* `omega2_bounds_with`: bounds on `Ω_U2` for any sound text check, sound charger,
  potential that bounds open text from above (`PotUpper`) and lower potential that bounds it from
  below (`PotLower`);
* `omega2_bounds` for `u2Bounds` (with `potLo`, by `tailOf_ge_potLo`, and `qOf` cached:
  `exploreTextQ_sound`), and `omega2_bounds_jobs` for its jobs.
-/

open scoped ENNReal

namespace Chaitin.U2

/-! ## Potentials, and the default dead check -/

/-- `pot` bounds the mass below open text from above, in units of `1 / D` of its weight. -/
def PotUpper (D : Nat) (pot : PState → Nat) : Prop :=
  ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
    tailOf Halts p * D ≤ weight p * pot s

/-- `potL` bounds the mass below open text from below, in units of `1 / D` of its weight. -/
def PotLower (D : Nat) (potL : PState → Nat) : Prop :=
  ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
    weight p * potL s ≤ tailOf Halts p * D

theorem u2Pot_sound : PotUpper potD u2Pot :=
  fun _ _ hp hm => tailOf_le_pot (mkPotTable potRounds) hp hm

theorem potLoWith_sound (prm : DBParams) : PotLower potD (potLoWith slTable prm) :=
  fun _ _ hp hm => tailOf_ge_potLo hp hm

theorem u2Dead_sound : u2Dead.Sound := deadFrom_check_sound

/-! ## Chargers -/

/-- The invariant `Good` on the states holds for every state built, is kept by every charge,
and makes every bound given hold, at every configuration with all data read. -/
def Charger.SoundWith {α : Type} (D : Nat) (ch : Charger α) (Good : Program → α → Prop) : Prop :=
  (∀ P c, Good P (ch.build P c)) ∧
    ∀ P x c, Good P x → Good P (ch.charge P x c).1 ∧
      ∀ d j lo hi, run P j (P.start d) = .next c → c.input = [] →
        (ch.charge P x c).2 = some (lo, hi) →
          (lo : ℝ≥0∞) ≤ D * hmass P c ∧ (D : ℝ≥0∞) * hmass P c ≤ hi

/-- Some invariant on the states makes `ch` sound (`Charger.SoundWith`). -/
def Charger.Sound {α : Type} (D : Nat) (ch : Charger α) : Prop :=
  ∃ Good : Program → α → Prop, ch.SoundWith D Good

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

/-- A data leaf charged `(lo, hi)` at a configuration `c` of the run with all its data read. -/
theorem bounds_charge {D : Nat} {p : Word} {P : Program} {d : List Bool}
    (hd : decode p = some (P, d)) {c : Config} {j : Nat} (hj : run P j (P.start d) = .next c)
    (hin : c.input = []) {lo hi : Nat} (hl : (lo : ℝ≥0∞) ≤ D * hmass P c)
    (hh : (D : ℝ≥0∞) * hmass P c ≤ hi) (b : Nat) {t : Tally} (htl : t.loS D ≤ 2 ^ b * lo)
    (hth : 2 ^ b * hi ≤ t.hiS D) : t.Bounds D p (p.length + b) := by
  refine bounds_leaf (lo := lo) (hi := hi) ?_ ?_ (by exact_mod_cast htl) (by exact_mod_cast hth)
  · rw [tailOf_eq_hmass hd hj hin]
    calc (lo : ℝ≥0∞) * weight p = weight p * lo := mul_comm _ _
      _ ≤ weight p * (D * hmass P c) := by gcongr
      _ = _ := by ring
  · rw [tailOf_eq_hmass hd hj hin]
    calc weight p * hmass P c * D = weight p * (D * hmass P c) := by ring
      _ ≤ weight p * hi := by gcongr
      _ = _ := mul_comm _ _

theorem exploreData_sound {α : Type} {dead : DeadCheck} (hdead : dead.Sound) {D : Nat}
    {ch : Charger α} {Good : Program → α → Prop} (hch : ch.SoundWith D Good)
    (Ed : Nat) (P : Program) (fuel : Nat) :
    ∀ (b : Nat) (d : List Bool) (x : Option α) (n : Nat) (sp c : Config) (pow lam : Nat)
      (p : Word), decode p = some (P, d) → (∀ y, x = some y → Good P y) →
    RunAt P fuel d n sp c pow lam →
    (exploreData dead D ch Ed P x b n sp c pow lam).Bounds D p (p.length + b)
  | b, d, x, n, sp, c, pow, lam, p, hd, hx, hI => by
    have ho := hI.outcome
    have hst : ∀ c', Good P (ch.state P x c') := by
      intro c'
      cases x with
      | some y => exact hx y rfl
      | none => exact hch.1 P c'
    rw [exploreData]
    refine Tally.Bounds.node rfl rfl ?_
    cases hb : brentS P n sp c pow lam with
    | halt =>
      rw [hb] at ho
      exact bounds_halts (halts_of_outcome_halt hd ho) b
        (by simp [Tally.loS, Tally.ofHalt, mul_comm]) (by simp [Tally.hiS, Tally.ofHalt, mul_comm])
    | fatal =>
      rw [hb] at ho
      exact bounds_dead (dead_of_outcome_fatal hd ho) rfl _
    | loops =>
      rw [hb] at ho
      exact bounds_dead (dead_of_outcome_loops hd ho) rfl _
    | undecided c' =>
      rw [hb] at ho
      have hh := outcome_holds P fuel d
      rw [ho] at hh
      obtain ⟨j, hj⟩ := hh
      have full := bounds_open (D := D) (t := .ofUndec (2 ^ b)) p b rfl
        (by simp [Tally.hiS, Tally.ofUndec, mul_comm])
      simp only
      split
      · next h => exact bounds_dead (dead_of_outcome_undecided hd ho (hdead _ _ _ h)) rfl _
      split
      · next hin =>
        have hin' : c'.input = [] := List.isEmpty_iff.mp hin
        split
        · next q hq =>
          obtain ⟨lo, hi⟩ := q
          obtain ⟨h1, h2⟩ := ((hch.2 P _ c' (hst c')).2 d j lo hi hj hin' hq)
          exact bounds_charge hd hj hin' h1 h2 b (by simp [Tally.loS, Tally.ofData])
            (by simp [Tally.hiS, Tally.ofData])
        · exact full
      · exact full
    | eof m sp' c' pow' lam' =>
      rw [hb] at ho
      simp only [Stop.toOutcome] at ho
      simp only
      split
      · next h => exact bounds_dead (dead_of_outcome_eof hd ho (hdead _ _ _ h)) rfl _
      have hh := outcome_holds P fuel d
      rw [ho] at hh
      obtain ⟨j, hj, hs⟩ := hh
      have hin := step_eof_input hs
      obtain ⟨hgood, hbd⟩ := hch.2 P _ c' (hst c')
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
        exact bounds_charge hd hj hin hq.1 hq.2 0 (by simp [Tally.loS, Tally.ofData])
          (by simp [Tally.hiS, Tally.ofData])
      | b + 1 =>
        simp only
        split
        · have hx' : ∀ z : Bool,
              (exploreData dead D ch Ed P (some r.1) b m (sp'.push z) (c'.push z) pow' lam').Bounds
                D (p ++ [z]) (p.length + (b + 1)) := fun z => by
            have := exploreData_sound hdead hch Ed P fuel b (d ++ [z]) (some r.1) m (sp'.push z)
              (c'.push z) pow' lam' (p ++ [z]) (decode_append hd _)
              (fun y hy => by cases hy; exact hgood) (hI.push hb z)
            simpa [show p.length + 1 + b = p.length + (b + 1) by omega] using this
          refine Tally.Bounds.add (hx' false) (hx' true) ?_
          rw [tailOf_eq, ite_eq_right (not_halts_of_outcome_eof hd ho), zero_add]
        · exact bounds_charge hd hj hin hq.1 hq.2 (b + 1) (by simp [Tally.loS, Tally.ofData])
            (by simp [Tally.hiS, Tally.ofData])

theorem exploreDataS_sound {α : Type} {dead : DeadCheck} (hdead : dead.Sound) {D : Nat}
    {ch : Charger α} (hch : ch.Sound D) (Ed : Nat) (P : Program) (fuel b : Nat) (d : List Bool)
    (p : Word) (hd : decode p = some (P, d)) :
    (exploreDataS dead D ch Ed P fuel b d).Bounds D p (p.length + b) := by
  obtain ⟨Good, hc⟩ := hch
  exact exploreData_sound hdead hc Ed P fuel b d Option.none fuel _ _ 1 0 p hd
    (fun _ h => by cases h) (RunAt.start P fuel d)

/-! ## Text nodes -/

/-- An open text leaf charged `pot s` from above and `potL s` from below. -/
theorem bounds_textL {D : Nat} {pot potL : PState → Nat} (hpot : PotUpper D pot)
    (hlo : PotLower D potL) {p : Word} {s : PState} (hp : parse p = some ⟨s, 0, 0⟩)
    (hm : ∀ bits, s.mode ≠ .data bits) (b : Nat) :
    (Tally.tnode + .ofText (2 ^ b * pot s) (2 ^ b * potL s)).Bounds D p (p.length + b) :=
  Tally.Bounds.node rfl rfl <| bounds_leaf (lo := potL s) (hi := pot s)
    (by rw [mul_comm (potL s : ℝ≥0∞)]; exact hlo p s hp hm)
    (by rw [mul_comm (pot s : ℝ≥0∞)]; exact hpot p s hp hm) (by simp [Tally.loS, Tally.ofText])
    (by simp [Tally.hiS, Tally.ofText])

/-- The combined walk with a state carried down: sound when the state keeps an invariant under
which its lower potential is `potL'`. -/
theorem exploreTextWith_sound {α β : Type} {dead : DeadCheck} (hdead : dead.Sound)
    {chk : TextCheck} (hchk : chk.Sound) {D : Nat} {ch : Charger α} (hch : ch.Sound D)
    (fuel : Nat) {pot : PState → Nat} (hpot : PotUpper D pot) {potL : β → PState → Nat}
    {potL' : PState → Nat} (hlo : PotLower D potL') {next : β → PState → β}
    (Inv : β → PState → Prop)
    (hnext : ∀ x s c s', Inv x s → feed s c = some s' → Inv (next x s') s')
    (hL : ∀ x s, Inv x s → potL x s = potL' s) (E Ed : Nat) (b : Nat) (x : β) (s : PState)
    (p : Word) (hx : Inv x s) (hp : parse p = some ⟨s, 0, 0⟩)
    (hm : ∀ bits, s.mode ≠ .data bits) :
    (exploreTextWith dead chk D ch fuel pot potL next E Ed b x s).Bounds D p (p.length + b) :=
  walkText_bounds id rfl (fun _ _ => rfl) ⟨rfl, rfl⟩ hchk Inv hnext
    (fun b x s p hx hp hm => by rw [id, hL x s hx]; exact bounds_textL hpot hlo hp hm b)
    (fun b _ _ _ P d _ _ _ hd => exploreDataS_sound hdead hch Ed P fuel b d _ hd) b x s p hx hp hm

theorem exploreText_sound {α : Type} {dead : DeadCheck} (hdead : dead.Sound) {chk : TextCheck}
    (hchk : chk.Sound) {D : Nat} {ch : Charger α} (hch : ch.Sound D) (fuel : Nat)
    {pot potL : PState → Nat} (hpot : PotUpper D pot) (hlo : PotLower D potL) (E Ed : Nat)
    (b : Nat) (s : PState) (p : Word) (hp : parse p = some ⟨s, 0, 0⟩)
    (hm : ∀ bits, s.mode ≠ .data bits) :
    (exploreText dead chk D ch fuel pot potL E Ed b s).Bounds D p (p.length + b) :=
  exploreTextWith_sound hdead hchk hch fuel hpot hlo (fun _ _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ => rfl) E Ed b () s p trivial hp hm

/-- The cached explorer, with the cache `qc` of `qOf` at `s`: its lower potential is
`potLoWith F prm`. -/
theorem exploreTextQ_sound {α : Type} {dead : DeadCheck} (hdead : dead.Sound) {chk : TextCheck}
    (hchk : chk.Sound) {D : Nat} {ch : Charger α} (hch : ch.Sound D) (fuel : Nat)
    {pot : PState → Nat} (hpot : PotUpper D pot) {F : Array Nat} {prm : DBParams}
    (hlo : PotLower D (potLoWith F prm)) (E Ed : Nat) (b : Nat) (qc : List Instr × Nat)
    (s : PState) (p : Word) (hq : qc = (s.done, qOf prm s.done))
    (hp : parse p = some ⟨s, 0, 0⟩) (hm : ∀ bits, s.mode ≠ .data bits) :
    (exploreTextQ dead chk D ch fuel pot F prm E Ed b qc s).Bounds D p (p.length + b) := by
  refine exploreTextWith_sound hdead hchk hch fuel hpot hlo
    (fun qc s => qc = (s.done, qOf prm s.done)) (fun qc s _ s' hq _ => ?_)
    (fun qc s hq => by subst hq; rfl) E Ed b qc s p hq hp hm
  unfold qCache
  split
  · next h =>
    rw [hq] at h ⊢
    simp only at h
    rw [h]
  · rfl

/-! ## Bounds on `Ω_U2` -/

/-- **Bounds on `Ω_U2` from the combined explorer**, for any sound text check, any sound
charger in units of `1 / potD`, any potential that bounds the mass below open text from above
and any lower potential that bounds it from below. -/
theorem omega2_bounds_with {α : Type} {chk : TextCheck} (hchk : chk.Sound)
    {ch : Charger α} (hch : ch.Sound potD) {pot potL : PState → Nat} (hpot : PotUpper potD pot)
    (hlo : PotLower potD potL) (fuel R E Ed : Nat) :
    let t := u2TallyWith chk ch pot potL fuel R E Ed
    (t.lo potD : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (t.hi potD : ℝ≥0∞) / 2 ^ R := by
  have hs := exploreText_sound u2Dead_sound hchk hch fuel hpot hlo E Ed R PState.init [] rfl
    (by intro bits h; cases h)
  simp only [List.length_nil, zero_add] at hs
  exact omega2_bounds_of_tally (by simp [potD]) hs

/-- **Bounds on `Ω_U2` from the combined explorer** (`deadFrom`, `textCheck`, `dataBound` with
one table per program, `u2Pot`, `potLo`): `lo / 2^R ≤ Ω_U2 ≤ hi / 2^R` for any thresholds. -/
theorem omega2_bounds (fuel R E Ed lo hi : Nat) (h : u2Bounds fuel R E Ed = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R := by
  simp only [u2Bounds, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hs := exploreTextQ_sound u2Dead_sound textCheck_sound u2Charger_sound fuel u2Pot_sound
    (potLoWith_sound dbDefault) E Ed R _ PState.init [] rfl rfl (by intro bits h; cases h)
  simp only [List.length_nil, zero_add] at hs
  exact omega2_bounds_of_tally (by simp [potD]) hs

/-! ## Jobs -/

/-- The job value of the combined explorer bounds the mass below the job. -/
theorem jobVal_sound {α : Type} {chk : TextCheck} (hchk : chk.Sound) {ch : Charger α}
    (hch : ch.Sound potD) {pot potL : PState → Nat} (hpot : PotUpper potD pot)
    (hlo : PotLower potD potL) (fuel E Ed : Nat) (path : List Nat) (b : Nat) (s : PState)
    (p : Word) (hp : parse p = some ⟨s, 0, 0⟩) :
    (jobVal chk ch pot potL fuel E Ed (path, b, s)).Bounds potD p (p.length + b) := by
  unfold jobVal
  split
  · next P d hfin =>
    exact exploreDataS_sound u2Dead_sound hch Ed P fuel b d _ (by simp [decode, hp, hfin])
  · next hfin =>
    split
    · next hk => exact bounds_dead (hchk _ _ hp hk) rfl _
    · exact exploreText_sound u2Dead_sound hchk hch fuel hpot hlo E Ed _ s p hp
        (PState.finish_eq_none_iff.mp hfin)

theorem jobValQ_sound {α : Type} {chk : TextCheck} (hchk : chk.Sound) {ch : Charger α}
    (hch : ch.Sound potD) {pot : PState → Nat} (hpot : PotUpper potD pot) {F : Array Nat}
    {prm : DBParams} (hlo : PotLower potD (potLoWith F prm)) (fuel E Ed : Nat) (path : List Nat)
    (b : Nat) (s : PState) (p : Word) (hp : parse p = some ⟨s, 0, 0⟩) :
    (jobValQ chk ch pot F prm fuel E Ed (path, b, s)).Bounds potD p (p.length + b) := by
  unfold jobValQ
  split
  · next P d hfin =>
    exact exploreDataS_sound u2Dead_sound hch Ed P fuel b d _ (by simp [decode, hp, hfin])
  · next hfin =>
    split
    · next hk => exact bounds_dead (hchk _ _ hp hk) rfl _
    · exact exploreTextQ_sound u2Dead_sound hchk hch fuel hpot hlo E Ed _ _ s p rfl hp
        (PState.finish_eq_none_iff.mp hfin)

/-- The values `f` of the jobs of any frontier bound the mass below its root, if each bounds the
mass below its job. -/
theorem frontier_bounds {D : Nat} {chk : TextCheck} (hchk : chk.Sound) {f : Job → Tally}
    (hf : ∀ path b s p, parse p = some ⟨s, 0, 0⟩ → (f (path, b, s)).Bounds D p (p.length + b))
    (splits : List (List Nat)) (b : Nat) (path : List Nat) (s : PState) (p : Word)
    (hp : parse p = some ⟨s, 0, 0⟩) (hm : ∀ bits, s.mode ≠ .data bits) :
    ((frontier chk splits path b s).map f).sum.Bounds D p (p.length + b) := by
  have h1 : ∀ j, ([j].map f).sum = f j + 0 := fun _ => rfl
  rw [frontier_eq_walkText]
  refine walkText_bounds (β := List Nat) (M := List Job) (fun l => (l.map f).sum) rfl
    (fun a b => by simp only [List.map_append, List.sum_append])
    ⟨Tally.loS_zero D, Tally.hiS_zero D⟩
    hchk (fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun b path s p _ hp _ => ?_)
    (fun b path c s' _ _ p _ hp _ => ?_) b path s p trivial hp hm
  · rw [h1, Tally.add_zero]
    exact hf path b s p hp
  · rw [h1, Tally.add_zero]
    exact hf _ b s' p hp

/-- **Bounds on `Ω_U2` from the combined values of the jobs** of any frontier, as in
`omega2_bounds`. -/
theorem omega2_bounds_jobs {fuel E Ed R : Nat} {splits : List (List Nat)} {t : Weights}
    {lo hi : Nat} (h : u2JobsFrom fuel E Ed R splits 0 = t) (hlo : t.lo potD = lo)
    (hhi : t.hi potD = hi) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R := by
  have hs := frontier_bounds textCheck_sound
    (jobValQ_sound textCheck_sound u2Charger_sound u2Pot_sound (potLoWith_sound dbDefault) fuel E
      Ed) splits R [] PState.init [] rfl (by intro bits h; cases h)
  simp only [List.length_nil, zero_add] at hs
  rw [u2JobsFrom, List.drop_zero] at h
  subst h hlo hhi
  exact omega2_bounds_of_tally (by simp [potD]) hs

end Chaitin.U2
