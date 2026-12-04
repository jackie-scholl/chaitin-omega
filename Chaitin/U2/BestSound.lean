module

public import Chaitin.U2.Best
public import Chaitin.U2.ParRun
public import Chaitin.U2.RelDeadSound
public import Chaitin.U2.TextDeadSound
public import Chaitin.U2.EqLowSound
public import Chaitin.U2.EqCloseSound
public import Chaitin.U2.ExitSound
public import Chaitin.U2.SureHaltSound

/-!
# Soundness of the combined explorer

A node of the combined explorer may stop early: its leaf charge bounds the mass below it. For
open text that is the potential bound (`u2Pot_sound`) and the lower potential; for a run that
reads past its data it is a bound on the halting mass `hmass` (`Chaitin.U2.HaltMass`).
`Tally.Bounds` (`Chaitin.U2.ExploreSound`) says what a tally bounds below a prefix, with the lemmas
that build it from the leaves (`bounds_leaf`, `bounds_dead`) and the splits (`bounds_codes`,
`Tally.Bounds.add`); `Ω_U2_bounds_of_tally` turns it into bounds on `Ω_U2`.

A `Charger` is sound (`Charger.Sound`) when some invariant on its states holds for every state it
builds, is kept by every charge, and makes every bound it gives on the halting mass `hmass`
hold; for `chargerTable` the invariant is `BTable.Sound`.

The text walk's soundness is `walkText_bounds` (`Chaitin.U2.ExploreSound`), here with the data nodes
and the open text leaves (`exploreTextWith_sound`), and, for the jobs, with the job values
(`frontier_bounds`).

* `Ω_U2_bounds_with`: bounds on `Ω_U2` for any `Kit`: a sound dead check and text check, a
  sound charger, a potential that bounds open text from above (`Pot.UpperSound`) and a lower
  potential that bounds it from below (`Pot.LowerSound`), all in units of `1 / potD`;
* `Ω_U2_bounds` for `u2Bounds` (with `u2Kit R`, whose `potLo` is sound by `tailOf_ge_potLo`, and
  `qOf` cached: `exploreTextQ_sound`, and shared among siblings: `exploreTextS_eq`), and
  `Ω_U2_bounds_jobs` for its jobs.
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

/-! ## Potentials, and the default dead check -/

theorem u2Pot_sound : Pot.UpperSound u2Pot :=
  fun _ _ ho => tailOf_le_pot (mkPotTable potRounds) ho

theorem u2EqPot_sound : Pot.UpperSound u2EqPot :=
  eqPot_sound (textDead_doneDead _ _) u2Pot_sound 3

theorem potLoWith_sound (prm : DBParams) : Pot.LowerSound (potLoWith slTable prm) :=
  fun _ _ ho => tailOf_ge_potLo ho

/-- Either of two sound dead checks is sound. -/
theorem DeadCheck.Sound.or {d₁ d₂ : DeadCheck} (h₁ : d₁.Sound) (h₂ : d₂.Sound) :
    DeadCheck.Sound fun P pc regs => d₁ P pc regs || d₂ P pc regs := by
  intro P pc regs h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact h₁ P pc regs h
  · exact h₂ P pc regs h

theorem deadWith_sound {cap budget rcap rbudget : Nat} {rel : Bool} :
    (deadWith cap budget rel rcap rbudget).Sound := by
  intro P pc regs h
  simp only [deadWith, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨_, h⟩
  · exact deadFrom_check_sound P pc regs h
  · exact deadFrom_check_sound P pc regs h
  · exact aDeadWith_check_sound P pc regs h

theorem u2Dead_sound : u2Dead.Sound := deadWith_sound

/-! ## Chargers -/

/-- The invariant `Good` on the states holds for every state built, is kept by every charge,
and makes every bound given hold, in units of `1 / potD`, at every configuration with all data
read. -/
def Charger.SoundWith {α : Type} (ch : Charger α) (Good : Program → α → Prop) : Prop :=
  (∀ P c, Good P (ch.build P c)) ∧
    ∀ P x c, Good P x → Good P (ch.charge P x c).1 ∧
      ∀ d j lo hi, run P j (P.start d) = .next c → c.input = [] →
        (ch.charge P x c).2 = some (lo, hi) → Brackets lo hi potD (hmass P c)

/-- Some invariant on the states makes `ch` sound (`Charger.SoundWith`). -/
def Charger.Sound {α : Type} (ch : Charger α) : Prop :=
  ∃ Good : Program → α → Prop, ch.SoundWith Good

theorem chargerTable_soundWith (prm : DBParams) :
    (chargerTable prm).SoundWith fun P tb => tb.Sound P := by
  refine ⟨fun P c => mkTable_sound P prm c.pc c.regs, ?_⟩
  intro P tb c htb
  simp only [chargerTable]
  split
  · next q hq =>
    refine ⟨htb, fun _ _ lo hi _ _ h => ?_⟩
    cases h
    exact htb c.pc c.regs lo hi hq
  · refine ⟨mkTable_sound P prm c.pc c.regs, fun _ _ lo hi _ _ h => ?_⟩
    exact mkTable_sound P prm c.pc c.regs c.pc c.regs lo hi h

theorem chargerTable_sound (prm : DBParams) : (chargerTable prm).Sound :=
  ⟨_, chargerTable_soundWith prm⟩

theorem u2Charger_sound : u2Charger.Sound := chargerTable_sound dbDefault

theorem chargerSure_sound (prm : DBParams) (gate : Program → Bool) (slack : Nat) :
    (chargerSure prm gate slack).Sound := by
  refine ⟨fun P tb => tb.Sound P, fun P c => mkTable_sound P prm c.pc c.regs, ?_⟩
  intro P tb c htb
  obtain ⟨h1, h2⟩ := (chargerTable_soundWith prm).2 P tb c htb
  refine ⟨h1, fun d j lo hi hj hin h => ?_⟩
  simp only [chargerSure] at h
  obtain ⟨q, hq, hf⟩ := Option.map_eq_some_iff.mp h
  unfold sureCharge at hf
  split at hf
  · next hs =>
    cases hf
    have h1' : hmass P c = 1 := by
      have := sureCheck_sound hs.2.2.2
      rwa [← hin] at this
    rw [h1']
    exact ⟨by simp, by simp⟩
  · subst hf
    exact h2 d j lo hi hj hin hq

theorem u2ChargerAt_sound (R : Nat) : (u2ChargerAt R).Sound := chargerSure_sound _ _ _

/-- The charge at a configuration of the run with all its data read, or the full weight
`(0, potD)` without one, bounds `potD` times the halting mass there. -/
theorem charge_getD_sound {α : Type} {ch : Charger α} {Good : Program → α → Prop}
    (hch : ch.SoundWith Good) {P : Program} {x : α} (hx : Good P x) {c : Config} {d : List Bool}
    {j : Nat} (hj : run P j (P.start d) = .next c) (hin : c.input = []) :
    let q := (ch.charge P x c).2.getD (0, potD)
    Brackets q.1 q.2 potD (hmass P c) := by
  cases hr : (ch.charge P x c).2 with
  | some q =>
    obtain ⟨lo, hi⟩ := q
    exact (hch.2 P x c hx).2 d j lo hi hj hin hr
  | none => exact .of_le_one (hmass_le_one P c)

/-! ## The checks as charges

A sound dead check is a charge of `(0, 0)` at every configuration it accepts, and a sound text
check a potential of `0` at every state it accepts; the explorers also prune there. -/

theorem hmass_eq_zero_iff {P : Program} {c : Config} :
    hmass P c = 0 ↔ ∀ input m, run P m { c with input := input } ≠ .halt := by
  classical
  unfold hmass hmassOf
  rw [tsum_eq_zero_iff]
  refine forall_congr' fun x => ?_
  rw [ite_eq_right_iff]
  simp [weight, HaltsFrom]

theorem DeadCheck.sound_iff_hmass {dead : DeadCheck} :
    dead.Sound ↔ ∀ P pc regs, dead P pc regs = true → hmass P ⟨pc, regs, []⟩ = 0 := by
  simp only [hmass_eq_zero_iff]
  rfl

theorem tailOf_eq_zero_iff {p : Word} : tailOf Halts p = 0 ↔ ∀ u, ¬ Halts (p ++ u) := by
  classical
  unfold tailOf
  rw [tsum_eq_zero_iff]
  refine forall_congr' fun u => ?_
  simp [weight]

theorem TextCheck.sound_iff_tailOf {chk : TextCheck} :
    chk.Sound ↔ ∀ p s, parse p = some ⟨s, 0, 0⟩ → chk s = true → tailOf Halts p = 0 := by
  simp only [tailOf_eq_zero_iff]
  rfl

/-- A potential, set to `0` where a sound text check holds, still bounds open text from above. -/
theorem TextCheck.Sound.potUpper {chk : TextCheck} (hchk : chk.Sound) {pot : PState → Nat}
    (hpot : Pot.UpperSound pot) : Pot.UpperSound fun s => if chk s then 0 else pot s := by
  intro p s ho
  change _ ≤ weight p * ((if chk s then 0 else pot s : Nat) : ℝ≥0∞)
  split
  · next h => rw [TextCheck.sound_iff_tailOf.mp hchk p s ho.parse_eq h]; simp
  · exact hpot p s ho

/-! ## Kits -/

/-- **The parts of the combined explorer** (`Parts`) with their soundness, in units of `1 / potD`
(the units of `dataBound`, `potLo` and `PotTable`). -/
structure Kit (α : Type) extends Parts α where
  dead_ok : dead.Sound
  chk_ok : chk.Sound
  ch_ok : ch.Sound
  pot_ok : Pot.UpperSound pot
  potL_ok : Pot.LowerSound potL

/-- The default kit at depth `R`: `u2Parts R` (`u2Dead`, `textCheck`, `dataBound` with one table
per program and `sureCheck` (`u2ChargerAt R`), `u2EqPot`, `potLo`, with `exit` on, which
`u2KitX` uses). -/
def u2Kit (R : Nat) : Kit BTable where
  toParts := u2Parts R
  dead_ok := u2Dead_sound
  chk_ok := textCheck_sound
  ch_ok := u2ChargerAt_sound R
  -- By `rw` rather than by unification, which evaluates the table of `u2Pot`.
  pot_ok := by rw [show (u2Parts R).pot = u2EqPot by simp only [u2Parts]]; exact u2EqPot_sound
  potL_ok := potLoWith_sound dbDefault

theorem u2Kit_parts (R : Nat) : (u2Kit R).toParts = u2Parts R := rfl
theorem u2Kit_potL (R : Nat) : (u2Kit R).potL = potLoWith slTable dbDefault := rfl

/-- The kit with its potential scaled by `exitOf` where `K.exit` (`Parts.withX`, `hiX_sound`),
for a potential that is sound scaled by `ExitSound`. -/
def Kit.withX {α : Type} (K : Kit α) (hx : Pot.UpperSoundX K.pot) (prm : DBParams) : Kit α where
  toParts := K.toParts.withX prm
  dead_ok := K.dead_ok
  chk_ok := K.chk_ok
  ch_ok := K.ch_ok
  pot_ok := hiX_sound hx K.exit prm
  potL_ok := K.potL_ok

theorem Kit.withX_parts {α : Type} (K : Kit α) (hx : Pot.UpperSoundX K.pot) (prm : DBParams) :
    (K.withX hx prm).toParts = K.toParts.withX prm := rfl

theorem u2Kit_potX (R : Nat) : Pot.UpperSoundX (u2Kit R).pot := by
  rw [show (u2Kit R).pot = u2EqPot by simp only [u2Kit, u2Parts]]; exact u2EqPot_soundX

/-- The default kit with `exitOf` at `dbAt R`. -/
def u2KitX (R : Nat) : Kit BTable := (u2Kit R).withX (u2Kit_potX R) (dbAt R)

theorem u2KitX_parts (R : Nat) : (u2KitX R).toParts = (u2Parts R).withX (dbAt R) := rfl

/-! ## Data nodes -/

/-- A data leaf charged `(lo, hi)` at a configuration `c` of the run with all its data read. -/
theorem bounds_charge {D : Nat} {p : Word} {P : Program} {d : List Bool}
    (hd : decode p = some (P, d)) {c : Config} {j : Nat} (hj : run P j (P.start d) = .next c)
    (hin : c.input = []) {lo hi : Nat} (h : Brackets lo hi D (hmass P c)) (b : Nat) {t : Tally}
    (htl : t.loS D ≤ 2 ^ b * lo) (hth : 2 ^ b * hi ≤ t.hiS D) : t.Bounds D p (p.length + b) := by
  refine bounds_leaf (lo := lo) (hi := hi) ?_ htl hth
  rw [tailOf_eq_hmass hd hj hin, ← mul_assoc, two_pow_length_mul_weight, one_mul]
  exact h

theorem exploreData_sound {α : Type} (K : Kit α) {Good : Program → α → Prop}
    (hch : K.ch.SoundWith Good) (Ed : Nat) (P : Program) (fuel : Nat) :
    ∀ (b : Nat) (d : List Bool) (x : Option α) (n : Nat) (sp c : Config) (pow lam : Nat)
      (p : Word), decode p = some (P, d) → (∀ y, x = some y → Good P y) →
    RunAt P fuel d n sp c pow lam →
    (exploreData K.dead potD K.ch Ed P x b n sp c pow lam).Bounds potD p (p.length + b)
  | b, d, x, n, sp, c, pow, lam, p, hd, hx, hI => by
    have ho := hI.outcome
    have hst : ∀ c', Good P (K.ch.state P x c') := by
      intro c'
      cases x with
      | some y => exact hx y rfl
      | none => exact hch.1 P c'
    rw [exploreData]
    refine Tally.Bounds.node rfl rfl ?_
    cases hb : brentS P n sp c pow lam with
    | halt =>
      rw [hb] at ho
      exact bounds_outcome_halt hd ho potD b
    | fatal =>
      rw [hb] at ho
      exact bounds_outcome_fatal hd ho potD _
    | loops =>
      rw [hb] at ho
      exact bounds_outcome_loops hd ho potD _
    | undecided c' =>
      rw [hb] at ho
      obtain ⟨j, hj⟩ := Outcome.holds_of_eq ho
      have full := bounds_open (D := potD) (t := .ofUndec (2 ^ b)) p b rfl (by simp [mul_comm])
      simp only
      split
      · next hin =>
        have hin' : c'.input = [] := List.isEmpty_iff.mp hin
        split
        · next h =>
          exact bounds_outcome_dead hd K.dead_ok ho (.inl rfl) (Bool.and_eq_true _ _ ▸ h).2 potD _
        split
        · next q hq =>
          obtain ⟨lo, hi⟩ := q
          exact bounds_charge hd hj hin' ((hch.2 P _ c' (hst c')).2 d j lo hi hj hin' hq) b
            (by simp) (by simp)
        · exact full
      · split
        · next h => exact bounds_outcome_dead hd K.dead_ok ho (.inl rfl) h potD _
        · exact full
    | eof m sp' c' pow' lam' =>
      rw [hb] at ho
      simp only [Stop.toOutcome] at ho
      simp only
      split
      · next h =>
        exact bounds_outcome_dead hd K.dead_ok ho (.inr rfl) (Bool.and_eq_true _ _ ▸ h).2 potD _
      obtain ⟨j, hj, hs⟩ := Outcome.holds_of_eq ho
      have hin := step_eof_input hs
      have hgood := (hch.2 P _ c' (hst c')).1
      have hq := charge_getD_sound hch (hst c') hj hin
      generalize K.ch.charge P (K.ch.state P x c') c' = r at hgood hq ⊢
      generalize r.2.getD (0, potD) = q at hq ⊢
      match b with
      | 0 => exact bounds_charge hd hj hin hq 0 (by simp) (by simp)
      | b + 1 =>
        simp only
        split
        · have hx' : ∀ z : Bool, (exploreData K.dead potD K.ch Ed P (some r.1) b m (sp'.push z)
              (c'.push z) pow' lam').Bounds potD (p ++ [z]) (p.length + (b + 1)) := fun z => by
            have := exploreData_sound K hch Ed P fuel b (d ++ [z]) (some r.1) m (sp'.push z)
              (c'.push z) pow' lam' (p ++ [z]) (decode_append hd _)
              (fun y hy => by cases hy; exact hgood) (hI.push hb z)
            simpa [show p.length + 1 + b = p.length + (b + 1) by omega] using this
          exact bounds_data_split hd ho (hx' false) (hx' true)
        · exact bounds_charge hd hj hin hq (b + 1) (by simp) (by simp)

theorem exploreDataS_sound {α : Type} (K : Kit α) (Ed : Nat) (P : Program) (fuel b : Nat)
    (d : List Bool) (p : Word) (hd : decode p = some (P, d)) :
    (exploreDataS K.dead potD K.ch Ed P fuel b d).Bounds potD p (p.length + b) := by
  obtain ⟨Good, hc⟩ := K.ch_ok
  exact exploreData_sound K hc Ed P fuel b d Option.none fuel _ _ 1 0 p hd
    (fun _ h => by cases h) (RunAt.start P fuel d)

/-! ## Text nodes -/

/-- An open text leaf charged `pot s` from above and `potL s` from below. -/
theorem bounds_textL {pot potL : PState → Nat} (hpot : Pot.UpperSound pot)
    (hlo : Pot.LowerSound potL) {p : Word} {s : PState} (ho : OpenText p s) (b : Nat) :
    (Tally.tnode + .ofText (2 ^ b * potL s) (2 ^ b * pot s)).Bounds potD p (p.length + b) :=
  Tally.Bounds.node rfl rfl <| bounds_leaf (lo := potL s) (hi := pot s)
    (brackets_of_weight (hlo p s ho) (hpot p s ho)) (by simp) (by simp)

/-- An open text leaf charged `pot s` from above and `lo` from below, where `lo` bounds the mass
below it from below. -/
theorem bounds_textLo {pot : PState → Nat} (hpot : Pot.UpperSound pot) {p : Word} {s : PState}
    (ho : OpenText p s) {lo : Nat} (hlo : weight p * (lo : ℝ≥0∞) ≤ tailOf Halts p * potD)
    (b : Nat) :
    (Tally.tnode + .ofText (2 ^ b * lo) (2 ^ b * pot s)).Bounds potD p (p.length + b) :=
  Tally.Bounds.node rfl rfl <| bounds_leaf (lo := lo) (hi := pot s)
    (brackets_of_weight hlo (hpot p s ho)) (by simp) (by simp)

/-- The combined walk with a state carried down: sound when the state keeps an invariant under
which its lower potential at the open leaves bounds the mass below them from below. -/
theorem exploreTextWith_sound {α β : Type} (K : Kit α) (fuel : Nat) {potL : β → PState → Nat}
    {leafL : Nat → β → PState → Nat} {next : β → PState → β} (Inv : β → PState → Prop)
    (hnext : ∀ x s c s', Inv x s → feed s c = some s' → Inv (next x s') s')
    (hL : ∀ n x s p, Inv x s → OpenText p s →
      weight p * (leafL n x s : ℝ≥0∞) ≤ tailOf Halts p * potD)
    (E Ed : Nat) (b : Nat) (x : β) (s : PState) (p : Word) (hx : Inv x s) (ho : OpenText p s) :
    (exploreTextWith K.toParts fuel potL leafL next E Ed b x s).Bounds potD p
      (p.length + b) :=
  walkText_bounds id rfl (fun _ _ => rfl) ⟨rfl, rfl⟩ K.chk_ok Inv hnext
    (fun b x s p hx ho => bounds_textLo K.pot_ok ho (hL b x s p hx ho) b)
    (fun b _ _ _ P d _ _ _ hd => exploreDataS_sound K Ed P fuel b d _ hd) b x s p hx ho

theorem exploreText_sound {α : Type} (K : Kit α) (fuel E Ed b : Nat) (s : PState) (p : Word)
    (ho : OpenText p s) :
    (exploreText K.toParts fuel E Ed b s).Bounds potD p
      (p.length + b) :=
  exploreTextWith_sound K fuel (fun _ _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ s p _ ho => K.potL_ok p s ho) E Ed b () s p trivial ho

/-- The cached explorer, with the cache `qc` of `qOf` at `s` and the bound inside `=` with `e`,
for a table `F` that bounds the straight-line mass for every finished code and lower bound
(`slTable_loSoundN`). -/
theorem exploreTextQ_sound {α : Type} (K : Kit α) {F : Array Nat}
    (hF : ∀ {B n q}, QSound B n q → LoSoundN B n q F) (prm : DBParams) (e : EqLook)
    (fuel E Ed b : Nat) (qc : List Instr × Nat) (s : PState)
    (p : Word) (hq : qc = (s.done, qOf prm s.done)) (ho : OpenText p s) :
    (exploreTextQ K.toParts fuel F prm e E Ed b qc s).Bounds potD p
      (p.length + b) := by
  refine exploreTextWith_sound K fuel (fun qc s => qc = (s.done, qOf prm s.done))
    (fun qc s _ s' hq _ => ?_)
    (fun n qc s p hq ho => by subst hq; exact leafLo_sound hF e prm E n _ ho rfl)
    E Ed b qc s p hq ho
  unfold qCache
  split
  · next h =>
    rw [hq] at h ⊢
    simp only at h
    rw [h]
  · rfl

/-! ## Sharing among siblings -/

/-- At an instruction boundary the text check depends only on the finished code and the
registers. -/
def TextCheck.Keyed (chk : TextCheck) : Prop :=
  ∀ s t, s.atBoundary = true → t.atBoundary = true → s.done = t.done → s.nregs = t.nregs →
    chk s = chk t

theorem textCheckWith_keyed (T budget : Nat) : (textCheckWith T budget).Keyed := by
  intro s t hs ht hd hn
  simp only [textCheckWith, textDead, hs, ht, hd, hn]

theorem textCheck_keyed : textCheck.Keyed := textCheckWith_keyed _ _

theorem brentS_of_outcome_eof {P : Program} {fuel : Nat} {d : List Bool} {c : Config}
    (h : outcome P fuel d = .eof c) :
    ∃ m sp pow lam, brentS P fuel (P.start d) (P.start d) 1 0 = .eof m sp c pow lam := by
  unfold outcome at h
  generalize brentS P fuel (P.start d) (P.start d) 1 0 = r at h ⊢
  cases r <;> simp_all [Stop.toOutcome]

/-- A data node whose run reads past its data at `c'` gives the same tally from the state built
at `c'` as from none. -/
theorem exploreData_build {α : Type} (dead : DeadCheck) (D : Nat) (ch : Charger α) (Ed : Nat)
    (P : Program) (b : Nat) {n : Nat} {sp c : Config} {pow lam m : Nat} {sp' c' : Config}
    {pow' lam' : Nat} (h : brentS P n sp c pow lam = .eof m sp' c' pow' lam') :
    exploreData dead D ch Ed P (some (ch.build P c')) b n sp c pow lam =
      exploreData dead D ch Ed P none b n sp c pow lam := by
  rw [exploreData, exploreData, h]
  rfl

theorem exploreDataM_eq {K : Parts BTable} {prm : DBParams}
    (hch : K.ch.build = (chargerTable prm).build)
    (fuel Ed : Nat) {m : Option Memo}
    (hm : ∀ mm, m = some mm → mm.dead = false → mm.q = qOfTab prm mm.key.1)
    (P : Program) (b : Nat) (d : List Bool) :
    exploreDataM K fuel Ed m P b d = exploreDataS K.dead potD K.ch Ed P fuel b d := by
  unfold exploreDataM exploreDataS
  simp only
  split
  · next mm =>
    split
    · next hc =>
      obtain ⟨rfl, rfl, rfl, hd⟩ := hc
      rw [hm mm rfl hd]
      cases hq : (qOfTab prm mm.key.1).2 with
      | none => rfl
      | some ct =>
        obtain ⟨cf, tb⟩ := ct
        obtain ⟨ho, rfl⟩ := qOfTab_snd hq
        obtain ⟨_, _, _, _, hb⟩ := brentS_of_outcome_eof ho
        have := exploreData_build K.dead potD K.ch Ed (progQ mm.key.1) b hb
        rw [hch] at this
        exact this
    · rfl
  · rfl

theorem memoAt_spec {chk : TextCheck} {prm : DBParams} {s : PState} {mm : Memo}
    (h : memoAt chk prm s = some mm) :
    ∃ s0, s0.atBoundary = true ∧ mm.key = (s0.done, s0.nregs) ∧ mm.dead = chk s0 ∧
      (mm.dead = false → mm.q = qOfTab prm s0.done ∧ mm.x = exitOf prm s0.done) ∧
      mm.g.get = eqGraph prm s0.done := by
  unfold memoAt at h
  obtain ⟨s0, hs0, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some hs0
  obtain ⟨-, hf⟩ := Option.filter_eq_some_iff.mp hc
  simp only [Bool.and_eq_true] at hf
  exact ⟨s0, hf.2, rfl, rfl, fun hd => by simp_all [qxOfTab_fst, qxOfTab_snd], rfl⟩

theorem qCache_eq {prm : DBParams} {qc : List Instr × Nat} {s : PState}
    (hq : qc = (s.done, qOf prm s.done)) (B : List Instr) : qCache prm qc B = (B, qOf prm B) := by
  unfold qCache
  split
  · next h => subst hq; simp only at h; rw [h]
  · rfl

theorem gCache_get {prm : DBParams} {qc : List Instr × Nat} {g : Thunk (Option DGraph)}
    {s : PState} (hq : qc = (s.done, qOf prm s.done)) (hg : g.get = eqGraph prm s.done)
    (B : List Instr) : (gCache prm qc g B).get = eqGraph prm B := by
  unfold gCache
  split
  · next h => subst hq; simp only at h; rw [hg, h]
  · rfl

/-- `EqLook.leafLo` depends only on the value of its graph thunk. -/
theorem leafLo_thunk (e : EqLook) (F : Array Nat) (prm : DBParams) (E n hi : Nat)
    {g g' : Thunk (Option DGraph)} (h : g.get = g'.get) (s : PState) (q : Nat) :
    e.leafLo F prm E n hi g s q = e.leafLo F prm E n hi g' s q := by
  simp only [EqLook.leafLo, potLoE, h]

theorem xCache_eq {on : Bool} {prm : DBParams} {qc : List Instr × Nat} {x : Nat} {s : PState}
    (hq : qc = (s.done, qOf prm s.done)) (hx : on = true → x = exitOf prm s.done)
    (B : List Instr) : on = true → xCache on prm qc x B = exitOf prm B := by
  intro hon
  unfold xCache
  simp only [hon, ite_true]
  split
  · next h => subst hq; simp only at h; rw [hx hon, h]
  · rfl

/-- The upper charge of `exploreTextS` is the potential of `K.withX prm`. -/
theorem hiX_withX {α : Type} (K : Parts α) (prm : DBParams) {x : Nat} {s : PState}
    (hx : K.exit = true → x = exitOf prm s.done) :
    hiX K.exit (K.pot s) x s = (K.withX prm).pot s := by
  simp only [Parts.withX]
  cases h : K.exit
  · simp [hiX]
  · rw [hx h]

theorem Parts.withX_chk {α : Type} (K : Parts α) (prm : DBParams) : (K.withX prm).chk = K.chk :=
  rfl

theorem Parts.withX_of_not {α : Type} {K : Parts α} (h : K.exit = false) (prm : DBParams) :
    K.withX prm = K := by
  cases K
  simp only at h
  subst h
  simp [Parts.withX, hiX]

/-- **Sharing among siblings changes nothing**: `exploreTextS` is `exploreTextQ` with the parts
`K.withX prm`, for a text check that depends only on the finished code and the registers at an
instruction boundary and a charger that builds its states as `chargerTable` does. -/
theorem exploreTextS_eq {K : Parts BTable} {prm : DBParams}
    (hch : K.ch.build = (chargerTable prm).build)
    (hchk : K.chk.Keyed) (fuel : Nat) (F : Array Nat) (e : EqLook) (E Ed : Nat) :
    ∀ (b : Nat) (qc : List Instr × Nat) (xc : Nat) (g : Thunk (Option DGraph)) (s : PState),
      qc = (s.done, qOf prm s.done) → (K.exit = true → xc = exitOf prm s.done) →
      g.get = eqGraph prm s.done →
      exploreTextS K fuel F prm e E Ed b qc xc g s =
        exploreTextQ (K.withX prm) fuel F prm e E Ed b qc s
  | b + 4, qc, xc, g, s, hq, hx, hg => by
    rw [exploreTextS, exploreTextQ, exploreTextWith, walkText, hiX_withX K prm hx,
      Parts.withX_chk]
    split
    · refine congrArg (fun f => List.foldr f Tally.tnode (List.finRange 16))
        (funext fun c => funext fun acc => congrArg (· + acc) ?_)
      cases hf : feed s c with
      | none => rfl
      | some s' =>
        simp only
        cases hfin : s'.finish with
        | some x =>
          obtain ⟨P, d⟩ := x
          refine exploreDataM_eq hch fuel Ed (fun mm h hd => ?_) P b d
          obtain ⟨s0, -, hk, -, hq, -⟩ := memoAt_spec h
          rw [(hq hd).1, hk]
        | none =>
          simp only
          split
          · next mm hmm =>
            have hmm : Memo.for (memoAt K.chk prm s) s' = some mm := by
              split at hmm
              · exact hmm
              · cases hmm
            obtain ⟨hb, hk⟩ := Option.filter_eq_some_iff.mp hmm |>.2 |> fun h => by
              simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
            obtain ⟨s0, hs0, hkey, hdead, hqq, hgg⟩ :=
              memoAt_spec (Option.filter_eq_some_iff.mp hmm).1
            rw [hkey] at hk
            simp only [Prod.mk.injEq] at hk
            have hd : mm.dead = K.chk s' := by rw [hdead]; exact hchk _ _ hs0 hb hk.1 hk.2
            rw [hd]
            split
            · rfl
            · next hnd =>
              have hqx := hqq (by rw [hd]; simpa using hnd)
              rw [hqx.1, qOfTab_fst, hkey, hk.1, qCache_eq hq,
                exploreTextS_eq hch hchk fuel F e E Ed b _ _ _ s' rfl
                  (fun _ => by rw [hqx.2, hk.1]) (by rw [hgg, hk.1])]
              rfl
          · split
            · rfl
            · rw [qCache_eq hq, exploreTextS_eq hch hchk fuel F e E Ed b _ _ _ s' rfl
                (xCache_eq hq hx _) (gCache_get hq hg _)]
              rfl
    · exact congrArg (Tally.tnode + Tally.ofText · _)
        (congrArg (_ * ·) (leafLo_thunk _ _ _ _ _ _ hg _ _))
  | 0, qc, xc, g, s, _, hx, hg | 1, qc, xc, g, s, _, hx, hg | 2, qc, xc, g, s, _, hx, hg
  | 3, qc, xc, g, s, _, hx, hg => by
    simp only [exploreTextS.eq_def, hiX_withX K prm hx]
    exact congrArg (Tally.tnode + Tally.ofText · _)
      (congrArg (_ * ·) (leafLo_thunk _ _ _ _ _ _ hg _ _))

/-! ## Bounds on `Ω_U2` -/

/-- **Bounds on `Ω_U2` from the combined explorer**, for any kit: a sound dead check, a sound
text check, a sound charger, a potential that bounds the mass below open text from above and a
lower potential that bounds it from below. -/
theorem Ω_U2_bounds_with {α : Type} (K : Kit α) (fuel R E Ed : Nat) :
    let t := u2TallyWith K.toParts fuel R E Ed
    (t.lo potD : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (t.hi potD : ℝ≥0∞) / 2 ^ R :=
  Ω_U2_bounds_of_root (by simp [potD]) (exploreText_sound K fuel E Ed R PState.init []
    OpenText.init)

/-- **Bounds on `Ω_U2` from the combined explorer** (`u2Kit R`: `u2Dead`, `textCheck`,
`dataBound` with one table per program and `sureCheck`, `u2EqPot`, `potLo`):
`lo / 2^R ≤ Ω_U2 ≤ hi / 2^R` for any thresholds. -/
theorem Ω_U2_bounds (fuel R E Ed lo hi : Nat) (h : u2Bounds fuel R E Ed = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R := by
  simp only [u2Bounds, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hs := exploreTextQ_sound (u2KitX R) slTable_loSoundN (dbAt R) eqDefault fuel E Ed R _
    PState.init [] rfl OpenText.init
  rw [u2KitX_parts, ← exploreTextS_eq rfl textCheck_keyed fuel slTable eqDefault E Ed R _
    (xOf (u2Parts R).exit (dbAt R) []) (Thunk.mk fun _ => eqGraph (dbAt R) []) _ rfl
    (fun h => by simp only [xOf, h, ite_true]; rfl) rfl] at hs
  exact Ω_U2_bounds_of_root (by simp [potD]) hs

/-! ## Jobs -/

/-- The job value of the combined explorer bounds the mass below the job. -/
theorem jobValQ_sound {α : Type} (K : Kit α) {F : Array Nat}
    (hF : ∀ {B n q}, QSound B n q → LoSoundN B n q F) (prm : DBParams) (e : EqLook)
    (fuel E Ed : Nat) (path : List Nat) (b : Nat) (s : PState)
    (p : Word) (hp : parse p = some ⟨s, 0, 0⟩) :
    (jobValQ K.toParts F prm e fuel E Ed ⟨path, b, s⟩).Bounds potD p
      (p.length + b) := by
  unfold jobValQ
  split
  · next P d hfin => exact exploreDataS_sound K Ed P fuel b d _ (by simp [decode, hp, hfin])
  · next hfin =>
    split
    · next hk => exact bounds_dead (K.chk_ok _ _ hp hk) rfl _
    · exact exploreTextQ_sound K hF prm e fuel E Ed _ _ s p rfl
        ⟨hp, PState.finish_eq_none_iff.mp hfin⟩

/-- `jobValS` is `jobValQ`, as `exploreTextS_eq`. -/
theorem jobValS_eq {K : Parts BTable} {prm : DBParams}
    (hch : K.ch.build = (chargerTable prm).build)
    (hchk : K.chk.Keyed) (F : Array Nat) (e : EqLook) (fuel E Ed : Nat) (j : Job) :
    jobValS K F prm e fuel E Ed j = jobValQ (K.withX prm) F prm e fuel E Ed j := by
  unfold jobValS jobValQ
  rw [Parts.withX_chk]
  split
  · rfl
  · split
    · rfl
    · exact exploreTextS_eq hch hchk fuel F e E Ed _ _ _ _ _ rfl
        (fun h => by simp only [xOf, h, ite_true]) rfl

theorem u2JobVal_eq (fuel E Ed : Nat) (j : Job) :
    u2JobVal fuel E Ed j =
      jobValQ ((u2Parts j.depth).withX (dbAt j.depth)) slTable (dbAt j.depth) eqDefault fuel E
        Ed j := by
  rw [u2JobVal, jobValS_eq rfl textCheck_keyed]

/-- The values `f` of the jobs of any frontier bound the mass below its root, if each bounds the
mass below its job. -/
theorem frontier_bounds {D : Nat} {chk : TextCheck} (hchk : chk.Sound) {f : Job → Tally}
    (hf : ∀ path b s p, parse p = some ⟨s, 0, 0⟩ → (f ⟨path, b, s⟩).Bounds D p (p.length + b))
    (splits : List (List Nat)) (b : Nat) (path : List Nat) (s : PState) (p : Word)
    (ho : OpenText p s) :
    ((frontier chk splits path b s).map f).sum.Bounds D p (p.length + b) := by
  have h1 : ∀ j, ([j].map f).sum = f j + 0 := fun _ => rfl
  rw [frontier_eq_walkText]
  refine walkText_bounds (β := List Nat) (M := List Job) (fun l => (l.map f).sum) rfl
    (fun a b => by simp only [List.map_append, List.sum_append])
    ⟨Tally.loS_zero D, Tally.hiS_zero D⟩
    hchk (fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun b path s p _ ho => ?_)
    (fun b path c s' _ _ p _ hp _ => ?_) b path s p trivial ho
  · rw [h1, Tally.add_zero]
    exact hf path b s p ho.parse_eq
  · rw [h1, Tally.add_zero]
    exact hf _ b s' p hp

/-- **Bounds on `Ω_U2` from the combined values of the jobs** of any frontier, as in
`Ω_U2_bounds`. -/
theorem Ω_U2_bounds_jobs {fuel E Ed R : Nat} {splits : List (List Nat)} {t : Weights}
    {lo hi : Nat} (h : u2JobsFrom fuel E Ed R splits 0 = t) (hlo : t.lo potD = lo)
    (hhi : t.hi potD = hi) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R := by
  have hj : ∀ path b s p, parse p = some ⟨s, 0, 0⟩ →
      (u2JobVal fuel E Ed ⟨path, b, s⟩).Bounds potD p (p.length + b) := fun path b s p hp => by
    rw [u2JobVal_eq, ← u2KitX_parts]
    exact jobValQ_sound (u2KitX _) slTable_loSoundN _ eqDefault fuel E Ed path b s p hp
  have hs := frontier_bounds textCheck_sound hj splits R [] PState.init [] OpenText.init
  rw [u2JobsFrom, List.drop_zero] at h
  subst h hlo hhi
  exact Ω_U2_bounds_of_root (by simp [potD]) hs

/-- **Bounds on `Ω_U2` from what `omega u2-run` computes** with every slice computed
(`u2RunSliced_eq`). -/
theorem Ω_U2_bounds_sliced {fuel E Ed R : Nat} {splits : List (List Nat)}
    {cuts : List (Nat × Nat)} {x : Tally} {lo hi : Nat}
    (h : u2RunSliced fuel E Ed R splits cuts (fun _ _ => none) = some x)
    (hlo : x.weights.lo potD = lo) (hhi : x.weights.hi potD = hi) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R :=
  Ω_U2_bounds_jobs (u2RunSliced_eq (by simp) h).symm hlo hhi

end Chaitin.U2
