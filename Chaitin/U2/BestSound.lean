import Chaitin.U2.Best
import Chaitin.U2.AdaptiveSound
import Chaitin.U2.DataBoundSound
import Chaitin.U2.TextDeadSound
import Chaitin.U2.LowPotSound

/-!
# Soundness of the combined explorer

The halting mass of the adaptive explorer (`haltMass`, data appended to the input) and that of
the data-mode bounds (`hmass`, input replaced) agree at every configuration with all its data
read (`haltMass_eq_hmass`), so `dataBound` is a sound leaf charge (`chargeData_sound`). A
`Charger` is sound (`Charger.Sound`) when some invariant on its states holds for every state it
builds, is kept by every charge, and makes every bound it gives hold; for `chargerTable` the
invariant is `BTable.Sound`.

* `omega2_bounds_best_with`: bounds on `Ω_U2` for any sound text check, sound charger,
  potential that bounds open text from above and lower potential that bounds it from below;
* `omega2_bounds_best` for `u2BoundsBest` (with `potLo`, by `tailOf_ge_potLo` and
  `exploreTBC_eq`), and `omega2_bounds_jobsBest` for its jobs; `omega2_bounds_best0` and
  `omega2_bounds_jobsBest0` without the lower bound on open text;
* `exploreTB_none`: with no check, no charge and `potL = 0`, `exploreTB` is `exploreTA` with the
  full-weight charge.
-/

open scoped ENNReal

namespace Chaitin.U2

/-! ## The two halting masses -/

/-- With all its data read, the halting mass of `c` with data appended is that with data in
place of the input. -/
theorem haltMass_eq_hmass (P : Program) {c : Config} (hc : c.input = []) :
    haltMass P c = hmass P c := by
  classical
  unfold haltMass hmass hmassOf tailOf
  refine tsum_congr fun u => ?_
  have : c.app u = { c with input := u } := by
    cases c
    simp only at hc
    simp [Config.app, hc]
  simp only [List.nil_append, this, HaltsFrom]
  congr 1

theorem chargeData_sound (prm : DBParams) : (chargeData prm).Sound potD := by
  intro P _ _ c _ hs
  rw [haltMass_eq_hmass P (step_eof_input hs)]
  exact dataBound_sound P prm c.pc c.regs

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

theorem exploreDBt_sound {α : Type} {dead : DeadCheck} (hdead : dead.Sound) {D : Nat}
    {ch : Charger α} {Good : Program → α → Prop} (hb0 : ∀ P c, Good P (ch.build P c))
    (hch : ∀ P x c, Good P x → Good P (ch.charge P x c).1 ∧
      ∀ d j lo hi, run P j (P.start d) = .next c → c.input = [] →
        (ch.charge P x c).2 = some (lo, hi) →
          (lo : ℝ≥0∞) ≤ D * hmass P c ∧ (D : ℝ≥0∞) * hmass P c ≤ hi)
    (Ed : Nat) (P : Program) (fuel : Nat) :
    ∀ (b : Nat) (d : List Bool) (x : Option α) (n : Nat) (sp c : Config) (pow lam : Nat)
      (p : Word), decode p = some (P, d) → (∀ y, x = some y → Good P y) →
    (∀ u, brent P fuel (P.start (d ++ u)) (P.start (d ++ u)) 1 0 =
      brent P n (sp.app u) (c.app u) pow lam) →
    (exploreDBt dead D ch Ed P x b n sp c pow lam).BoundsA D p (p.length + b)
  | b, d, x, n, sp, c, pow, lam, p, hd, hx, hI => by
    have ho : outcome P fuel d = (brentS P n sp c pow lam).toOutcome := by
      have := hI []
      simp only [List.append_nil] at this
      rw [outcome, this, brent_eq_toOutcome]
      cases sp; cases c; simp [Config.app]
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
    rw [exploreDBt]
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
        | none =>
          refine ⟨by simp, ?_⟩
          calc (D : ℝ≥0∞) * hmass P c' ≤ D * 1 := by gcongr; exact hmass_le_one P c'
            _ = _ := by simp
      generalize r.2.getD (0, D) = q at hq ⊢
      match b with
      | 0 =>
        exact leaf c' j hj hin q.1 q.2 hq.1 hq.2 0 _ (by simp [ATally.loS]) (by simp [ATally.hiS])
      | b + 1 =>
        simp only
        split
        · refine ATally.BoundsA.node ?_ _ _
          have hx' : ∀ z : Bool,
              (exploreDBt dead D ch Ed P (some r.1) b m (sp'.push z) (c'.push z) pow' lam').BoundsA
                D (p ++ [z]) (p.length + (b + 1)) := fun z => by
            have := exploreDBt_sound hdead hb0 hch Ed P fuel b (d ++ [z]) (some r.1) m (sp'.push z)
              (c'.push z) pow' lam' (p ++ [z]) (decode_append hd _)
              (fun y hy => by cases hy; exact hgood) fun u => by
                rw [List.append_assoc, List.singleton_append, hI, Config.push_app, Config.push_app]
                exact brent_app_of_eof P hb (z :: u)
            simpa [show p.length + 1 + b = p.length + (b + 1) by omega] using this
          refine ATally.BoundsA.add (hx' false) (hx' true) ?_
          rw [tailOf_eq, ite_eq_right (not_halts_of_outcome_eof hd ho), zero_add]
        · exact leaf c' j hj hin q.1 q.2 hq.1 hq.2 (b + 1) _ (by simp [ATally.loS])
            (by simp [ATally.hiS])

theorem exploreDBtS_sound {α : Type} {dead : DeadCheck} (hdead : dead.Sound) {D : Nat}
    {ch : Charger α} (hch : ch.Sound D) (Ed : Nat) (P : Program) (fuel b : Nat) (d : List Bool)
    (p : Word) (hd : decode p = some (P, d)) :
    (exploreDBtS dead D ch Ed P fuel b d).BoundsA D p (p.length + b) := by
  obtain ⟨Good, hb0, hc⟩ := hch
  exact exploreDBt_sound hdead hb0 hc Ed P fuel b d Option.none fuel _ _ 1 0 p hd
    (fun _ h => by cases h) fun _ => by rw [Program.start_append]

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

theorem exploreTB_sound {α : Type} {dead : DeadCheck} (hdead : dead.Sound) {chk : TextCheck}
    (hchk : chk.Sound) {D : Nat} {ch : Charger α} (hch : ch.Sound D) (fuel : Nat)
    {pot potL : PState → Nat}
    (hpot : ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      tailOf Halts p * D ≤ weight p * pot s)
    (hlo : ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      weight p * potL s ≤ tailOf Halts p * D) (E Ed : Nat) :
    ∀ (b : Nat) (s : PState) (p : Word),
    parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      (exploreTB dead chk D ch fuel pot potL E Ed b s).BoundsA D p (p.length + b)
  | b + 4, s, p, hp, hm => by
    rw [exploreTB]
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
          exact exploreDBtS_sound hdead hch Ed P fuel b d _ (by simp [decode, hpc, hfin])
        | none =>
          simp only
          have hpc' : parse (p ++ c.toBits) = some ⟨s', 0, 0⟩ := by simpa using hpc
          split
          · next hk => exact boundsA_dead (hchk _ _ hpc' hk) rfl _
          · refine exploreTB_sound hdead hchk hch fuel hpot hlo E Ed b s' _ hpc' ?_
            intro bits h
            simp [PState.finish, h] at hfin
    · exact boundsA_textL hpot hlo hp hm _ _ _
  | 0, s, p, hp, hm | 1, s, p, hp, hm | 2, s, p, hp, hm | 3, s, p, hp, hm => by
    simp only [exploreTB]
    exact boundsA_textL hpot hlo hp hm _ _ _

/-- The cached explorer is `exploreTB` with `potLoWith F prm`. -/
theorem exploreTBC_eq {α : Type} (dead : DeadCheck) (chk : TextCheck) (D : Nat) (ch : Charger α)
    (fuel : Nat) (pot : PState → Nat) (F : Array Nat) (prm : DBParams) (E Ed : Nat) :
    ∀ b (qc : List Instr × Nat) (s : PState), qc = (s.done, qOf prm s.done) →
      exploreTBC dead chk D ch fuel pot F prm E Ed b qc s =
        exploreTB dead chk D ch fuel pot (potLoWith F prm) E Ed b s
  | b + 4, qc, s, hq => by
    rw [exploreTBC, exploreTB]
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
          · refine exploreTBC_eq dead chk D ch fuel pot F prm E Ed b _ s' ?_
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
    simp [exploreTBC, exploreTB, potLoWith]

theorem u2TallyBest_eq (fuel R E Ed : Nat) :
    u2TallyBest fuel R E Ed =
      u2TallyBestWith textCheck u2Charger u2Pot (potLoWith slTable dbDefault) fuel R E Ed :=
  exploreTBC_eq _ _ _ _ _ _ _ _ _ _ R _ PState.init rfl

theorem jobValBestC_eq {α : Type} (chk : TextCheck) (ch : Charger α) (pot : PState → Nat)
    (F : Array Nat) (prm : DBParams) (fuel E Ed : Nat) (j : Job) :
    jobValBestC chk ch pot F prm fuel E Ed j = jobValBest chk ch pot (potLoWith F prm) fuel E Ed j := by
  unfold jobValBestC jobValBest
  split
  · rfl
  · split
    · rfl
    · exact exploreTBC_eq _ _ _ _ _ _ _ _ _ _ _ _ _ rfl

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
  have hs := exploreTB_sound u2Dead_sound hchk hch fuel hpot hlo E Ed R PState.init [] rfl
    (by intro bits h; cases h)
  simp only [List.length_nil, zero_add] at hs
  exact omega2_bounds_of_boundsA (by simp [potD]) hs

/-- No lower bound on open text. -/
theorem zero_le_tailOf_mul : ∀ (p : Word) (s : PState), parse p = some ⟨s, 0, 0⟩ →
    (∀ bits, s.mode ≠ .data bits) →
      weight p * (((fun _ => 0) : PState → Nat) s : ℝ≥0∞) ≤ tailOf Halts p * potD := by
  intro _ _ _ _
  simp

/-- **Bounds on `Ω_U2` from the combined explorer** (`deadFrom`, `textCheck`, `dataBound` with
one table per program, `u2Pot`, `potLo`): `lo / 2^R ≤ Ω_U2 ≤ hi / 2^R` for any thresholds. -/
theorem omega2_bounds_best (fuel R E Ed lo hi : Nat) (h : u2BoundsBest fuel R E Ed = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R := by
  simp only [u2BoundsBest, u2TallyBest_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact omega2_bounds_best_with textCheck_sound u2Charger_sound u2Pot_sound
    (fun _ _ hp hm => tailOf_ge_potLo hp hm) fuel R E Ed

/-- `omega2_bounds_best` without the lower bound on open text. -/
theorem omega2_bounds_best0 (fuel R E Ed lo hi : Nat) (h : u2BoundsBest0 fuel R E Ed = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R := by
  simp only [u2BoundsBest0, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact omega2_bounds_best_with textCheck_sound u2Charger_sound u2Pot_sound zero_le_tailOf_mul
    fuel R E Ed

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
          show (jobValBest chk ch pot potL fuel E Ed _ + 0).BoundsA _ _ _
          rw [ATally.add_zero]
          simp only [jobValBest, hfin]
          exact exploreDBtS_sound u2Dead_sound hch Ed P fuel b d _ (by simp [decode, hpc, hfin])
        | none =>
          refine frontier_boundsBest hchk hch hpot hlo fuel E Ed splits b _ s' _ (by simpa using hpc) ?_
          intro bits h
          simp [PState.finish, h] at hfin
    · show (jobValBest chk ch pot potL fuel E Ed _ + 0).BoundsA _ _ _
      rw [ATally.add_zero]
      exact job path (b + 4) s p hp hm hs
  | 0, path, s, p, hp, hm | 1, path, s, p, hp, hm | 2, path, s, p, hp, hm
  | 3, path, s, p, hp, hm => by
    have hs : s.finish = none := by
      unfold PState.finish
      split
      · next bits h => exact absurd h (hm bits)
      · rfl
    simp only [frontier]
    show (jobValBest chk ch pot potL fuel E Ed _ + 0).BoundsA _ _ _
    rw [ATally.add_zero]
    exact job path _ s p hp hm hs
where
  job (path : List Nat) (b : Nat) (s : PState) (p : Word) (hp : parse p = some ⟨s, 0, 0⟩)
      (hm : ∀ bits, s.mode ≠ .data bits) (hs : s.finish = none) :
      (jobValBest chk ch pot potL fuel E Ed (path, b, s)).BoundsA potD p (p.length + b) := by
    simp only [jobValBest, hs]
    split
    · next hk => exact boundsA_dead (hchk _ _ hp hk) rfl _
    · exact exploreTB_sound u2Dead_sound hchk hch fuel hpot hlo E Ed _ s p hp hm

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
    exact List.map_congr_left fun j _ => (jobValBestC_eq _ _ _ _ _ _ _ _ j).symm
  rw [e] at hs
  subst hlo hhi
  exact omega2_bounds_of_boundsA (by simp [potD]) hs

/-- `omega2_bounds_jobsBest` without the lower bound on open text. -/
theorem omega2_bounds_jobsBest0 {fuel E Ed R : Nat} {splits : List (List Nat)} {t : ATally}
    {lo hi : Nat} (h : u2JobsFromBest0 fuel E Ed R splits 0 = t) (hlo : t.lo potD = lo)
    (hhi : t.hi potD = hi) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R := by
  have hs := frontier_boundsBest textCheck_sound u2Charger_sound u2Pot_sound zero_le_tailOf_mul
    fuel E Ed splits R [] PState.init [] rfl (by intro bits h; cases h)
  simp only [List.length_nil, zero_add] at hs
  rw [u2JobsFromBest0, List.drop_zero] at h
  have e : sumTA ((frontier splits [] R PState.init).map
      (jobValBest textCheck u2Charger u2Pot (fun _ => 0) fuel E Ed)) = t := h
  rw [e] at hs
  subst hlo hhi
  exact omega2_bounds_of_boundsA (by simp [potD]) hs

/-! ## No check and no charge -/

theorem exploreDBt_none (dead : DeadCheck) {D : Nat} (hD : 1 < D) (Ed : Nat) (P : Program) :
    ∀ x b n sp c pow lam, exploreDBt dead D Charger.none Ed P x b n sp c pow lam =
      exploreDA dead (chargeFull D) Ed P b n sp c pow lam
  | x, b, n, sp, c, pow, lam => by
    rw [exploreDBt, exploreDA]
    cases brentS P n sp c pow lam with
    | halt | fatal | loops => rfl
    | undecided c' =>
      simp only [Charger.none]
      split <;> [rfl; split <;> rfl]
    | eof m sp' c' pow' lam' =>
      simp only [Charger.none, chargeFull, Option.getD_none]
      split
      · rfl
      match b with
      | 0 => rfl
      | b + 1 =>
        simp only [Nat.zero_add, Nat.sub_zero, hD, Nat.zero_lt_of_lt hD, true_and]
        split
        · have i0 := exploreDBt_none dead hD Ed P (some ()) b m (sp'.push false) (c'.push false) pow' lam'
          have i1 := exploreDBt_none dead hD Ed P (some ()) b m (sp'.push true) (c'.push true) pow' lam'
          simp only [Charger.none] at i0 i1
          rw [i0, i1]
        · rfl

/-- With no text check, no charge and no lower potential, the combined explorer is the adaptive
one with the full-weight charge. -/
theorem exploreTB_none (dead : DeadCheck) {D : Nat} (hD : 1 < D) (fuel : Nat) (pot : PState → Nat)
    (E Ed : Nat) : ∀ b s,
    exploreTB dead (fun _ => false) D Charger.none fuel pot (fun _ => 0) E Ed b s =
      exploreTA dead (chargeFull D) fuel pot E Ed b s
  | b + 4, s => by
    rw [exploreTB, exploreTA]
    by_cases h : E ≤ 2 ^ (b + 4) * pot s
    · simp only [h, ↓reduceIte]
      congr 1
      refine congrArg (fun f => List.foldr f 0 (List.finRange 16)) (funext fun c => funext fun acc => ?_)
      congr 1
      cases feed s c with
      | none => rfl
      | some s' =>
        simp only
        cases s'.finish with
        | some x =>
          obtain ⟨P, d⟩ := x
          exact exploreDBt_none dead hD Ed P _ _ _ _ _ _ _
        | none => exact exploreTB_none dead hD fuel pot E Ed b s'
    · simp only [h, ↓reduceIte, mul_zero]
  | 0, s | 1, s | 2, s | 3, s => by simp only [exploreTB, exploreTA, mul_zero]

theorem u2TallyBestWith_none (fuel R E Ed : Nat) :
    u2TallyBestWith (fun _ => false) Charger.none u2Pot (fun _ => 0) fuel R E Ed =
      u2TallyA fuel R E Ed :=
  exploreTB_none u2Dead (by simp [potD]) fuel u2Pot E Ed R PState.init

end Chaitin.U2
