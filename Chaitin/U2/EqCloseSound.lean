module

public import Chaitin.U2.BestSound
public import Chaitin.U2.EqClose

/-!
# Soundness of the look-ahead potential

* `DoneDead.Sound`: a check on parser states that holds only where no program whose body starts
  with the finished code, with at least the registers so far, halts; `textDead_doneDead` for
  `textDead`.
* `feed_closes`: a symbol that ends the instruction in progress (`Code.closes`) gives a state
  whose finished code extends the closed one.
* `lookPot_sound`, `eqPot_sound`: the look-ahead over a sound potential bounds open text from
  above, by the one-symbol split of the mass (`tailOf_mul_le_of_codes`).
* `u2EqKit`: `u2Parts` with `u2EqPot`, so `Ω_U2_bounds_with` covers it; `Ω_U2_bounds_eqPot` for
  the explorer of `u2Tally` with it.
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

/-- `dead` holds only at parser states below whose finished code no program halts: no word whose
parse has finished code extending it, with at least its registers, halts on any extension. -/
def DoneDead.Sound (dead : PState → Bool) : Prop :=
  ∀ s, dead s = true → ∀ {p : Word} {x : BState}, parse p = some x →
    s.done.reverse <+: x.ps.done.reverse → s.nregs ≤ x.ps.nregs → ∀ u, ¬ Halts (p ++ u)

theorem textDead_doneDead (T budget : Nat) : DoneDead.Sound (textDead T budget) := by
  intro s h p x hp hs hn u
  rintro ⟨P, d, hd, m, hm⟩
  obtain ⟨hpre, hn'⟩ := done_prefix_body hp hd
  simp only [textDead, Bool.and_eq_true] at h
  exact textDeadBody_sound h.2 (by simpa using hs.trans hpre) (hn.trans hn') d m hm

/-- A symbol that ends the instruction in progress closes it first: the state after it extends
the closed state's finished code, with the same registers. -/
theorem feed_closes {s s3 s' : PState} {c : Code} (hc : c.closes = true)
    (h3 : s.close = some s3) (h : feed s c = some s') :
    s3.done.reverse <+: s'.done.reverse ∧ s3.nregs ≤ s'.nregs := by
  have hc' : ¬ c.val < 8 ∧ ¬ (c.val = 14 ∨ c.val = 15) ∧ c.val ≠ 9 := by
    simp only [Code.closes, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hc
    omega
  have hst : s3.start c = some s' := by
    unfold feed at h
    cases hm : s.mode with
    | data _ => simp [PState.close, hm] at h3
    | idle => simp [PState.close, hm] at h3
    | ops op args tok =>
      rw [hm] at h
      simp only [hc'.1, hc'.2.1, hc'.2.2, ite_false] at h
      rw [h3] at h
      exact h
  unfold PState.start at hst
  split at hst
  · cases hst
    exact ⟨by simp, le_refl _⟩
  · obtain ⟨op, -, rfl⟩ := Option.map_eq_some_iff.mp hst
    exact ⟨List.prefix_refl _, le_refl _⟩

/-- The mass below a word with no parse is 0. -/
theorem tailOf_of_parse_none {q : Word} (h : parse q = none) : tailOf Halts q = 0 :=
  tailOf_of_dead (not_halts_of_parse_none h)

/-- **The look-ahead potential is sound** over a sound potential and a sound check. -/
theorem lookPot_sound {dead : PState → Bool} (hd : DoneDead.Sound dead) {pot : PState → Nat}
    (hpot : Pot.UpperSound pot) : ∀ k, Pot.UpperSound (lookPot dead pot k)
  | 0 => hpot
  | k + 1 => by
    intro p s ho
    have ih := lookPot_sound hd hpot k
    simp only [lookPot]
    split
    · next h0 =>
      have := hpot p s ho
      rw [h0] at this
      simpa using this
    · rcases min_cases (pot s) _ with ⟨hm, -⟩ | ⟨hm, -⟩
      · rw [hm]; exact hpot p s ho
      rw [hm]
      refine tailOf_mul_le_of_codes
        (fun c => (lookChild (s.closeDead dead) s (lookPot dead pot k) c : ℝ≥0∞))
        (tailOf_eq_codes ho) (fun c => ?_) ?_
      · have hpc := ho.parse_code c
        simp only [lookChild]
        split
        · next hcc =>
          simp only [Bool.and_eq_true] at hcc
          obtain ⟨hcd, hcl⟩ := hcc
          simp only [PState.closeDead] at hcd
          cases h3 : s.close with
          | none => rw [h3] at hcd; cases hcd
          | some s3 =>
            rw [h3] at hcd
            cases hf : feed s c with
            | none =>
              rw [hf] at hpc
              rw [tailOf_of_parse_none hpc]; simp
            | some s' =>
              rw [hf] at hpc
              obtain ⟨hpre, hn⟩ := feed_closes hcl h3 hf
              rw [tailOf_of_dead (hd s3 (by simpa using hcd) hpc hpre hn)]; simp
        · split
          · next hf =>
            rw [hf] at hpc
            rw [tailOf_of_parse_none hpc]; simp
          · next s' hf =>
            split
            · gcongr
              exact tailOf_le_weight halts_prefixFree _
            · next hfin =>
              exact ih _ s' (ho.code hf (by simpa using hfin))
      · set g := lookChild (s.closeDead dead) s (lookPot dead pot k)
        have hsum : ((List.finRange 16).map fun c => (g c : ℝ≥0∞)).sum =
            (((List.finRange 16).map g).sum : ℝ≥0∞) := by
          rw [Nat.cast_list_sum, List.map_map]; rfl
        rw [hsum]
        have h16 : ∀ n : Nat, n ≤ 16 * ((n + 15) / 16) := fun n => by omega
        exact_mod_cast h16 _

theorem eqPot_sound {dead : PState → Bool} (hd : DoneDead.Sound dead) {pot : PState → Nat}
    (hpot : Pot.UpperSound pot) (k : Nat) : Pot.UpperSound (eqPot dead pot k) :=
  fun p s ho => lookPot_sound hd hpot _ p s ho

theorem u2EqPot_sound : Pot.UpperSound u2EqPot :=
  eqPot_sound (textDead_doneDead _ _) u2Pot_sound 3

/-- The kit of `u2EqParts`: `u2Kit` with the potential `u2EqPot`. -/
def u2EqKit : Kit BTable where
  toParts := u2EqParts
  dead_ok := u2Dead_sound
  chk_ok := textCheck_sound
  ch_ok := u2Charger_sound
  pot_ok := by rw [show u2EqParts.pot = u2EqPot by simp only [u2EqParts]]; exact u2EqPot_sound
  potL_ok := potLoWith_sound dbDefault

theorem u2EqKit_parts : u2EqKit.toParts = u2EqParts := rfl

/-- **Bounds on `Ω_U2` from the explorer of `u2Tally` with the potential `u2EqPot`**, as
`Ω_U2_bounds`. -/
theorem Ω_U2_bounds_eqPot (fuel R E Ed lo hi : Nat) (h : u2EqBounds fuel R E Ed = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R := by
  simp only [u2EqBounds, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hs := exploreTextQ_sound u2EqKit slTable_loSoundN dbDefault eqDefault fuel E Ed R _
    PState.init [] rfl OpenText.init
  rw [u2EqKit_parts, ← exploreTextS_eq rfl textCheck_keyed fuel slTable eqDefault E Ed R _
    (Thunk.mk fun _ => eqGraph dbDefault []) _ rfl rfl] at hs
  exact Ω_U2_bounds_of_root (by simp [potD]) hs

/-- The job value with `u2EqParts` bounds the mass below the job. -/
theorem jobValS_eqPot_sound (fuel E Ed : Nat) (path : List Nat) (b : Nat) (s : PState) (p : Word)
    (hp : parse p = some ⟨s, 0, 0⟩) :
    (jobValS u2EqParts slTable dbDefault eqDefault fuel E Ed ⟨path, b, s⟩).Bounds potD p
      (p.length + b) := by
  rw [jobValS_eq rfl textCheck_keyed]
  exact jobValQ_sound u2EqKit slTable_loSoundN dbDefault eqDefault fuel E Ed path b s p hp

end Chaitin.U2
