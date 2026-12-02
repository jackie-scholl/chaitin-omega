module

public import Chaitin.U2.LowPotSound
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A checked lower table

`slTable` is a lower bound because each round of `slStep` keeps one (`slSound_step`), from `0`.
The kernel cannot run its 80 rounds, so a table given as a literal is checked instead, with one
inequality per key (`slOk`): `16 · F(k) ≤ slNext F k`, a *sub-solution*. `slTable` is one,
since its rounds only increase it.

A sub-solution need not be a lower bound in general, but here the text leaks: the symbol `%`
never keeps the text open (`slKid_halt`), so at most 15 of the 16 symbols below a text prefix
lead to more text. Unfolding the inequality `k` times bounds the straight-line mass from below
up to an error of `(15/16)^k` times `q` and the sum of the entries (`loSoundE_iter`), and
`k → ∞` gives `LoSoundN` (`loSoundN_of_slOk`).
-/

@[expose] public section

open scoped ENNReal
open Filter Topology

namespace Chaitin.U2

/-- The sub-solution check of a lower table: `16 · F(k) ≤ slNext F k` at every key. -/
def slOk (F : Array Nat) : Bool :=
  (List.range keyCount).all fun i => F.getD i 0 * 16 ≤ slNext F (PState.ofIdx i)

/-- Whether the symbol `c` after `s` keeps the text open. -/
def slKid (s : PState) (c : Code) : Bool :=
  match feed s c with
  | some t => t.finish.isNone
  | none => false

theorem start_halt_finish {s t : PState} (h : s.start 13 = some t) : t.finish.isNone = false := by
  simp only [PState.start, show ((13 : Code) : Nat) = 13 from rfl, ↓reduceIte,
    Option.some.injEq] at h
  subst h
  rfl

/-- `%` never keeps the text open. -/
theorem slKid_halt (s : PState) : slKid s 13 = false := by
  unfold slKid feed
  rcases hm : s.mode with _ | ⟨op, args, tok⟩ | bits
  · simp only
    cases h : s.start 13 with
    | none => rfl
    | some t => exact start_halt_finish h
  · simp only [Fin.isValue, Option.bind_eq_bind]
    cases hc : s.close with
    | none => rfl
    | some s' =>
      simp only [Option.bind_some]
      cases h : s'.start 13 with
      | none => rfl
      | some t => exact start_halt_finish h
  · rfl

theorem sum_kids_le (s : PState) (ε : ℝ≥0∞) :
    ((List.finRange 16).map fun c => if slKid s c then ε else 0).sum ≤ 15 * ε := by
  have h : ∀ c ∈ List.finRange 16, (if slKid s c then ε else 0) ≤ if c = 13 then 0 else ε := by
    intro c _
    by_cases hc : c = 13
    · subst hc; rw [slKid_halt]; simp
    · simp only [hc, ↓reduceIte]
      split <;> simp
  refine (List.sum_le_sum h).trans (le_of_eq ?_)
  simp [List.finRange_succ, Fin.ext_iff]
  ring

theorem slAt_le_sum (F : Array Nat) (s : PState) : slAt F s ≤ F.toList.sum ∨
    ∃ bits, s.mode = .data bits := by
  unfold slAt
  have gen : (match s.kidx with
      | some i => F.getD i 0
      | none => 0) ≤ F.toList.sum := by
    cases s.kidx with
    | none => exact Nat.zero_le _
    | some i =>
      change F.getD i 0 ≤ _
      rw [Array.getD_eq_getD_getElem?]
      cases h : F[i]? with
      | none => exact Nat.zero_le _
      | some x =>
        exact List.le_sum_of_mem (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h))
  rcases hs : s.mode with _ | ⟨op, args, tok⟩ | bits
  · exact .inl gen
  · cases op
    · exact .inl (Nat.zero_le _)
    all_goals exact .inl gen
  · exact .inr ⟨bits, rfl⟩

theorem slAt_mul_le_of_slOk {F : Array Nat} (hok : slOk F = true) {s : PState} (hwf : s.WF)
    (hm : ∀ bits, s.mode ≠ .data bits) : slAt F s * 16 ≤ slNext F s := by
  have gen : (match s.kidx with
      | some i => F.getD i 0
      | none => 0) * 16 ≤ slNext F s := by
    cases h : s.kidx with
    | none => simp
    | some i =>
      obtain ⟨hi, hk⟩ := PState.ofIdx_kidx h
      have := List.all_eq_true.mp hok i (List.mem_range.mpr hi)
      rw [← slNext_key F hwf, ← hk]
      simpa using this
  unfold slAt
  rcases hs : s.mode with _ | ⟨op, args, tok⟩ | bits
  · exact gen
  · cases op
    · simp
    all_goals exact gen
  · exact absurd hs (hm bits)

/-- `LoSoundN` up to `ε` times the weight of the prefix. -/
def LoSoundE (B : List Instr) (n q : Nat) (F : Array Nat) (ε : ℝ≥0∞) : Prop :=
  ∀ p s, OpenText p s → SLFrom B s → n ≤ s.nregs →
      weight p * ((q * slAt F s : Nat) : ℝ≥0∞) ≤ tailOf Halts p * (potD * potD) + weight p * ε

theorem loSoundE_base (B : List Instr) (n q : Nat) (F : Array Nat) :
    LoSoundE B n q F ((q * F.toList.sum : Nat) : ℝ≥0∞) := by
  intro p s ho _ _
  rcases slAt_le_sum F s with h | ⟨bits, h⟩
  · exact le_add_left (by gcongr)
  · exact absurd h (ho.mode_ne bits)

/-- **One symbol of a lower bound with an error**, the mirror of `le_tailOf_mul_of_codes`. -/
theorem le_tailOf_mul_add_of_codes {S : Word → Prop} {p : Word} {K v : ℝ≥0∞}
    (f g : Code → ℝ≥0∞)
    (htail : tailOf S p = ((List.finRange 16).map fun c => tailOf S (p ++ Code.toBits c)).sum)
    (hc : ∀ c, weight (p ++ c.toBits) * f c ≤
      tailOf S (p ++ c.toBits) * K + weight (p ++ c.toBits) * g c)
    (hsum : 16 * v ≤ ((List.finRange 16).map f).sum) :
    weight p * v ≤ tailOf S p * K + weight p * 2⁻¹ ^ 4 * ((List.finRange 16).map g).sum := by
  rw [htail, ← List.sum_map_mul_right, ← weight_mul_sum_codes, ← List.sum_map_add]
  calc weight p * v = weight p * 2⁻¹ ^ 4 * (16 * v) := (weight_mul_sixteen p v).symm
    _ ≤ weight p * 2⁻¹ ^ 4 * ((List.finRange 16).map f).sum := by gcongr
    _ = _ := (weight_mul_sum_codes p f).symm
    _ ≤ _ := List.sum_le_sum fun c _ => hc c

/-- One symbol: a sub-solution keeps the bound, with `15/16` of the error. -/
theorem loSoundE_step {B : List Instr} {n q : Nat} {F : Array Nat} (hq : QSound B n q)
    (hok : slOk F = true) {ε : ℝ≥0∞} (h : LoSoundE B n q F ε) :
    LoSoundE B n q F (2⁻¹ ^ 4 * (15 * ε)) := by
  intro p s ho hsl hn
  have hwf : s.WF := parse_wf ho.parse_eq
  by_cases heq : ∃ args tok, s.mode = .ops .eq args tok
  · obtain ⟨args, tok, he⟩ := heq
    have : slAt F s = 0 := by simp [slAt, he]
    simp [this]
  have hne : ∀ args tok, s.mode ≠ .ops .eq args tok := fun a t he => heq ⟨a, t, he⟩
  obtain ⟨R, hR, hRe⟩ := hsl
  have hc : ∀ c : Code, weight (p ++ c.toBits) *
      ((q * (match feed s c with | none => 0 | some t => slAt F t) : Nat) : ℝ≥0∞) ≤
      tailOf Halts (p ++ c.toBits) * (potD * potD) +
        weight (p ++ c.toBits) * (if slKid s c then ε else 0) := by
    intro c
    have hpc := ho.parse_code c
    unfold slKid
    cases hf : feed s c with
    | none => simp
    | some t =>
      rw [hf] at hpc
      simp only
      obtain ⟨⟨R0, hR0, hR0e⟩, hdata⟩ := feed_straight hf hne
      have hsl' : SLFrom B t := ⟨R0 ++ R, by rw [hR0, hR, List.append_assoc], fun i hi => by
        rcases List.mem_append.mp hi with hi | hi
        · exact hR0e i hi
        · exact hRe i hi⟩
      have hn' : n ≤ t.nregs := le_trans hn (feed_ext hf).2
      by_cases hd : ∃ bits, t.mode = .data bits
      · obtain ⟨bits, hb⟩ := hd
        have hb0 := hdata bits hb
        subst hb0
        exact le_add_right (slChild_data hq (by simpa using hpc) hf hb hsl' hn')
      · simp only [not_exists] at hd
        have hfin : t.finish = none := PState.finish_eq_none_iff.mpr hd
        simp only [hfin, Option.isNone_none, ↓reduceIte]
        exact h _ _ ⟨by simpa using hpc, hd⟩ hsl' hn'
  refine (le_tailOf_mul_add_of_codes _ _ (tailOf_eq_codes ho) hc ?_).trans ?_
  · have hcast : ((List.finRange 16).map fun c => ((q * (match feed s c with
        | none => 0 | some t => slAt F t) : Nat) : ℝ≥0∞)).sum = (q : ℝ≥0∞) * slNext F s := by
      rw [slNext, cast_foldr, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
      push_cast
      rfl
    rw [hcast]
    calc 16 * ((q * slAt F s : Nat) : ℝ≥0∞)
        = (q : ℝ≥0∞) * ((slAt F s * 16 : Nat) : ℝ≥0∞) := by push_cast; ring
      _ ≤ (q : ℝ≥0∞) * slNext F s := by
          gcongr; exact slAt_mul_le_of_slOk hok hwf ho.mode_ne
  · rw [mul_assoc (weight p)]
    gcongr
    exact sum_kids_le s ε

theorem loSoundE_iter {B : List Instr} {n q : Nat} {F : Array Nat} (hq : QSound B n q)
    (hok : slOk F = true) (k : Nat) :
    LoSoundE B n q F ((2⁻¹ ^ 4 * 15) ^ k * ((q * F.toList.sum : Nat) : ℝ≥0∞)) := by
  induction k with
  | zero => simpa using loSoundE_base B n q F
  | succ k ih =>
    have := loSoundE_step hq hok ih
    rwa [show (2⁻¹ ^ 4 * 15 : ℝ≥0∞) ^ (k + 1) * ((q * F.toList.sum : Nat) : ℝ≥0∞) =
      2⁻¹ ^ 4 * (15 * ((2⁻¹ ^ 4 * 15) ^ k * ((q * F.toList.sum : Nat) : ℝ≥0∞))) by ring]

/-- **A sub-solution bounds the straight-line mass** for every finished code `B`, register count
`n` and lower bound `q` on the halting mass of `B %`, as `slTable_loSoundN`. -/
theorem loSoundN_of_slOk {F : Array Nat} (hok : slOk F = true) {B : List Instr} {n q : Nat}
    (hq : QSound B n q) : LoSoundN B n q F := by
  intro p s ho hsl hn
  have hr : (2⁻¹ ^ 4 * 15 : ℝ≥0∞) < 1 := by
    rw [← ENNReal.inv_pow, mul_comm, ← div_eq_mul_inv, ENNReal.div_lt_iff (by simp) (by simp)]
    norm_num
  have ht : Tendsto (fun k : Nat => tailOf Halts p * (potD * potD) +
      weight p * ((2⁻¹ ^ 4 * 15 : ℝ≥0∞) ^ k * ((q * F.toList.sum : Nat) : ℝ≥0∞))) atTop
      (𝓝 (tailOf Halts p * (potD * potD) + weight p * (0 * ((q * F.toList.sum : Nat) : ℝ≥0∞)))) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_iff.mpr hr)
        (.inr (ENNReal.natCast_ne_top _))) (.inr (by simp [weight])))
  simp only [zero_mul, mul_zero, add_zero] at ht
  exact ge_of_tendsto' ht fun k => loSoundE_iter hq hok k p s ho hsl hn

end Chaitin.U2
