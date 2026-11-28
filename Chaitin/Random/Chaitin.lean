import Chaitin.Random.Defs

/-!
# Chaitin's lower bound `K(Ω↾n) ≥ n − c`

`haltReg s w` is register `a` when `w` halts at step `s + 1`, and `none` otherwise. Everything
in this file assumes only that `haltReg` is computable (`hU : Computable₂ haltReg`); that is
proved in `Chaitin.Random.Computable`.

The machine `chaitinM` reads a program `x` for `U` and runs it. When `U x = encode p`, with
`n = |p|` and `A = val p`, it enumerates the halting words until their mass reaches
`(A − 1)/2ⁿ`. If `p = Ω↾n`, then `A ≤ 2ⁿ Ω < A + 1`, the search stops, and at that point every
halting word of length `< n` has been found: a missing one would add at least `2/2ⁿ`. The
machine then outputs a number bigger than every output of those words, which therefore has
no `U`-program shorter than `n`. Its domain is inside the domain of `U`, so it is prefix-free,
and `K_invariance` gives `n ≤ K_U(Ω↾n) + c`.
-/

open scoped ENNReal

namespace Chaitin.Random

open Chaitin Chaitin.Universal

/-! ## Halting with a register value -/

/-- Register `a`, if `w` halts at step `s + 1`. -/
def haltReg (s : ℕ) (w : Word) : Option ℕ :=
  match decode w with
  | some (P, d) =>
    match run P s (P.start d) with
    | .next c => if Chaitin.step P c = .halt then some (c.get 0) else none
    | _ => none
  | none => none

theorem haltReg_eq_some {s : ℕ} {w : Word} {y : ℕ} : haltReg s w = some y ↔
    ∃ P d, decode w = some (P, d) ∧ ∃ c, run P s (P.start d) = .next c ∧
      Chaitin.step P c = .halt ∧ c.get 0 = y := by
  unfold haltReg
  constructor
  · intro h
    split at h
    · next P d hd =>
      split at h
      · next c hc =>
        split at h
        · next hs => exact ⟨P, d, hd, c, hc, hs, Option.some.inj h⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨P, d, hd, c, hc, hs, rfl⟩
    simp [hd, hc, hs]

theorem haltsWith_iff {w : Word} {y : ℕ} : HaltsWith w y ↔ ∃ s, haltReg s w = some y := by
  simp only [HaltsWith, haltReg_eq_some]
  constructor
  · rintro ⟨P, d, hd, n, c, h1, h2, h3⟩; exact ⟨n, P, d, hd, c, h1, h2, h3⟩
  · rintro ⟨n, P, d, hd, c, h1, h2, h3⟩; exact ⟨P, d, hd, n, c, h1, h2, h3⟩

theorem haltReg_unique {s s' : ℕ} {w : Word} {y y' : ℕ} (h : haltReg s w = some y)
    (h' : haltReg s' w = some y') : s = s' ∧ y = y' := by
  obtain ⟨P, d, hd, c, hc, hs, rfl⟩ := haltReg_eq_some.1 h
  obtain ⟨P', d', hd', c', hc', hs', rfl⟩ := haltReg_eq_some.1 h'
  rw [hd] at hd'; cases hd'
  have hh : run P (s + 1) (P.start d) = .halt := by rw [run_add, hc]; simp [run, hs]
  have hh' : run P (s' + 1) (P.start d) = .halt := by rw [run_add, hc']; simp [run, hs']
  refine ⟨?_, by rw [halt_config_unique hc hs hc' hs']⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have := run_stopped (by simp) hh (show s + 1 ≤ s' by omega)
    rw [hc'] at this; cases this
  · have := run_stopped (by simp) hh' (show s' + 1 ≤ s by omega)
    rw [hc] at this; cases this

theorem run_halt_split {P : Program} : ∀ n c, run P n c = .halt →
    ∃ k c', k < n ∧ run P k c = .next c' ∧ Chaitin.step P c' = .halt
  | 0, c, h => by simp [run] at h
  | n + 1, c, h => by
    simp only [run] at h
    cases hs : Chaitin.step P c with
    | next c1 =>
      rw [hs] at h
      obtain ⟨k, c', hk, h1, h2⟩ := run_halt_split n c1 h
      exact ⟨k + 1, c', by omega, by simp [run, hs, h1], h2⟩
    | halt => exact ⟨0, c, by omega, rfl, hs⟩
    | fatal => rw [hs] at h; cases h
    | eof => rw [hs] at h; cases h

theorem halts_iff {w : Word} : Halts w ↔ ∃ s y, haltReg s w = some y := by
  constructor
  · rintro ⟨P, d, hd, n, hn⟩
    obtain ⟨k, c, -, hk, hs⟩ := run_halt_split n _ hn
    exact ⟨k, c.get 0, haltReg_eq_some.2 ⟨P, d, hd, c, hk, hs, rfl⟩⟩
  · rintro ⟨s, y, h⟩
    obtain ⟨P, d, hd, c, hc, hs, -⟩ := haltReg_eq_some.1 h
    exact ⟨P, d, hd, s + 1, by rw [run_add, hc]; simp [run, hs]⟩

theorem _root_.Chaitin.Universal.HaltsWith.halts {w : Word} {y : ℕ} (h : HaltsWith w y) : Halts w := by
  obtain ⟨s, hs⟩ := haltsWith_iff.1 h
  exact halts_iff.2 ⟨s, y, hs⟩

/-! ## `outVal` as a recursion on numbers -/

/-- `outVal m`, computed digit by digit. -/
def ov (m : ℕ) : ℕ := if m = 0 then 2 else (3 + m % 2) + 128 * ov (m / 2)
decreasing_by omega

theorem ov_eq (m : ℕ) : ov m = if m = 0 then 2 else (3 + m % 2) + 128 * ov (m / 2) := by
  rw [ov]

theorem enc_bits (l : List Bool) :
    TM2C.enc symΓ (l.map bitΓ ++ [Turing.PartrecToTM2.Γ'.cons]) =
      l.foldr (fun b v => (if b then 4 else 3) + 128 * v) 2 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, List.cons_append, List.foldr_cons, TM2C.enc, ih]
    cases b <;> rfl

theorem outVal_eq_ov (m : ℕ) : outVal m = ov m := by
  rw [outVal, show Turing.PartrecToTM2.trList [m] =
      Turing.PartrecToTM2.trNat m ++ [Turing.PartrecToTM2.Γ'.cons] by
    simp [Turing.PartrecToTM2.trList], trNat_eq, enc_bits]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [ov_eq]
    by_cases h0 : m = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]; rw [← ih (m / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm
      · have hk : m / 2 ≠ 0 := by omega
        have : m = 2 * (m / 2) := by omega
        conv_lhs => rw [this, Nat.bit0_bits _ hk]
        simp [hm]
      · have : m = 2 * (m / 2) + 1 := by omega
        conv_lhs => rw [this, Nat.bit1_bits]
        simp [hm]

theorem lt_ov (m : ℕ) : m < ov m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [ov_eq]
    by_cases h0 : m = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have := ih (m / 2) (by omega)
      omega

theorem ov_primrec : Primrec ov := by
  have hg : Primrec₂ fun (_ : Unit) (L : List ℕ) =>
      if L.length = 0 then some 2 else (L[L.length / 2]?).map fun v => 3 + L.length % 2 + 128 * v :=
    Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 0))
      (Primrec.const _)
      (Primrec.option_map
        (Primrec.list_getElem?.comp Primrec.snd
          (Primrec.nat_div.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 2)))
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.const 3)
            (Primrec.nat_mod.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
              (Primrec.const 2)))
          (Primrec.nat_mul.comp (Primrec.const 128) Primrec.snd)).to₂)
  have := Primrec.nat_strong_rec (fun (_ : Unit) n => ov n) hg fun _ n => by
    simp only [List.length_map, List.length_range]
    by_cases h0 : n = 0
    · subst h0; simp [ov_eq]
    · rw [ov_eq n]; simp only [h0, ↓reduceIte]
      rw [List.getElem?_map, List.getElem?_range (by omega)]
      simp
  exact this.comp (Primrec.const ()) Primrec.id

/-! ## `U` is partial computable -/

theorem Uf_eq (w : Word) : Uf w = (Nat.rfindOpt fun s => haltReg s w).bind
    fun r => Nat.rfind fun m => Part.some (decide (ov m = r)) := by
  refine Part.ext fun m => ?_
  rw [mem_Uf, Part.mem_bind_iff]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := haltsWith_iff.1 h
    obtain ⟨r, hr⟩ := Part.dom_iff_mem.1 ((Nat.rfindOpt_dom (f := fun s => haltReg s w)).2 ⟨s, outVal m, hs⟩)
    obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec hr
    obtain ⟨-, rfl⟩ := haltReg_unique hs hs'
    refine ⟨outVal m, hr, ?_⟩
    obtain ⟨k, hk, -⟩ := Nat.rfind_min' (p := fun k => decide (ov k = outVal m)) (m := m)
      (by simp [outVal_eq_ov])
    have hspec := of_decide_eq_true (Part.mem_some_iff.1 (Nat.rfind_spec hk)).symm
    rw [← outVal_eq_ov] at hspec
    obtain rfl := outVal_injective hspec
    exact hk
  · rintro ⟨r, hr, hm⟩
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hr
    have hspec := of_decide_eq_true (Part.mem_some_iff.1 (Nat.rfind_spec hm)).symm
    rw [outVal_eq_ov, hspec]
    exact haltsWith_iff.2 ⟨s, hs⟩

theorem Uf_partrec (hU : Computable₂ haltReg) : Partrec Uf := by
  have hfun : Uf = fun w => (Nat.rfindOpt fun s => haltReg s w).bind
      fun r => Nat.rfind fun m => Part.some (decide (ov m = r)) := funext Uf_eq
  rw [hfun]
  refine (Partrec.rfindOpt (hU.comp Computable.snd Computable.fst).to₂).bind ?_
  refine Partrec.rfind ?_
  have h : Computable₂ fun (a : Word × ℕ) (m : ℕ) => decide (ov m = a.2) :=
    (Primrec.eq.comp (ov_primrec.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)).decide.to_comp
  exact h.partrec₂

theorem Uf_dom_halts {w : Word} (h : (Uf w).Dom) : Halts w := by
  obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 h
  exact HaltsWith.halts (mem_Uf.1 hm)

/-! ## Enumerating the halting words -/

/-- The words with code `< s` that halt within `s` steps. -/
def found (s : ℕ) : List Word :=
  (List.range s).filterMap fun k => (Encodable.decode₂ Word k).bind fun w =>
    bif (List.range s).any (fun j => (haltReg j w).isSome) then some w else none

theorem mem_found {s : ℕ} {w : Word} :
    w ∈ found s ↔ Encodable.encode w < s ∧ ∃ j < s, (haltReg j w).isSome := by
  simp only [found, List.mem_filterMap, List.mem_range, Option.bind_eq_some_iff,
    Encodable.decode₂_eq_some, List.any_eq_true, Bool.cond_eq_ite]
  constructor
  · rintro ⟨k, hk, w', rfl, h⟩
    split at h
    · next hj =>
      cases h
      obtain ⟨j, hj, hj'⟩ := hj
      exact ⟨hk, j, hj, hj'⟩
    · cases h
  · rintro ⟨hk, j, hj, hj'⟩
    refine ⟨_, hk, w, rfl, ?_⟩
    have hc : ∃ x < s, (haltReg x w).isSome = true := ⟨j, hj, hj'⟩
    simp [hc]

theorem nodup_found (s : ℕ) : (found s).Nodup := by
  refine List.Nodup.filterMap ?_ (List.nodup_range)
  intro a a' b hb hb'
  simp only [Option.mem_def, Option.bind_eq_some_iff, Encodable.decode₂_eq_some, Bool.cond_eq_ite] at hb hb'
  obtain ⟨w, rfl, h⟩ := hb
  obtain ⟨w', rfl, h'⟩ := hb'
  split at h <;> split at h' <;> cases h <;> cases h'
  rfl

theorem halts_of_mem_found {s : ℕ} {w : Word} (h : w ∈ found s) : Halts w := by
  obtain ⟨-, j, -, hj⟩ := mem_found.1 h
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hj
  exact halts_iff.2 ⟨j, y, hy⟩

theorem length_lt_of_mem_found {s : ℕ} {w : Word} (h : w ∈ found s) : w.length < s :=
  lt_of_le_of_lt (Encodable.length_le_encode w) (mem_found.1 h).1

/-- `2ˢ` times the mass of `found s`. -/
def massN (s : ℕ) : ℕ := ((found s).map fun w => 2 ^ (s - w.length)).sum

theorem massN_eq (s : ℕ) :
    (massN s : ℝ≥0∞) = 2 ^ s * ∑ w ∈ (found s).toFinset, weight w := by
  rw [List.sum_toFinset _ (nodup_found s), ← List.sum_map_mul_left, massN, Nat.cast_list_sum,
    List.map_map]
  congr 1
  refine List.map_congr_left fun w hw => ?_
  have hl := length_lt_of_mem_found hw
  simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat, weight]
  rw [show s = (s - w.length) + w.length by omega, pow_add, Nat.add_sub_cancel, mul_assoc,
    pow_mul_inv_pow, mul_one]

theorem mass_le_omega (s : ℕ) : ∑ w ∈ (found s).toFinset, weight w ≤ Ω :=
  weight_le_omega_of_finset _ fun _ hw => halts_of_mem_found (List.mem_toFinset.1 hw)

theorem mem_found_of_halts {w : Word} (h : Halts w) : ∃ t, ∀ s ≥ t, w ∈ found s := by
  obtain ⟨j, y, hj⟩ := halts_iff.1 h
  refine ⟨Encodable.encode w + j + 1, fun s hs => mem_found.2 ⟨by omega, j, by omega, ?_⟩⟩
  simp [hj]

theorem exists_bound {α : Type*} (G : Finset α) (P : α → ℕ → Prop)
    (h : ∀ a ∈ G, ∃ t, ∀ s ≥ t, P a s) : ∃ t, ∀ a ∈ G, ∀ s ≥ t, P a s := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a G _ ih =>
    obtain ⟨t, ht⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    obtain ⟨t', ht'⟩ := h a (Finset.mem_insert_self a G)
    refine ⟨max t t', fun b hb s hs => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact ht' s (le_of_max_le_right hs)
    · exact ht b hb s (le_of_max_le_left hs)

/-! ## The machine -/

/-- Stage `s` is late enough: `s ≥ n` and the mass found is at least `(A − 1)/2ⁿ`. -/
def stageOK (n A s : ℕ) : Bool := decide (n ≤ s) && decide ((A - 1) * 2 ^ s ≤ massN s * 2 ^ n)

/-- The sum of the halting registers of the words of length `< n` found at stage `s`. -/
def outs (n s : ℕ) : ℕ :=
  ((found s).map fun w =>
    bif decide (w.length < n) then ((List.range s).filterMap fun j => haltReg j w).sum
    else 0).sum

/-- The word coded by `y` (or `[]`). -/
def wordOf (y : ℕ) : Word := (Encodable.decode (α := Word) y).getD []

/-- On a code of `p`, search for a late enough stage and output `outs + 1`. -/
noncomputable def chaitinG (y : ℕ) : Part ℕ :=
  (Nat.rfind fun s => Part.some (stageOK (wordOf y).length (val (wordOf y)) s)).map
    fun s => outs (wordOf y).length s + 1

/-- Run `U`, then `chaitinG`. -/
noncomputable def chaitinM (x : Word) : Part ℕ := (Uf x).bind chaitinG

theorem val_primrec : Primrec val :=
  Primrec.list_foldl Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
      ((Primrec.dom_bool Bool.toNat).comp (Primrec.snd.comp Primrec.snd))).to₂

theorem nat_pow_primrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem chaitinM_prefixFree : PrefixFree fun x => (chaitinM x).Dom := by
  intro u v hu huv
  exact halts_prefixFree u v (Uf_dom_halts (Part.Dom.of_bind hu))
    (Uf_dom_halts (Part.Dom.of_bind huv))

theorem wordOf_primrec : Primrec wordOf :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

section Computability

variable (hU : Primrec₂ haltReg)
include hU

theorem found_primrec : Primrec found := by
  refine Primrec.listFilterMap Primrec.list_range ?_
  refine Primrec.option_bind (Primrec.decode₂.comp Primrec.snd) ?_
  refine Primrec.cond ?_ (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.list_any (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.option_isSome.comp (hU.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂

theorem massN_primrec : Primrec massN :=
  Primrec.list_sum (Primrec.list_map (found_primrec hU)
    (nat_pow_primrec.comp (Primrec.const 2)
      (Primrec.nat_sub.comp Primrec.fst (Primrec.list_length.comp Primrec.snd))).to₂)

theorem stageOK_primrec : Primrec fun p : (ℕ × ℕ) × ℕ => stageOK p.1.1 p.1.2 p.2 := by
  unfold stageOK
  refine Primrec.and.comp
    (Primrec.nat_le.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).decide
    (Primrec.nat_le.comp
      (Primrec.nat_mul.comp (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1))
        (nat_pow_primrec.comp (Primrec.const 2) Primrec.snd))
      (Primrec.nat_mul.comp ((massN_primrec hU).comp Primrec.snd)
        (nat_pow_primrec.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst)))).decide

theorem outs_primrec : Primrec₂ outs := by
  refine Primrec.list_sum (Primrec.list_map ((found_primrec hU).comp Primrec.snd) ?_)
  refine Primrec.cond
    (Primrec.nat_lt.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)).decide ?_ (Primrec.const 0)
  exact Primrec.list_sum (Primrec.listFilterMap
    (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst))
    (hU.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂)

theorem chaitinG_partrec : Partrec chaitinG := by
  have hw := wordOf_primrec
  refine Partrec.map (Partrec.rfind ?_) ?_
  · have h : Computable₂ fun (y s : ℕ) => stageOK (wordOf y).length (val (wordOf y)) s :=
      ((stageOK_primrec hU).comp
        (Primrec.pair (Primrec.pair (Primrec.list_length.comp (hw.comp Primrec.fst))
          (val_primrec.comp (hw.comp Primrec.fst))) Primrec.snd)).to_comp
    exact h.partrec₂
  · exact (Primrec.succ.comp ((outs_primrec hU).comp
      (Primrec.list_length.comp (hw.comp Primrec.fst)) Primrec.snd)).to_comp.to₂

theorem chaitinM_partrec : Partrec chaitinM :=
  (Uf_partrec hU.to_comp).bind ((chaitinG_partrec hU).comp Computable.snd).to₂

end Computability

/-! ## The argument -/

theorem two_pow_ne_zero (n : ℕ) : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
theorem two_pow_ne_top (n : ℕ) : (2 : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)

/-- The stage test in `ℝ≥0∞`. -/
theorem stageOK_iff {n A s : ℕ} : stageOK n A s = true ↔
    n ≤ s ∧ ((A - 1 : ℕ) : ℝ≥0∞) ≤ (∑ w ∈ (found s).toFinset, weight w) * 2 ^ n := by
  simp only [stageOK, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr Iff.rfl ?_
  rw [← Nat.cast_le (α := ℝ≥0∞), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, massN_eq, mul_assoc, mul_comm ((A - 1 : ℕ) : ℝ≥0∞),
    ENNReal.mul_le_mul_iff_right (two_pow_ne_zero s) (two_pow_ne_top s)]

/-- At a late enough stage for `Ω↾n`, every halting word shorter than `n` has been found. -/
theorem complete {n s : ℕ} (hs : stageOK n (ΩA n) s = true) {w : Word} (hw : Halts w)
    (hlen : w.length < n) : w ∈ found s := by
  classical
  by_contra hnot
  obtain ⟨-, hmass⟩ := stageOK_iff.1 hs
  have hF : ∑ v ∈ insert w (found s).toFinset, weight v ≤ Ω :=
    weight_le_omega_of_finset _ fun v hv => by
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hw
      · exact halts_of_mem_found (List.mem_toFinset.1 hv)
  rw [Finset.sum_insert (by simpa using hnot)] at hF
  have hww : (2 : ℝ≥0∞) ≤ weight w * 2 ^ n := by
    rw [weight, show n = (n - w.length) + w.length by omega, pow_add, mul_comm, mul_assoc,
      pow_mul_inv_pow, mul_one]
    calc (2 : ℝ≥0∞) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (n - w.length) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : (((ΩA n - 1 : ℕ) : ℝ≥0∞)) + 2 ≤ Ω * 2 ^ n :=
    calc _ ≤ (∑ v ∈ (found s).toFinset, weight v) * 2 ^ n + weight w * 2 ^ n := add_le_add hmass hww
      _ = (weight w + ∑ v ∈ (found s).toFinset, weight v) * 2 ^ n := by ring
      _ ≤ Ω * 2 ^ n := by gcongr
  have h2 : ((ΩA n : ℕ) : ℝ≥0∞) + 1 ≤ ((ΩA n - 1 : ℕ) : ℝ≥0∞) + 2 := by
    rw [show (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) by norm_num, show (1 : ℝ≥0∞) = ((1 : ℕ) : ℝ≥0∞) by
      norm_num, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_le]
    omega
  exact absurd (lt_ΩA n) (not_lt.2 (h2.trans h1))

/-- A late enough stage exists. -/
theorem exists_stage (n : ℕ) : ∃ s, stageOK n (ΩA n) s = true := by
  classical
  by_cases hA : ΩA n = 0
  · exact ⟨n, stageOK_iff.2 ⟨le_rfl, by simp [hA]⟩⟩
  have hlt : ((ΩA n - 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ n <
      ∑' w, (if Halts w then weight w else 0) := by
    have hΩ : ∑' w, (if Halts w then weight w else 0) = Ω := by simp [Ω, tail]
    rw [hΩ]
    have h1 : ((ΩA n - 1 : ℕ) : ℝ≥0∞) < Ω * 2 ^ n := by
      refine lt_of_lt_of_le ?_ (ΩA_le n)
      exact_mod_cast (by omega : ΩA n - 1 < ΩA n)
    calc ((ΩA n - 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ n < Ω * 2 ^ n * 2⁻¹ ^ n :=
          (ENNReal.mul_lt_mul_iff_left (by simp) (by simp)).2 h1
      _ = Ω := by rw [mul_assoc, pow_mul_inv_pow, mul_one]
  rw [tsum_eq_iSup_sum, lt_iSup_iff] at hlt
  obtain ⟨G, hG⟩ := hlt
  obtain ⟨t, ht⟩ := exists_bound (G.filter Halts) (fun w s => w ∈ found s)
    fun w hw => mem_found_of_halts (Finset.mem_filter.1 hw).2
  refine ⟨max n t, stageOK_iff.2 ⟨le_max_left _ _, ?_⟩⟩
  have hsub : ∑ w ∈ G, (if Halts w then weight w else 0) ≤
      ∑ w ∈ (found (max n t)).toFinset, weight w := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset fun w hw => List.mem_toFinset.2 ?_
    exact ht w hw _ (le_max_right _ _)
  have := hG.le.trans hsub
  calc ((ΩA n - 1 : ℕ) : ℝ≥0∞) = ((ΩA n - 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ n * 2 ^ n := by
        rw [mul_assoc, mul_comm (2⁻¹ ^ n), pow_mul_inv_pow, mul_one]
    _ ≤ _ := by gcongr

/-- The output at a late enough stage has no `U`-program shorter than `n`. -/
theorem le_length_of_mem {n s : ℕ} (hs : stageOK n (ΩA n) s = true) {w : Word}
    (hw : outs n s + 1 ∈ Uf w) : n ≤ w.length := by
  by_contra hlen
  push Not at hlen
  have hwith := mem_Uf.1 hw
  have hfound := complete hs hwith.halts hlen
  obtain ⟨j, hj⟩ := haltsWith_iff.1 hwith
  obtain ⟨-, j', hj', hsome⟩ := mem_found.1 hfound
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨rfl, -⟩ := haltReg_unique hj hy
  have hin : outVal (outs n s + 1) ≤ ((List.range s).filterMap fun j => haltReg j w).sum :=
    List.le_sum_of_mem (List.mem_filterMap.2 ⟨j, List.mem_range.2 hj', hj⟩)
  have hout : ((List.range s).filterMap fun j => haltReg j w).sum ≤ outs n s := by
    refine List.le_sum_of_mem (List.mem_map.2 ⟨w, hfound, ?_⟩)
    simp [hlen]
  have := lt_ov (outs n s + 1)
  rw [← outVal_eq_ov] at this
  omega

theorem n_le_K (n : ℕ) : ∃ z, z ∈ chaitinG (Encodable.encode (Ωpre n)) ∧ (n : ℕ∞) ≤ K Uf z := by
  have hword : wordOf (Encodable.encode (Ωpre n)) = Ωpre n := by
    simp [wordOf, Encodable.encodek]
  obtain ⟨s0, hs0⟩ := exists_stage n
  have hdom : (Nat.rfind fun s => Part.some (stageOK n (ΩA n) s)).Dom :=
    Nat.rfind_dom.2 ⟨s0, by simpa using hs0, fun {_} _ => trivial⟩
  obtain ⟨s, hs⟩ := Part.dom_iff_mem.1 hdom
  have hspec : stageOK n (ΩA n) s = true := by simpa using Nat.rfind_spec hs
  refine ⟨outs n s + 1, ?_, ?_⟩
  · rw [chaitinG, hword, show (Ωpre n).length = n from length_prefixOf _ _, val_Ωpre]
    exact Part.mem_map _ hs
  · refine le_iInf₂ fun w hw => ?_
    exact_mod_cast le_length_of_mem hspec hw

/-- **Chaitin's theorem**, assuming `haltReg` is primitive recursive: the first `n` bits of `Ω`
have prefix complexity at least `n − c`. -/
theorem chaitin_of (hU : Primrec₂ haltReg) :
    ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K Uf (Encodable.encode (Ωpre n)) + c := by
  obtain ⟨σ, hσ⟩ := K_invariance chaitinM (chaitinM_partrec hU) chaitinM_prefixFree
  refine ⟨7 * σ.length, fun n => ?_⟩
  obtain ⟨z, hz, hK⟩ := n_le_K n
  unfold Chaitin.Universal.K at ⊢
  rw [ENat.iInf₂_add]
  refine le_iInf₂ fun x hx => ?_
  have hxz : z ∈ chaitinM x := Part.mem_bind_iff.2 ⟨_, hx, hz⟩
  calc (n : ℕ∞) ≤ K Uf z := hK
    _ ≤ K chaitinM z + (7 * σ.length : ℕ) := by exact_mod_cast hσ z
    _ ≤ x.length + (7 * σ.length : ℕ) := by
        gcongr
        exact iInf₂_le x hxz

end Chaitin.Random
