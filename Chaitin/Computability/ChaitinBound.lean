import Mathlib.Computability.PartrecCode
import Chaitin.Computability.Random
import Chaitin.Computability.Primrec

/-!
# Chaitin's lower bound `K(Ω↾n) ≥ n − c`

The bound holds for every `UniversalMachine M` (`UniversalMachine.chaitin`). The same search also
shows `ΩOf M < 1` (`UniversalMachine.omega_lt_one`), which the bound needs. A code for `M` runs it for a bounded number of steps (`UniversalMachine.out`),
which enumerates its domain.

The machine `chaitinM` reads a program `x` for `M` and runs it. When `M x = encode p`, with
`n = |p|` and `A = val p`, it enumerates the halting words until their mass reaches
`(A − 1)/2ⁿ`. If `p = Ω↾n`, then `A ≤ 2ⁿ Ω < A + 1`, the search stops, and at that point every
halting word of length `< n` has been found: a missing one would add at least `2/2ⁿ`. The
machine then outputs a number bigger than every output of those words, which therefore has
no `M`-program shorter than `n`. Its domain is inside the domain of `M`, so it is prefix-free,
and invariance gives `n ≤ K_M(Ω↾n) + c`.
-/

open scoped ENNReal

namespace Chaitin.Random

open Chaitin Chaitin.Universal

/-- The word coded by `y` (or `[]`). -/
def wordOf (y : ℕ) : List Bool := (Encodable.decode (α := List Bool) y).getD []

theorem wordOf_primrec : Primrec wordOf :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

theorem val_primrec : Primrec val :=
  Primrec.list_foldl Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
      ((Primrec.dom_bool Bool.toNat).comp (Primrec.snd.comp Primrec.snd))).to₂

/-- `x` is `1ᵐ0` for some `m`. -/
def isUnary (x : List Bool) : Bool :=
  decide (x = (List.range (x.length - 1)).map (fun _ => true) ++ [false])

theorem isUnary_primrec : Primrec isUnary :=
  (Primrec.eq.comp Primrec.id (Primrec.list_append.comp
    (Primrec.list_map (Primrec.list_range.comp
      (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1)))
      (Primrec.const true).to₂) (Primrec.const [false]))).decide

theorem isUnary_replicate (m : ℕ) : isUnary (List.replicate m true ++ [false]) = true := by
  simp [isUnary, List.map_const']

theorem isUnary_prefixFree : PrefixFree fun x => isUnary x = true := by
  intro u v hu huv
  simp only [isUnary, decide_eq_true_eq] at hu huv
  rcases List.eq_nil_or_concat v with rfl | ⟨L, b, rfl⟩
  · rfl
  · rw [List.concat_eq_append] at huv ⊢
    have h1 := congrArg (List.count false) hu
    have h2 := congrArg (List.count false) huv
    rw [← List.append_assoc] at huv
    obtain ⟨-, hb⟩ := List.append_inj' huv rfl
    simp only [List.cons.injEq, and_true] at hb
    subst hb
    simp [List.count_append, List.map_const', List.count_replicate] at h1 h2
    omega

namespace UniversalMachine

variable {M : List Bool →. ℕ} (hM : UniversalMachine M)
include hM

theorem omega_ne_top : ΩOf M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hM.omega_le_one

/-! ## Running the machine for a bounded time -/

/-- A code for `M`. -/
noncomputable def code : Nat.Partrec.Code :=
  Classical.choose (Nat.Partrec.Code.exists_code.1 hM.partrec)

theorem code_eval (w : List Bool) : hM.code.eval (Encodable.encode w) = M w := by
  have h := Classical.choose_spec (Nat.Partrec.Code.exists_code.1 hM.partrec)
  unfold code
  rw [h]
  simp only [Encodable.encodek, Part.coe_some, Part.bind_some]
  exact Part.map_id' (fun _ => rfl) _

/-- The output of `M` on `w`, if it is computed within `s` steps. -/
noncomputable def out (s : ℕ) (w : List Bool) : Option ℕ :=
  Nat.Partrec.Code.evaln s hM.code (Encodable.encode w)

theorem out_sound {s : ℕ} {w : List Bool} {y : ℕ} (h : hM.out s w = some y) : y ∈ M w := by
  have := Nat.Partrec.Code.evaln_sound h
  rwa [code_eval] at this

theorem out_complete {w : List Bool} {y : ℕ} (h : y ∈ M w) : ∃ s, hM.out s w = some y := by
  rw [← hM.code_eval] at h
  exact Nat.Partrec.Code.evaln_complete.1 h

theorem out_primrec : Primrec₂ hM.out :=
  Nat.Partrec.Code.primrec_evaln.comp (Primrec.pair (Primrec.pair Primrec.fst (Primrec.const _))
    (Primrec.encode.comp Primrec.snd))

theorem dom_iff {w : List Bool} : (M w).Dom ↔ ∃ s, (hM.out s w).isSome := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 h
    obtain ⟨s, hs⟩ := hM.out_complete hy
    exact ⟨s, by simp [hs]⟩
  · rintro ⟨s, hs⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
    exact Part.dom_iff_mem.2 ⟨y, hM.out_sound hy⟩

/-! ## Enumerating the halting words -/

/-- The words with code `< s` that halt within `s` steps. -/
noncomputable def found (s : ℕ) : List (List Bool) :=
  (List.range s).filterMap fun k => (Encodable.decode₂ (List Bool) k).bind fun w =>
    bif (List.range s).any (fun j => (hM.out j w).isSome) then some w else none

theorem mem_found {s : ℕ} {w : List Bool} :
    w ∈ hM.found s ↔ Encodable.encode w < s ∧ ∃ j < s, (hM.out j w).isSome := by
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
    have hc : ∃ x < s, (hM.out x w).isSome = true := ⟨j, hj, hj'⟩
    simp [hc]

theorem nodup_found (s : ℕ) : (hM.found s).Nodup := by
  refine List.Nodup.filterMap ?_ (List.nodup_range)
  intro a a' b hb hb'
  simp only [Option.mem_def, Option.bind_eq_some_iff, Encodable.decode₂_eq_some, Bool.cond_eq_ite] at hb hb'
  obtain ⟨w, rfl, h⟩ := hb
  obtain ⟨w', rfl, h'⟩ := hb'
  split at h <;> split at h' <;> cases h <;> cases h'
  rfl

theorem halts_of_mem_found {s : ℕ} {w : List Bool} (h : w ∈ hM.found s) : (M w).Dom := by
  obtain ⟨-, j, -, hj⟩ := hM.mem_found.1 h
  exact hM.dom_iff.2 ⟨j, hj⟩

theorem length_lt_of_mem_found {s : ℕ} {w : List Bool} (h : w ∈ hM.found s) : w.length < s :=
  lt_of_le_of_lt (Encodable.length_le_encode w) (hM.mem_found.1 h).1

/-- `2ˢ` times the mass of `found s`. -/
noncomputable def massN (s : ℕ) : ℕ := ((hM.found s).map fun w => 2 ^ (s - w.length)).sum

theorem massN_eq (s : ℕ) :
    (hM.massN s : ℝ≥0∞) = 2 ^ s * ∑ w ∈ (hM.found s).toFinset, weight w := by
  rw [List.sum_toFinset _ (hM.nodup_found s), ← List.sum_map_mul_left, massN, Nat.cast_list_sum,
    List.map_map]
  congr 1
  refine List.map_congr_left fun w hw => ?_
  have hl := hM.length_lt_of_mem_found hw
  simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat, weight]
  exact (two_pow_mul_inv_pow hl.le).symm

theorem mem_found_of_halts {w : List Bool} (h : (M w).Dom) : ∃ t, ∀ s ≥ t, w ∈ hM.found s := by
  obtain ⟨j, hj⟩ := hM.dom_iff.1 h
  exact ⟨Encodable.encode w + j + 1, fun s hs => hM.mem_found.2 ⟨by omega, j, by omega, hj⟩⟩

/-! ## The machine -/

/-- Stage `s` is late enough: `s ≥ n` and the mass found is at least `(A − 1)/2ⁿ`. -/
noncomputable def stageOK (n A s : ℕ) : Bool :=
  decide (n ≤ s) && decide ((A - 1) * 2 ^ s ≤ hM.massN s * 2 ^ n)

/-- The sum of the outputs of the words of length `< n` found at stage `s`. -/
noncomputable def outs (n s : ℕ) : ℕ :=
  ((hM.found s).map fun w =>
    bif decide (w.length < n) then ((List.range s).filterMap fun j => hM.out j w).sum
    else 0).sum

/-- On a code of `p`, search for a late enough stage and output `outs + 1`. -/
noncomputable def chaitinG (y : ℕ) : Part ℕ :=
  (Nat.rfind fun s => Part.some (hM.stageOK (wordOf y).length (val (wordOf y)) s)).map
    fun s => hM.outs (wordOf y).length s + 1

/-- Run `M`, then `chaitinG`. -/
noncomputable def chaitinM (x : List Bool) : Part ℕ := (M x).bind hM.chaitinG

theorem chaitinM_prefixFree : PrefixFree fun x => (hM.chaitinM x).Dom := by
  intro u v hu huv
  exact hM.prefixFree u v (Part.Dom.of_bind hu) (Part.Dom.of_bind huv)

theorem found_primrec : Primrec hM.found := by
  refine Primrec.listFilterMap Primrec.list_range ?_
  refine Primrec.option_bind (Primrec.decode₂.comp Primrec.snd) ?_
  refine Primrec.cond ?_ (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.list_any (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.option_isSome.comp
      (hM.out_primrec.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂

theorem massN_primrec : Primrec hM.massN :=
  Primrec.list_sum (Primrec.list_map hM.found_primrec
    (Primrec.nat_pow.comp (Primrec.const 2)
      (Primrec.nat_sub.comp Primrec.fst (Primrec.list_length.comp Primrec.snd))).to₂)

theorem stageOK_primrec : Primrec fun p : (ℕ × ℕ) × ℕ => hM.stageOK p.1.1 p.1.2 p.2 := by
  unfold stageOK
  refine Primrec.and.comp
    (Primrec.nat_le.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).decide
    (Primrec.nat_le.comp
      (Primrec.nat_mul.comp (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1))
        (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd))
      (Primrec.nat_mul.comp (hM.massN_primrec.comp Primrec.snd)
        (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst)))).decide

theorem outs_primrec : Primrec₂ hM.outs := by
  refine Primrec.list_sum (Primrec.list_map (hM.found_primrec.comp Primrec.snd) ?_)
  refine Primrec.cond
    (Primrec.nat_lt.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)).decide ?_ (Primrec.const 0)
  exact Primrec.list_sum (Primrec.listFilterMap
    (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst))
    (hM.out_primrec.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂)

theorem chaitinG_partrec : Partrec hM.chaitinG := by
  have hw := wordOf_primrec
  refine Partrec.map (Partrec.rfind ?_) ?_
  · have h : Computable₂ fun (y s : ℕ) => hM.stageOK (wordOf y).length (val (wordOf y)) s :=
      (hM.stageOK_primrec.comp
        (Primrec.pair (Primrec.pair (Primrec.list_length.comp (hw.comp Primrec.fst))
          (val_primrec.comp (hw.comp Primrec.fst))) Primrec.snd)).to_comp
    exact h.partrec₂
  · exact (Primrec.succ.comp (hM.outs_primrec.comp
      (Primrec.list_length.comp (hw.comp Primrec.fst)) Primrec.snd)).to_comp.to₂

theorem chaitinM_partrec : Partrec hM.chaitinM :=
  hM.partrec.bind (hM.chaitinG_partrec.comp Computable.snd).to₂

/-! ## The argument -/

/-- The stage test in `ℝ≥0∞`. -/
theorem stageOK_iff {n A s : ℕ} : hM.stageOK n A s = true ↔
    n ≤ s ∧ ((A - 1 : ℕ) : ℝ≥0∞) ≤ (∑ w ∈ (hM.found s).toFinset, weight w) * 2 ^ n := by
  simp only [stageOK, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr Iff.rfl ?_
  rw [← Nat.cast_le (α := ℝ≥0∞), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, massN_eq, mul_assoc, mul_comm ((A - 1 : ℕ) : ℝ≥0∞),
    ENNReal.mul_le_mul_iff_right (pow_ne_zero _ two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

/-- At a late enough stage for `Ω↾n`, every halting word shorter than `n` has been found. -/
theorem mem_found_of_stageOK {n s : ℕ} (hs : hM.stageOK n (binA (ΩOf M) n) s = true) {w : List Bool}
    (hw : (M w).Dom) (hlen : w.length < n) : w ∈ hM.found s := by
  classical
  by_contra hnot
  obtain ⟨-, hmass⟩ := hM.stageOK_iff.1 hs
  have hF : ∑ v ∈ insert w (hM.found s).toFinset, weight v ≤ ΩOf M :=
    weight_le_tailOf_nil_of_finset _ fun v hv => by
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hw
      · exact hM.halts_of_mem_found (List.mem_toFinset.1 hv)
  rw [Finset.sum_insert (by simpa using hnot)] at hF
  have hww : (2 : ℝ≥0∞) ≤ weight w * 2 ^ n := by
    rw [weight, mul_comm, two_pow_mul_inv_pow hlen.le]
    exact le_self_pow₀ (by norm_num) (by omega)
  have h1 : (((binA (ΩOf M) n - 1 : ℕ) : ℝ≥0∞)) + 2 ≤ ΩOf M * 2 ^ n :=
    calc _ ≤ (∑ v ∈ (hM.found s).toFinset, weight v) * 2 ^ n + weight w * 2 ^ n :=
          add_le_add hmass hww
      _ = (weight w + ∑ v ∈ (hM.found s).toFinset, weight v) * 2 ^ n := by ring
      _ ≤ ΩOf M * 2 ^ n := by gcongr
  have h2 : ((binA (ΩOf M) n : ℕ) : ℝ≥0∞) + 1 ≤ ((binA (ΩOf M) n - 1 : ℕ) : ℝ≥0∞) + 2 :=
    mod_cast (by omega : binA (ΩOf M) n + 1 ≤ binA (ΩOf M) n - 1 + 2)
  exact absurd (lt_binA hM.omega_ne_top n) (not_lt.2 (h2.trans h1))

/-- A late enough stage exists. -/
theorem exists_stage (n : ℕ) : ∃ s, hM.stageOK n (binA (ΩOf M) n) s = true := by
  classical
  by_cases hA : binA (ΩOf M) n = 0
  · exact ⟨n, hM.stageOK_iff.2 ⟨le_rfl, by simp [hA]⟩⟩
  have hlt : ((binA (ΩOf M) n - 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ n <
      ∑' w, (if (M w).Dom then weight w else 0) := by
    have hΩ : ∑' w, (if (M w).Dom then weight w else 0) = ΩOf M := by simp [ΩOf, tailOf]
    rw [hΩ]
    have h1 : ((binA (ΩOf M) n - 1 : ℕ) : ℝ≥0∞) < ΩOf M * 2 ^ n := by
      refine lt_of_lt_of_le ?_ (binA_le hM.omega_ne_top n)
      exact_mod_cast (by omega : binA (ΩOf M) n - 1 < binA (ΩOf M) n)
    calc ((binA (ΩOf M) n - 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ n < ΩOf M * 2 ^ n * 2⁻¹ ^ n :=
          (ENNReal.mul_lt_mul_iff_left (by simp) (by simp)).2 h1
      _ = ΩOf M := by rw [mul_assoc, pow_mul_inv_pow, mul_one]
  rw [tsum_eq_iSup_sum, lt_iSup_iff] at hlt
  obtain ⟨G, hG⟩ := hlt
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.1 <|
    (Filter.eventually_all_finset (G.filter fun w => (M w).Dom) (l := Filter.atTop)).2
      fun w hw => Filter.eventually_atTop.2 (hM.mem_found_of_halts (Finset.mem_filter.1 hw).2)
  refine ⟨max n t, hM.stageOK_iff.2 ⟨le_max_left _ _, ?_⟩⟩
  have hsub : ∑ w ∈ G, (if (M w).Dom then weight w else 0) ≤
      ∑ w ∈ (hM.found (max n t)).toFinset, weight w := by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset fun w hw =>
      List.mem_toFinset.2 (ht _ (le_max_right _ _) w hw)
  have := hG.le.trans hsub
  calc ((binA (ΩOf M) n - 1 : ℕ) : ℝ≥0∞)
      = ((binA (ΩOf M) n - 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ n * 2 ^ n := by
        rw [mul_assoc, mul_comm (2⁻¹ ^ n), pow_mul_inv_pow, mul_one]
    _ ≤ _ := by gcongr

/-- The output at a late enough stage has no `M`-program shorter than `n`. -/
theorem le_length_of_mem {n s : ℕ} (hs : hM.stageOK n (binA (ΩOf M) n) s = true) {w : List Bool}
    (hw : hM.outs n s + 1 ∈ M w) : n ≤ w.length := by
  by_contra hlen
  push Not at hlen
  have hfound := hM.mem_found_of_stageOK hs (Part.dom_iff_mem.2 ⟨_, hw⟩) hlen
  obtain ⟨-, j, hj, hsome⟩ := hM.mem_found.1 hfound
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
  have hyeq : y = hM.outs n s + 1 := Part.mem_unique (hM.out_sound hy) hw
  have hin : y ≤ ((List.range s).filterMap fun j => hM.out j w).sum :=
    List.le_sum_of_mem (List.mem_filterMap.2 ⟨j, List.mem_range.2 hj, hy⟩)
  have hout : ((List.range s).filterMap fun j => hM.out j w).sum ≤ hM.outs n s := by
    refine List.le_sum_of_mem (List.mem_map.2 ⟨w, hfound, ?_⟩)
    simp [hlen]
  omega

/-! ## `Ω < 1`

If `Ω = 1`, then `binA Ω n = 2ⁿ`, and the search of `chaitinG` for `n = 2^{m+1}` and
`A = 2ⁿ`, run on the `(m + 1)`-bit word `1ᵐ0`, outputs a number with no `M`-program shorter than
`2^{m+1}` (`le_length_of_mem`). These words are prefix-free, so invariance bounds `2^{m+1}` by
`m + 1 + c` for every `m`. -/

/-- On `1ᵐ0`, search for a late enough stage for `n = 2^{m+1}` and `A = 2ⁿ`. -/
noncomputable def unaryM (x : List Bool) : Part ℕ :=
  bif isUnary x then
    (Nat.rfind fun s => Part.some (hM.stageOK (2 ^ x.length) (2 ^ 2 ^ x.length) s)).map
      fun s => hM.outs (2 ^ x.length) s + 1
  else Part.none

theorem unaryM_partrec : Partrec hM.unaryM := by
  have hn : Primrec fun x : List Bool => 2 ^ x.length :=
    Primrec.nat_pow.comp (Primrec.const 2) Primrec.list_length
  refine Partrec.cond isUnary_primrec.to_comp (Partrec.map (Partrec.rfind ?_) ?_) Partrec.none
  · have h : Computable₂ fun (x : List Bool) (s : ℕ) =>
        hM.stageOK (2 ^ x.length) (2 ^ 2 ^ x.length) s :=
      (hM.stageOK_primrec.comp (Primrec.pair (Primrec.pair (hn.comp Primrec.fst)
        (Primrec.nat_pow.comp (Primrec.const 2) (hn.comp Primrec.fst))) Primrec.snd)).to_comp
    exact h.partrec₂
  · exact (Primrec.succ.comp (hM.outs_primrec.comp (hn.comp Primrec.fst) Primrec.snd)).to_comp.to₂

theorem unaryM_prefixFree : PrefixFree fun x => (hM.unaryM x).Dom := by
  have hd : ∀ {x}, (hM.unaryM x).Dom → isUnary x = true := by
    intro x h
    by_contra hx
    simp [unaryM, hx] at h
  intro u v hu huv
  exact isUnary_prefixFree u v (hd hu) (hd huv)

omit hM in
theorem binA_one (n : ℕ) : binA 1 n = 2 ^ n := by
  rw [binA, ENNReal.toReal_one, one_mul, show (2 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) by push_cast; rfl,
    Nat.floor_natCast]

/-- The halting probability of a universal machine is below `1`. -/
theorem omega_lt_one : ΩOf M < 1 := by
  refine lt_of_le_of_ne hM.omega_le_one fun h1 => ?_
  obtain ⟨c, hc⟩ := hM.invariance hM.unaryM hM.unaryM_partrec hM.unaryM_prefixFree
  have hlen : (List.replicate c true ++ [false]).length = c + 1 := by simp
  have hA : binA (ΩOf M) (2 ^ (c + 1)) = 2 ^ 2 ^ (c + 1) := by rw [h1, binA_one]
  obtain ⟨s0, hs0⟩ := hM.exists_stage (2 ^ (c + 1))
  rw [hA] at hs0
  obtain ⟨s, hs, hspec⟩ := exists_mem_rfind_some hs0
  have hz : hM.outs (2 ^ (c + 1)) s + 1 ∈ hM.unaryM (List.replicate c true ++ [false]) := by
    rw [unaryM, isUnary_replicate, Bool.cond_true, hlen]
    exact Part.mem_map _ hs
  have hK : ((2 ^ (c + 1) : ℕ) : ℕ∞) ≤ K M (hM.outs (2 ^ (c + 1)) s + 1) := by
    refine le_iInf₂ fun w hw => ?_
    exact_mod_cast hM.le_length_of_mem (hA ▸ hspec) hw
  have hKC : K hM.unaryM (hM.outs (2 ^ (c + 1)) s + 1) ≤
      ((List.replicate c true ++ [false]).length : ℕ∞) :=
    iInf₂_le (f := fun w (_ : _ ∈ hM.unaryM w) => (w.length : ℕ∞)) _ hz
  rw [hlen] at hKC
  have h2 : ((2 ^ (c + 1) : ℕ) : ℕ∞) ≤ ((c + 1 + c : ℕ) : ℕ∞) := by
    calc _ ≤ _ := hK
      _ ≤ _ := hc _
      _ ≤ ((c + 1 : ℕ) : ℕ∞) + c := by gcongr
      _ = _ := by push_cast; rfl
  have h3 : 2 ^ (c + 1) ≤ c + 1 + c := by exact_mod_cast h2
  have h4 : c < 2 ^ c := Nat.lt_two_pow_self
  rw [pow_succ] at h3
  omega

theorem exists_mem_chaitinG_le_K (n : ℕ) :
    ∃ z, z ∈ hM.chaitinG (Encodable.encode (binPre (ΩOf M) n)) ∧ (n : ℕ∞) ≤ K M z := by
  have hword : wordOf (Encodable.encode (binPre (ΩOf M) n)) = binPre (ΩOf M) n := by
    simp [wordOf, Encodable.encodek]
  obtain ⟨s0, hs0⟩ := hM.exists_stage n
  obtain ⟨s, hs, hspec⟩ := exists_mem_rfind_some hs0
  refine ⟨hM.outs n s + 1, ?_, ?_⟩
  · rw [chaitinG, hword, show (binPre (ΩOf M) n).length = n from length_prefixOf _ _,
      val_binPre hM.omega_lt_one]
    exact Part.mem_map _ hs
  · refine le_iInf₂ fun w hw => ?_
    exact_mod_cast hM.le_length_of_mem hspec hw

/-- **Chaitin's theorem** for a universal machine `M`: the first `n` bits of its halting
probability have prefix complexity at least `n − c`. -/
theorem chaitin : ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K M (Encodable.encode (binPre (ΩOf M) n)) + c := by
  obtain ⟨c, hc⟩ := hM.invariance hM.chaitinM hM.chaitinM_partrec hM.chaitinM_prefixFree
  refine ⟨c, fun n => ?_⟩
  obtain ⟨z, hz, hK⟩ := hM.exists_mem_chaitinG_le_K n
  unfold Chaitin.Universal.K
  rw [ENat.iInf₂_add]
  refine le_iInf₂ fun x hx => ?_
  have hxz : z ∈ hM.chaitinM x := Part.mem_bind_iff.2 ⟨_, hx, hz⟩
  calc (n : ℕ∞) ≤ K M z := hK
    _ ≤ K hM.chaitinM z + c := hc z
    _ ≤ x.length + c := by
        gcongr
        exact iInf₂_le x hxz

end UniversalMachine

end Chaitin.Random
