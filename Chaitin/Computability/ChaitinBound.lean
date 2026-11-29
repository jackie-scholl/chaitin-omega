import Chaitin.Computability.Random
import Chaitin.Computability.Binary
import Chaitin.Computability.Evaln

/-!
# Chaitin's lower bound `K(Ω↾n) ≥ n − c`

The bound holds for every `IsOptimal M` (`IsOptimal.chaitin`). The same search also
shows `ΩOf M < 1` (`IsOptimal.omega_lt_one`), which the bound needs. A code for `M` run
for a bounded number of steps enumerates its domain. The machines and lemmas of the proof are
private.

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

open Chaitin

/-- The word coded by `y` (or `[]`). -/
private def wordOf (y : ℕ) : List Bool := (Encodable.decode (α := List Bool) y).getD []

private theorem wordOf_primrec : Primrec wordOf :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

/-- `x` is `1ᵐ0` for some `m`. -/
private def isUnary (x : List Bool) : Bool :=
  decide (x = (List.range (x.length - 1)).map (fun _ => true) ++ [false])

private theorem isUnary_primrec : Primrec isUnary :=
  (Primrec.eq.comp Primrec.id (Primrec.list_append.comp
    (Primrec.list_map (Primrec.list_range.comp
      (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1)))
      (Primrec.const true).to₂) (Primrec.const [false]))).decide

private theorem isUnary_replicate (m : ℕ) : isUnary (List.replicate m true ++ [false]) = true := by
  simp [isUnary, List.map_const']

private theorem isUnary_prefixFree : PrefixFree fun x => isUnary x = true := by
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
    simp only [List.map_const', List.length_range, List.count_append, List.count_replicate,
      List.count_singleton_self, beq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.length_append, List.length_cons, List.length_nil] at h1 h2
    omega

namespace IsOptimal

variable {M : List Bool →. ℕ} (hM : IsOptimal M)
include hM

theorem omega_ne_top : ΩOf M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hM.omega_le_one

/-! ## Running the machine for a bounded time -/

/-- The output of `M` on `w`, if it is computed within `s` steps. -/
private noncomputable def out (s : ℕ) (w : List Bool) : Option ℕ := boundedEval hM.partrec s w

private theorem out_sound {s : ℕ} {w : List Bool} {y : ℕ} (h : hM.out s w = some y) : y ∈ M w :=
  boundedEval_sound hM.partrec h

private theorem out_primrec : Primrec₂ hM.out := boundedEval_primrec hM.partrec

private theorem dom_iff {w : List Bool} : (M w).Dom ↔ ∃ s, (hM.out s w).isSome :=
  dom_iff_boundedEval hM.partrec

/-! ## Enumerating the halting words -/

/-- The words with code `< s` that halt within `s` steps. -/
private noncomputable def found (s : ℕ) : List (List Bool) :=
  (List.range s).filterMap fun k => (Encodable.decode₂ (List Bool) k).bind fun w =>
    bif (List.range s).any (fun j => (hM.out j w).isSome) then some w else none

private theorem mem_found {s : ℕ} {w : List Bool} :
    w ∈ hM.found s ↔ Encodable.encode w < s ∧ ∃ j < s, (hM.out j w).isSome := by
  simp [found, Option.bind_eq_some_iff, Encodable.decode₂_eq_some, Bool.cond_eq_ite]

private theorem nodup_found (s : ℕ) : (hM.found s).Nodup := by
  refine List.Nodup.filterMap ?_ (List.nodup_range)
  intro a a' b hb hb'
  simp only [Option.mem_def, Option.bind_eq_some_iff, Encodable.decode₂_eq_some,
    Bool.cond_eq_ite, Option.ite_none_right_eq_some, Option.some.injEq] at hb hb'
  obtain ⟨w, rfl, -, rfl⟩ := hb
  obtain ⟨w', rfl, -, rfl⟩ := hb'
  rfl

private theorem halts_of_mem_found {s : ℕ} {w : List Bool} (h : w ∈ hM.found s) : (M w).Dom := by
  obtain ⟨-, j, -, hj⟩ := hM.mem_found.1 h
  exact hM.dom_iff.2 ⟨j, hj⟩

private theorem length_lt_of_mem_found {s : ℕ} {w : List Bool} (h : w ∈ hM.found s) :
    w.length < s :=
  lt_of_le_of_lt (Encodable.length_le_encode w) (hM.mem_found.1 h).1

/-- `2ˢ` times the mass of `found s`. -/
private noncomputable def foundMass (s : ℕ) : ℕ :=
  ((hM.found s).map fun w => 2 ^ (s - w.length)).sum

private theorem foundMass_eq (s : ℕ) :
    (hM.foundMass s : ℝ≥0∞) = 2 ^ s * ∑ w ∈ (hM.found s).toFinset, weight w := by
  rw [List.sum_toFinset _ (hM.nodup_found s), ← List.sum_map_mul_left, foundMass, Nat.cast_list_sum,
    List.map_map]
  congr 1
  refine List.map_congr_left fun w hw => ?_
  have hl := hM.length_lt_of_mem_found hw
  simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat, weight]
  exact (ENNReal.two_pow_mul_inv_two_pow_of_le hl.le).symm

private theorem mem_found_of_halts {w : List Bool} (h : (M w).Dom) :
    ∃ t, ∀ s ≥ t, w ∈ hM.found s := by
  obtain ⟨j, hj⟩ := hM.dom_iff.1 h
  exact ⟨Encodable.encode w + j + 1, fun s hs => hM.mem_found.2 ⟨by omega, j, by omega, hj⟩⟩

/-! ## The machine -/

/-- Stage `s` is late enough: `s ≥ n` and the mass found is at least `(A − 1)/2ⁿ`. -/
private noncomputable def stageOK (n A s : ℕ) : Bool :=
  decide (n ≤ s) && decide ((A - 1) * 2 ^ s ≤ hM.foundMass s * 2 ^ n)

/-- The sum of the outputs of the words of length `< n` found at stage `s`. -/
private noncomputable def outSum (n s : ℕ) : ℕ :=
  ((hM.found s).map fun w =>
    bif decide (w.length < n) then ((List.range s).filterMap fun j => hM.out j w).sum
    else 0).sum

/-- For `q = (n, A)`, search for a late enough stage and output `outSum + 1`. -/
private noncomputable def searchOut (q : ℕ × ℕ) : Part ℕ :=
  (rfindB (fun q s => hM.stageOK q.1 q.2 s) q).map fun s => hM.outSum q.1 s + 1

/-- On a code of `p`, run `searchOut` for `n = |p|` and `A = val p`. -/
private noncomputable def chaitinG (y : ℕ) : Part ℕ :=
  hM.searchOut ((wordOf y).length, val (wordOf y))

/-- Run `M`, then `chaitinG`. -/
private noncomputable def chaitinM (x : List Bool) : Part ℕ := (M x).bind hM.chaitinG

private theorem chaitinM_prefixFree : PrefixFree fun x => (hM.chaitinM x).Dom := by
  intro u v hu huv
  exact hM.prefixFree u v (Part.Dom.of_bind hu) (Part.Dom.of_bind huv)

private theorem found_primrec : Primrec hM.found := by
  refine Primrec.listFilterMap Primrec.list_range ?_
  refine Primrec.option_bind (Primrec.decode₂.comp Primrec.snd) ?_
  refine Primrec.cond ?_ (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.list_any (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.option_isSome.comp
      (hM.out_primrec.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂

private theorem foundMass_primrec : Primrec hM.foundMass :=
  Primrec.list_sum (Primrec.list_map hM.found_primrec
    (Primrec.nat_pow.comp (Primrec.const 2)
      (Primrec.nat_sub.comp Primrec.fst (Primrec.list_length.comp Primrec.snd))).to₂)

private theorem stageOK_primrec : Primrec fun p : (ℕ × ℕ) × ℕ => hM.stageOK p.1.1 p.1.2 p.2 := by
  unfold stageOK
  refine Primrec.and.comp
    (Primrec.nat_le.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).decide
    (Primrec.nat_le.comp
      (Primrec.nat_mul.comp (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1))
        (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd))
      (Primrec.nat_mul.comp (hM.foundMass_primrec.comp Primrec.snd)
        (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst)))).decide

private theorem outSum_primrec : Primrec₂ hM.outSum := by
  refine Primrec.list_sum (Primrec.list_map (hM.found_primrec.comp Primrec.snd) ?_)
  refine Primrec.cond
    (Primrec.nat_lt.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)).decide ?_ (Primrec.const 0)
  exact Primrec.list_sum (Primrec.listFilterMap
    (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst))
    (hM.out_primrec.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂)

private theorem searchOut_partrec : Partrec hM.searchOut :=
  Partrec.map (rfindB_partrec hM.stageOK_primrec.to_comp)
    (Primrec.succ.comp (hM.outSum_primrec.comp (Primrec.fst.comp Primrec.fst)
      Primrec.snd)).to_comp.to₂

private theorem chaitinG_partrec : Partrec hM.chaitinG :=
  hM.searchOut_partrec.comp (Primrec.pair (Primrec.list_length.comp wordOf_primrec)
    (val_primrec.comp wordOf_primrec)).to_comp

private theorem chaitinM_partrec : Partrec hM.chaitinM :=
  hM.partrec.bind (hM.chaitinG_partrec.comp Computable.snd).to₂

/-! ## The argument -/

/-- The stage test in `ℝ≥0∞`. -/
private theorem stageOK_iff {n A s : ℕ} : hM.stageOK n A s = true ↔
    n ≤ s ∧ ((A - 1 : ℕ) : ℝ≥0∞) ≤ (∑ w ∈ (hM.found s).toFinset, weight w) * 2 ^ n := by
  simp only [stageOK, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr Iff.rfl ?_
  rw [← Nat.cast_le (α := ℝ≥0∞), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, foundMass_eq, mul_assoc, mul_comm ((A - 1 : ℕ) : ℝ≥0∞),
    ENNReal.mul_le_mul_iff_right (pow_ne_zero _ two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

/-- At a late enough stage for `Ω↾n`, every halting word shorter than `n` has been found. -/
private theorem mem_found_of_stageOK {n s : ℕ} (hs : hM.stageOK n (binA (ΩOf M) n) s = true)
    {w : List Bool} (hw : (M w).Dom) (hlen : w.length < n) : w ∈ hM.found s := by
  classical
  by_contra hnot
  obtain ⟨-, hmass⟩ := hM.stageOK_iff.1 hs
  have hF : ∑ v ∈ insert w (hM.found s).toFinset, weight v ≤ ΩOf M :=
    ΩOf_eq_tailOf M ▸ weight_le_tailOf_nil_of_finset _ fun v hv => by
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hw
      · exact hM.halts_of_mem_found (List.mem_toFinset.1 hv)
  rw [Finset.sum_insert (by simpa using hnot)] at hF
  have hww : (2 : ℝ≥0∞) ≤ weight w * 2 ^ n := by
    rw [weight, mul_comm, ENNReal.two_pow_mul_inv_two_pow_of_le hlen.le]
    exact le_self_pow₀ (by norm_num) (by omega)
  have h1 : (((binA (ΩOf M) n - 1 : ℕ) : ℝ≥0∞)) + 2 ≤ ΩOf M * 2 ^ n :=
    calc _ ≤ (∑ v ∈ (hM.found s).toFinset, weight v) * 2 ^ n + weight w * 2 ^ n :=
          add_le_add hmass hww
      _ = (weight w + ∑ v ∈ (hM.found s).toFinset, weight v) * 2 ^ n := by ring
      _ ≤ ΩOf M * 2 ^ n := by gcongr
  have h2 : ((binA (ΩOf M) n : ℕ) : ℝ≥0∞) + 1 ≤ ((binA (ΩOf M) n - 1 : ℕ) : ℝ≥0∞) + 2 :=
    mod_cast (by omega : binA (ΩOf M) n + 1 ≤ binA (ΩOf M) n - 1 + 2)
  exact absurd (lt_binA hM.omega_ne_top n) (not_lt.2 (h2.trans h1))

private theorem found_mono {s t : ℕ} (h : s ≤ t) : hM.found s ⊆ hM.found t := fun w hw => by
  obtain ⟨hk, j, hj, hj'⟩ := hM.mem_found.1 hw
  exact hM.mem_found.2 ⟨by omega, j, by omega, hj'⟩

/-- The mass found by stage `s` increases to `Ω`. -/
private theorem iSup_foundWeight : ⨆ s, ∑ w ∈ (hM.found s).toFinset, weight w = ΩOf M := by
  classical
  refine le_antisymm (iSup_le fun s => ΩOf_eq_tailOf M ▸ weight_le_tailOf_nil_of_finset _
    fun w hw => hM.halts_of_mem_found (List.mem_toFinset.1 hw)) ?_
  rw [ΩOf, tsum_eq_iSup_sum]
  refine iSup_le fun G => ?_
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.1 <|
    (Filter.eventually_all_finset (G.filter fun w => (M w).Dom) (l := Filter.atTop)).2
      fun w hw => Filter.eventually_atTop.2 (hM.mem_found_of_halts (Finset.mem_filter.1 hw).2)
  refine le_iSup_of_le t ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset fun w hw => List.mem_toFinset.2 (ht t le_rfl w hw)

/-- A late enough stage exists. -/
private theorem exists_stage (n : ℕ) : ∃ s, hM.stageOK n (binA (ΩOf M) n) s = true := by
  by_cases hA : binA (ΩOf M) n = 0
  · exact ⟨n, hM.stageOK_iff.2 ⟨le_rfl, by simp [hA]⟩⟩
  have h1 : ((binA (ΩOf M) n - 1 : ℕ) : ℝ≥0∞) < ΩOf M * 2 ^ n := by
    refine lt_of_lt_of_le ?_ (binA_le hM.omega_ne_top n)
    exact_mod_cast (by omega : binA (ΩOf M) n - 1 < binA (ΩOf M) n)
  have hlt : ((binA (ΩOf M) n - 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ n <
      ⨆ s, ∑ w ∈ (hM.found s).toFinset, weight w := by
    rw [hM.iSup_foundWeight]
    calc ((binA (ΩOf M) n - 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ n < ΩOf M * 2 ^ n * 2⁻¹ ^ n :=
          (ENNReal.mul_lt_mul_iff_left (by simp) (by simp)).2 h1
      _ = ΩOf M := by rw [mul_assoc, ENNReal.two_pow_mul_inv_two_pow, mul_one]
  obtain ⟨t, ht⟩ := lt_iSup_iff.1 hlt
  refine ⟨max n t, hM.stageOK_iff.2 ⟨le_max_left _ _, ?_⟩⟩
  have hsub : ∑ w ∈ (hM.found t).toFinset, weight w ≤
      ∑ w ∈ (hM.found (max n t)).toFinset, weight w :=
    Finset.sum_le_sum_of_subset fun w hw =>
      List.mem_toFinset.2 (hM.found_mono (le_max_right _ _) (List.mem_toFinset.1 hw))
  calc ((binA (ΩOf M) n - 1 : ℕ) : ℝ≥0∞)
      = ((binA (ΩOf M) n - 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ n * 2 ^ n := by
        rw [mul_assoc, mul_comm (2⁻¹ ^ n), ENNReal.two_pow_mul_inv_two_pow, mul_one]
    _ ≤ _ := by gcongr; exact ht.le.trans hsub

/-- The output at a late enough stage has no `M`-program shorter than `n`. -/
private theorem le_length_of_mem {n s : ℕ} (hs : hM.stageOK n (binA (ΩOf M) n) s = true)
    {w : List Bool} (hw : hM.outSum n s + 1 ∈ M w) : n ≤ w.length := by
  by_contra hlen
  push Not at hlen
  have hfound := hM.mem_found_of_stageOK hs (Part.dom_iff_mem.2 ⟨_, hw⟩) hlen
  obtain ⟨-, j, hj, hsome⟩ := hM.mem_found.1 hfound
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
  have hyeq : y = hM.outSum n s + 1 := Part.mem_unique (hM.out_sound hy) hw
  have hin : y ≤ ((List.range s).filterMap fun j => hM.out j w).sum :=
    List.le_sum_of_mem (List.mem_filterMap.2 ⟨j, List.mem_range.2 hj, hy⟩)
  have hout : ((List.range s).filterMap fun j => hM.out j w).sum ≤ hM.outSum n s := by
    refine List.le_sum_of_mem (List.mem_map.2 ⟨w, hfound, ?_⟩)
    simp [hlen]
  omega

/-- For `A = ⌊2ⁿ Ω⌋`, `searchOut` outputs a number with no `M`-program shorter than `n`. -/
private theorem exists_mem_searchOut_le_K {n A : ℕ} (hA : A = binA (ΩOf M) n) :
    ∃ z ∈ hM.searchOut (n, A), (n : ℕ∞) ≤ K M z := by
  subst hA
  obtain ⟨s0, hs0⟩ := hM.exists_stage n
  obtain ⟨s, hs, hspec⟩ := exists_mem_rfindB
    (b := fun q s => hM.stageOK q.1 q.2 s) (a := (n, binA (ΩOf M) n)) hs0
  exact ⟨_, Part.mem_map _ hs, le_K_iff.2 fun w hw => mod_cast hM.le_length_of_mem hspec hw⟩

/-! ## `Ω < 1`

If `Ω = 1`, then `binA Ω n = 2ⁿ`, and `searchOut` for `n = 2^{m+1}` and
`A = 2ⁿ`, run on the `(m + 1)`-bit word `1ᵐ0`, outputs a number with no `M`-program shorter than
`2^{m+1}` (`le_length_of_mem`). These words are prefix-free, so invariance bounds `2^{m+1}` by
`m + 1 + c` for every `m`. -/

/-- On `1ᵐ0`, search for a late enough stage for `n = 2^{m+1}` and `A = 2ⁿ`. -/
private noncomputable def unaryM (x : List Bool) : Part ℕ :=
  bif isUnary x then hM.searchOut (2 ^ x.length, 2 ^ 2 ^ x.length) else Part.none

private theorem unaryM_partrec : Partrec hM.unaryM := by
  have hn : Primrec fun x : List Bool => 2 ^ x.length :=
    Primrec.nat_pow.comp (Primrec.const 2) Primrec.list_length
  exact Partrec.cond isUnary_primrec.to_comp (hM.searchOut_partrec.comp
    (Primrec.pair hn (Primrec.nat_pow.comp (Primrec.const 2) hn)).to_comp) Partrec.none

private theorem unaryM_prefixFree : PrefixFree fun x => (hM.unaryM x).Dom := by
  have hd : ∀ {x}, (hM.unaryM x).Dom → isUnary x = true := by
    intro x h
    by_contra hx
    simp [unaryM, hx] at h
  intro u v hu huv
  exact isUnary_prefixFree u v (hd hu) (hd huv)

/-- If `Ω = 1`, then on `1ᵐ0`, `unaryM` outputs a number with no `M`-program shorter than
`2^{m+1}`. -/
private theorem exists_mem_unaryM_le_K (h1 : ΩOf M = 1) (m : ℕ) :
    ∃ z ∈ hM.unaryM (List.replicate m true ++ [false]), ((2 ^ (m + 1) : ℕ) : ℕ∞) ≤ K M z := by
  have hA : 2 ^ 2 ^ (m + 1) = binA (ΩOf M) (2 ^ (m + 1)) := by rw [h1, binA_one]
  obtain ⟨z, hz, hK⟩ := hM.exists_mem_searchOut_le_K hA
  exact ⟨z, by simpa [unaryM, isUnary_replicate] using hz, mod_cast hK⟩

/-- The halting probability of an optimal machine is below `1`. -/
theorem omega_lt_one : ΩOf M < 1 := by
  refine lt_of_le_of_ne hM.omega_le_one fun h1 => ?_
  obtain ⟨c, hc⟩ := hM.invariance hM.unaryM hM.unaryM_partrec hM.unaryM_prefixFree
  obtain ⟨z, hz, hK⟩ := hM.exists_mem_unaryM_le_K h1 c
  have h2 : ((2 ^ (c + 1) : ℕ) : ℕ∞) ≤ ((c + 1 + c : ℕ) : ℕ∞) :=
    calc _ ≤ K M z := hK
      _ ≤ K hM.unaryM z + c := hc z
      _ ≤ ((c + 1 : ℕ) : ℕ∞) + c := by gcongr; simpa using K_le_length hz
      _ = _ := by push_cast; rfl
  have h3 : 2 ^ (c + 1) ≤ c + 1 + c := by exact_mod_cast h2
  have h4 : c < 2 ^ c := Nat.lt_two_pow_self
  rw [pow_succ] at h3
  omega

/-- On the code of `Ω↾n`, `chaitinG` outputs a number with no `M`-program shorter than `n`. -/
private theorem exists_mem_chaitinG_le_K (n : ℕ) :
    ∃ z, z ∈ hM.chaitinG (Encodable.encode (binPre (ΩOf M) n)) ∧ (n : ℕ∞) ≤ K M z := by
  have hword : wordOf (Encodable.encode (binPre (ΩOf M) n)) = binPre (ΩOf M) n := by
    simp [wordOf, Encodable.encodek]
  rw [chaitinG, hword, length_binPre]
  exact hM.exists_mem_searchOut_le_K (val_binPre hM.omega_lt_one n)

/-- **Chaitin's theorem** for an optimal machine `M`: the first `n` bits of its halting
probability have prefix complexity at least `n − c`. -/
theorem chaitin : ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K M (Encodable.encode (binPre (ΩOf M) n)) + c := by
  obtain ⟨c, hc⟩ := hM.invariance hM.chaitinM hM.chaitinM_partrec hM.chaitinM_prefixFree
  refine ⟨c, fun n => ?_⟩
  obtain ⟨z, hz, hK⟩ := hM.exists_mem_chaitinG_le_K n
  refine le_K_add_iff.2 fun x hx => ?_
  calc (n : ℕ∞) ≤ K M z := hK
    _ ≤ K hM.chaitinM z + c := hc z
    _ ≤ x.length + c := by gcongr; exact K_le_length (Part.mem_bind_iff.2 ⟨_, hx, hz⟩)

end IsOptimal

end Chaitin.Random
