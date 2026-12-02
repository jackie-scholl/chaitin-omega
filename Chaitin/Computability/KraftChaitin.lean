module

public import Mathlib.Algebra.Order.Floor.Div
public import Chaitin.Computability.Random
public import Chaitin.Computability.Evaln

/-!
# Kraft–Chaitin

`req i = some (d, y)` asks for a program of length `d` with output `y`. If the requests are
primitive recursive (indexed by any `Primcodable` type) and `∑ 2^{-dᵢ} ≤ 1`, then a partial
computable machine `C` with prefix-free domain has `K_C(y) ≤ d` for every request
(`exists_kraftChaitin_machine`), so `K_M(y) ≤ d + c` for every `IsOptimal M`
(`IsOptimal.kraft_chaitin`). The same holds for a c.e. set of requests `(d, y)` of total
weight at most `1` (`exists_kraftChaitin_machine_re`, `IsOptimal.kraft_chaitin_re`): each
request is issued at the first stage at which the set's enumeration lists it. Computable
requests are a c.e. set of at most their weight (`exists_kraftChaitin_machine_computable`,
`IsOptimal.kraft_chaitin_computable`).

The construction is Chaitin's on-line allocation. Before request `i` the free part of `[0, 1)`
is a list of dyadic intervals (strings, `freeAt req i`) of distinct lengths, pairwise
incomparable and incomparable with the codewords given out so far, of total measure
`1 - Sᵢ`, where `Sᵢ = ∑_{j<i} 2^{-dⱼ}` (`reqMass req i`, a real number). Request `i` takes
the longest free string `σ` of length at most `dᵢ` (`kcPick`): its codeword is
`σ 0^{dᵢ - |σ|}` (`kcCode`) and the strings `σ 0^m 1` for `m < dᵢ - |σ|` (`kcSpare`) become
free in place of `σ`. Such a `σ` exists: free strings of distinct lengths all longer than `dᵢ`
measure less than `2^{-dᵢ} ≤ 1 - Sᵢ` (`kcPick_ne_none`). The machine `kcMachine` searches for
the request whose codeword is its input.
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.AIT

open InformationTheory (IsPrefixFree)

/-- The weight `2^{-d}` of a request `some (d, y)`; `none` weighs `0`. -/
noncomputable def reqWeight (r : Option (ℕ × ℕ)) : ℝ≥0∞ := r.elim 0 fun p => 2⁻¹ ^ p.1

@[simp] theorem reqWeight_none : reqWeight none = 0 := rfl

@[simp] theorem reqWeight_some (p : ℕ × ℕ) : reqWeight (some p) = 2⁻¹ ^ p.1 := rfl

/-! ## Free intervals -/

/-- Neither string is a prefix of the other: their dyadic intervals are disjoint. -/
private def Incomp (u v : List Bool) : Prop := ¬u <+: v ∧ ¬v <+: u

private theorem Incomp.symm {u v : List Bool} (h : Incomp u v) : Incomp v u := ⟨h.2, h.1⟩

private instance : Std.Symm Incomp := ⟨fun _ _ h => h.symm⟩

private theorem Incomp.of_prefix {u v w : List Bool} (h : Incomp u v) (hw : v <+: w) :
    Incomp u w := by
  refine ⟨fun hu => ?_, fun hw' => h.2 (hw.trans hw')⟩
  rcases List.prefix_or_prefix_of_prefix hu hw with h' | h'
  · exact h.1 h'
  · exact h.2 h'

private theorem incomp_of_getElem {u v : List Bool} {m : ℕ} (hu : m < u.length)
    (hv : m < v.length) (h : u[m] ≠ v[m]) : Incomp u v :=
  ⟨fun h' => h (h'.getElem hu), fun h' => h (h'.getElem hv).symm⟩

private theorem Incomp.append_left {u v : List Bool} (h : Incomp u v) (w : List Bool) :
    Incomp (w ++ u) (w ++ v) := by
  unfold Incomp
  rw [List.prefix_append_right_inj, List.prefix_append_right_inj]
  exact h

private theorem nodup_of_pairwise {F : List (List Bool)} (hF : F.Pairwise Incomp) : F.Nodup :=
  hF.imp fun h he => by subst he; exact h.1 (List.prefix_refl _)

/-- The codeword for a request of length `d` served from the free string `σ`. -/
private def kcCode (σ : List Bool) (d : ℕ) : List Bool := σ ++ List.replicate (d - σ.length) false

/-- The strings `σ 0^m 1`, `m < d - |σ|`, that become free when `σ` serves a request of length
`d`. -/
private def kcSpare (σ : List Bool) (d : ℕ) : List (List Bool) :=
  (List.range (d - σ.length)).map fun m => σ ++ (List.replicate m false ++ [true])

private theorem length_kcCode {σ : List Bool} {d : ℕ} (hd : σ.length ≤ d) :
    (kcCode σ d).length = d := by
  simp [kcCode]; omega

private theorem mem_kcSpare {σ τ : List Bool} {d : ℕ} :
    τ ∈ kcSpare σ d ↔ ∃ m < d - σ.length, σ ++ (List.replicate m false ++ [true]) = τ := by
  simp [kcSpare]

private theorem prefix_of_mem_kcSpare {σ τ : List Bool} {d : ℕ} (h : τ ∈ kcSpare σ d) :
    σ <+: τ := by
  obtain ⟨m, -, rfl⟩ := mem_kcSpare.1 h
  exact List.prefix_append _ _

private theorem pairwise_kcSpare (σ : List Bool) (d : ℕ) : (kcSpare σ d).Pairwise Incomp := by
  refine List.pairwise_map.2 (List.pairwise_lt_range.imp fun {m m'} hm => ?_)
  refine Incomp.append_left (incomp_of_getElem (m := m) (by simp) (by simp; omega) ?_) σ
  simp [List.getElem_replicate, hm]

private theorem incomp_kcSpare_code {σ τ : List Bool} {d : ℕ} (h : τ ∈ kcSpare σ d) :
    Incomp τ (kcCode σ d) := by
  obtain ⟨m, hm, rfl⟩ := mem_kcSpare.1 h
  refine Incomp.append_left (incomp_of_getElem (m := m) (by simp) (by simp; omega) ?_) σ
  simp [List.getElem_replicate]

private theorem nodup_length_kcSpare (σ : List Bool) (d : ℕ) :
    ((kcSpare σ d).map List.length).Nodup := by
  simp only [kcSpare, List.map_map]
  refine List.nodup_range.map fun a b h => ?_
  simp only [Function.comp_apply, List.length_append, List.length_replicate,
    List.length_singleton] at h
  omega

/-- The longest string in `F` of length at most `d`. -/
private def kcPick (d : ℕ) (F : List (List Bool)) : Option (List Bool) :=
  (F.filter fun σ => decide (σ.length ≤ d)).argmax List.length

private theorem kcPick_some {d : ℕ} {F : List (List Bool)} {σ : List Bool}
    (h : kcPick d F = some σ) :
    σ ∈ F ∧ σ.length ≤ d ∧ ∀ τ ∈ F, τ.length ≤ d → τ.length ≤ σ.length := by
  have hm := List.argmax_mem h
  rw [List.mem_filter, decide_eq_true_eq] at hm
  exact ⟨hm.1, hm.2, fun τ hτ hτd =>
    List.le_of_mem_argmax (List.mem_filter.2 ⟨hτ, decide_eq_true hτd⟩) h⟩

private theorem kcPick_none {d : ℕ} {F : List (List Bool)} (h : kcPick d F = none) :
    ∀ τ ∈ F, d < τ.length := by
  intro τ hτ
  by_contra h'
  have hmem : τ ∈ F.filter fun σ => decide (σ.length ≤ d) :=
    List.mem_filter.2 ⟨hτ, decide_eq_true (by omega)⟩
  rw [kcPick, List.argmax_eq_none] at h
  simp [h] at hmem

/-! ## Measure -/

/-- The measure `∑ 2^{-|σ|}` of a list of strings. -/
private noncomputable def mass (F : List (List Bool)) : ℝ :=
  (F.map fun σ => (2 : ℝ)⁻¹ ^ σ.length).sum

private theorem mass_append (F G : List (List Bool)) : mass (F ++ G) = mass F + mass G := by
  simp [mass]

/-- `∑_{m<k} 2^{-(l+m+1)} + 2^{-(l+k)} = 2^{-l}`. -/
private theorem mass_kcSpare (σ : List Bool) {d : ℕ} (hd : σ.length ≤ d) :
    mass (kcSpare σ d) + 2⁻¹ ^ d = 2⁻¹ ^ σ.length := by
  have key : ∀ k, ((List.range k).map fun m => (2 : ℝ)⁻¹ ^ (σ.length + (m + 1))).sum +
      2⁻¹ ^ (σ.length + k) = 2⁻¹ ^ σ.length := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ← ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
  have := key (d - σ.length)
  rw [Nat.add_sub_cancel' hd] at this
  simpa [mass, kcSpare, List.map_map, Function.comp_def] using this

/-- Free strings of distinct lengths, all longer than `d`, measure less than `2^{-d}`. -/
private theorem sum_lt_of_nodup {L : List ℕ} {d : ℕ} (hL : L.Nodup) (h : ∀ k ∈ L, d < k) :
    (L.map fun k => (2 : ℝ)⁻¹ ^ k).sum < 2⁻¹ ^ d := by
  classical
  rw [← List.sum_toFinset _ hL]
  have hsub : L.toFinset ⊆ Finset.Ioc d (d + L.sum) := fun k hk => by
    rw [List.mem_toFinset] at hk
    rw [Finset.mem_Ioc]
    exact ⟨h k hk, (List.le_sum_of_mem hk).trans (Nat.le_add_left _ _)⟩
  have geo : ∀ N, ∑ k ∈ Finset.Ioc d (d + N), (2 : ℝ)⁻¹ ^ k + 2⁻¹ ^ (d + N) = 2⁻¹ ^ d := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [← add_assoc, Finset.sum_Ioc_succ_top (Nat.le_add_right _ _), ← ih]
      ring
  have h1 := geo L.sum
  have h2 : (0 : ℝ) < 2⁻¹ ^ (d + L.sum) := by positivity
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun k => (2 : ℝ)⁻¹ ^ k) fun _ _ _ => by positivity
  linarith

private theorem kcPick_ne_none {d : ℕ} {F : List (List Bool)} (hlen : (F.map List.length).Nodup)
    (hm : (2 : ℝ)⁻¹ ^ d ≤ mass F) : kcPick d F ≠ none := by
  intro h
  have hF : mass F = ((F.map List.length).map fun k => (2 : ℝ)⁻¹ ^ k).sum := by
    simp [mass, List.map_map, Function.comp_def]
  have := sum_lt_of_nodup hlen fun k hk => by
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hk
    exact kcPick_none h τ hτ
  linarith

/-! ## One step -/

section Step

variable {F : List (List Bool)} {σ : List Bool} {d : ℕ}

private theorem pairwise_step (hF : F.Pairwise Incomp) (hσ : σ ∈ F) :
    (F.filter (· != σ) ++ kcSpare σ d).Pairwise Incomp := by
  refine List.pairwise_append.2 ⟨hF.filter _, pairwise_kcSpare σ d, fun τ hτ ρ hρ => ?_⟩
  simp only [List.mem_filter, bne_iff_ne] at hτ
  exact (hF.forall hτ.1 hσ hτ.2).of_prefix (prefix_of_mem_kcSpare hρ)

private theorem nodup_length_step (hlen : (F.map List.length).Nodup) (hσ : kcPick d F = some σ) :
    ((F.filter (· != σ) ++ kcSpare σ d).map List.length).Nodup := by
  obtain ⟨-, -, hmax⟩ := kcPick_some hσ
  rw [List.map_append, List.nodup_append]
  refine ⟨hlen.sublist (List.filter_sublist.map _), nodup_length_kcSpare σ d, ?_⟩
  intro a ha b hb hab
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 ha
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hb
  obtain ⟨m, hm, rfl⟩ := mem_kcSpare.1 hρ
  simp only [List.length_append, List.length_replicate, List.length_singleton] at hab
  have := hmax τ (List.mem_filter.1 hτ).1 (by omega)
  omega

private theorem exists_prefix_step {τ : List Bool} (hσ : σ ∈ F)
    (hτ : τ ∈ F.filter (· != σ) ++ kcSpare σ d) : ∃ ρ ∈ F, ρ <+: τ := by
  rcases List.mem_append.1 hτ with h | h
  · exact ⟨τ, (List.mem_filter.1 h).1, List.prefix_refl _⟩
  · exact ⟨σ, hσ, prefix_of_mem_kcSpare h⟩

private theorem incomp_code_step {τ : List Bool} (hF : F.Pairwise Incomp) (hσ : σ ∈ F)
    (hτ : τ ∈ F.filter (· != σ) ++ kcSpare σ d) : Incomp (kcCode σ d) τ := by
  rcases List.mem_append.1 hτ with h | h
  · simp only [List.mem_filter, bne_iff_ne] at h
    exact ((hF.forall h.1 hσ h.2).of_prefix (List.prefix_append σ _ : σ <+: kcCode σ d)).symm
  · exact (incomp_kcSpare_code h).symm

private theorem mass_step (hF : F.Pairwise Incomp) (hσ : σ ∈ F) (hd : σ.length ≤ d) :
    mass (F.filter (· != σ) ++ kcSpare σ d) + 2⁻¹ ^ d = mass F := by
  have h1 : mass F = 2⁻¹ ^ σ.length + mass (F.filter (· != σ)) := by
    rw [mass, ((List.perm_cons_erase hσ).map _).sum_eq, (nodup_of_pairwise hF).erase_eq_filter]
    simp [mass]
  have h2 := mass_kcSpare σ hd
  rw [mass_append]
  linarith

end Step

/-! ## The allocation -/

/-- One request: serve `some (d, y)` from `kcPick d F`, if there is one. -/
private def kcStep (F : List (List Bool)) (r : Option (ℕ × ℕ)) : List (List Bool) :=
  (r.bind fun p => (kcPick p.1 F).map fun σ => F.filter (· != σ) ++ kcSpare σ p.1).getD F

/-- The codeword given to a request, if it is served. -/
private def kcOut (F : List (List Bool)) (r : Option (ℕ × ℕ)) : Option (List Bool) :=
  r.bind fun p => (kcPick p.1 F).map fun σ => kcCode σ p.1

section Computability

@[fun_prop]
private theorem list_filter' {α β : Type*} [Primcodable α] [Primcodable β] {f : α → List β}
    {p : α → β → Bool} (hf : Primrec f) (hp : Primrec fun q : α × β => p q.1 q.2) :
    Primrec fun a => (f a).filter (p a) :=
  (Primrec.listFilterMap' (g := fun a b => Option.guard (p a) b) hf (by
    unfold Option.guard; primrec)).of_eq fun a => by rw [List.filterMap_eq_filter]

private theorem kcPick_primrec : Primrec fun p : ℕ × List (List Bool) => kcPick p.1 p.2 := by
  unfold kcPick List.argmax List.argAux
  primrec

@[fun_prop]
private theorem kcPick_primrec' {α : Type*} [Primcodable α] {f : α → ℕ}
    {g : α → List (List Bool)} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => kcPick (f a) (g a) :=
  kcPick_primrec.comp (hf.pair hg)

private theorem kcStep_primrec :
    Primrec fun p : List (List Bool) × Option (ℕ × ℕ) => kcStep p.1 p.2 := by
  have h (F : List (List Bool)) (σ : List Bool) :
      F.filter (· != σ) = F.filter fun τ => !decide (τ = σ) :=
    List.filter_congr fun τ _ => by by_cases h : τ = σ <;> simp [h]
  unfold kcStep kcSpare
  simp only [h]
  primrec

private theorem kcOut_primrec :
    Primrec fun p : List (List Bool) × Option (ℕ × ℕ) => kcOut p.1 p.2 := by
  unfold kcOut kcCode
  primrec

end Computability

section Requests

variable (req : ℕ → Option (ℕ × ℕ))

/-- The free strings before request `i`. -/
private def freeAt : ℕ → List (List Bool)
  | 0 => [[]]
  | i + 1 => kcStep (freeAt i) (req i)

/-- The codeword of request `i`. -/
private def codeAt (i : ℕ) : Option (List Bool) := kcOut (freeAt req i) (req i)

/-- The length asked for by request `i` (`0` if there is none). -/
private def reqLen (i : ℕ) : ℕ := ((req i).map Prod.fst).getD 0

private theorem reqLen_of_eq_some {i d y : ℕ} (hi : req i = some (d, y)) : reqLen req i = d := by
  simp [reqLen, hi]

/-- The weight `2^{-d}` of request `i`. -/
private noncomputable def reqWt (i : ℕ) : ℝ :=
  if (req i).isSome then (2 : ℝ)⁻¹ ^ reqLen req i else 0

/-- The weight of the requests before `i`. -/
private noncomputable def reqMass (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, reqWt req j

private theorem reqWt_nonneg (i : ℕ) : 0 ≤ reqWt req i := by unfold reqWt; split <;> positivity

private theorem reqMass_succ (i : ℕ) : reqMass req (i + 1) = reqMass req i + reqWt req i :=
  Finset.sum_range_succ _ _

private theorem ofReal_reqWt (i : ℕ) :
    ENNReal.ofReal (reqWt req i) = reqWeight (req i) := by
  unfold reqWt reqLen
  rcases req i with _ | ⟨d, y⟩
  · simp
  · simp only [Option.isSome_some, ↓reduceIte, Option.map_some, Option.getD_some,
      reqWeight_some]
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num

/-- The hypothesis of `kraft_chaitin` bounds the real partial sums. -/
private theorem reqMass_le_one (h : ∑' i, reqWeight (req i) ≤ 1)
    (n : ℕ) :
    reqMass req n ≤ 1 := by
  refine ENNReal.ofReal_le_one.1 ?_
  rw [reqMass, ENNReal.ofReal_sum_of_nonneg fun i _ => reqWt_nonneg req i]
  simp only [ofReal_reqWt]
  exact (sum_le_tsum _).trans h

private theorem reqWt_of_eq_some {i d y : ℕ} (hi : req i = some (d, y)) :
    reqWt req i = 2⁻¹ ^ d := by
  simp [reqWt, hi, reqLen_of_eq_some req hi]

/-- Some free string serves request `i`, when the requests up to `i` weigh at most `1`. -/
private theorem exists_kcPick {i d y : ℕ} (hi : req i = some (d, y))
    (hlen : ((freeAt req i).map List.length).Nodup)
    (hmass : mass (freeAt req i) + reqMass req i = 1) (hS : reqMass req (i + 1) ≤ 1) :
    ∃ σ, kcPick d (freeAt req i) = some σ := by
  rw [reqMass_succ, reqWt_of_eq_some req hi] at hS
  exact Option.ne_none_iff_exists'.1 (kcPick_ne_none hlen (by linarith))

/-- The invariant of the allocation. -/
private theorem freeAt_inv (hS : ∀ n, reqMass req n ≤ 1) : ∀ i,
    (freeAt req i).Pairwise Incomp ∧ ((freeAt req i).map List.length).Nodup ∧
      (∀ j < i, ∀ u ∈ codeAt req j, ∀ τ ∈ freeAt req i, Incomp u τ) ∧
      mass (freeAt req i) + reqMass req i = 1
  | 0 => ⟨List.pairwise_singleton _ _, List.nodup_singleton _,
      fun _ h => absurd h (Nat.not_lt_zero _), by simp [freeAt, mass, reqMass]⟩
  | i + 1 => by
    obtain ⟨hF, hlen, hold, hmass⟩ := freeAt_inv hS i
    rcases hi : req i with _ | ⟨d, y⟩
    · have hw : reqWt req i = 0 := by simp [reqWt, hi]
      have hfree : freeAt req (i + 1) = freeAt req i := by simp [freeAt, kcStep, hi]
      have hcode : codeAt req i = none := by simp [codeAt, kcOut, hi]
      rw [hfree, reqMass_succ, hw, add_zero]
      refine ⟨hF, hlen, fun j hj u hu τ hτ => ?_, hmass⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hold j hj u hu τ hτ
      · simp [hcode] at hu
    · obtain ⟨σ, hσ⟩ := exists_kcPick req hi hlen hmass (hS (i + 1))
      obtain ⟨hσF, hσd, -⟩ := kcPick_some hσ
      have hfree : freeAt req (i + 1) = (freeAt req i).filter (· != σ) ++ kcSpare σ d := by
        simp [freeAt, kcStep, hi, hσ]
      have hcode : codeAt req i = some (kcCode σ d) := by simp [codeAt, kcOut, hi, hσ]
      rw [hfree, reqMass_succ, reqWt_of_eq_some req hi]
      refine ⟨pairwise_step hF hσF, nodup_length_step hlen hσ, fun j hj u hu τ hτ => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · obtain ⟨ρ, hρ, hρτ⟩ := exists_prefix_step hσF hτ
          exact (hold j hj u hu ρ hρ).of_prefix hρτ
        · rw [hcode, Option.mem_some_iff] at hu
          subst hu
          exact incomp_code_step hF hσF hτ
      · have := mass_step (d := d) hF hσF hσd
        linarith

private theorem codeAt_some {i : ℕ} {u : List Bool} (h : codeAt req i = some u) :
    ∃ σ ∈ freeAt req i, σ <+: u := by
  unfold codeAt at h
  rcases hi : req i with _ | ⟨d, y⟩ <;> rw [hi] at h
  · simp [kcOut] at h
  · simp only [kcOut, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨σ, hσ, rfl⟩ := h
    exact ⟨σ, (kcPick_some hσ).1, List.prefix_append _ _⟩

/-- No codeword is a prefix of the codeword of another request. -/
private theorem codeAt_prefix (hS : ∀ n, reqMass req n ≤ 1) {i j : ℕ} {u v : List Bool}
    (hu : codeAt req i = some u) (hv : codeAt req j = some v) (h : u <+: v) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · obtain ⟨σ, hσ, hσv⟩ := codeAt_some req hv
    exact (((freeAt_inv req hS j).2.2.1 i hl u hu σ hσ).of_prefix hσv).1 h
  · obtain ⟨σ, hσ, hσu⟩ := codeAt_some req hu
    exact (((freeAt_inv req hS i).2.2.1 j hl v hv σ hσ).of_prefix hσu).2 h

/-- Request `i` gets a codeword of length `dᵢ`. -/
private theorem exists_codeAt (hS : ∀ n, reqMass req n ≤ 1) {i d y : ℕ}
    (hi : req i = some (d, y)) : ∃ u, codeAt req i = some u ∧ u.length = d := by
  obtain ⟨-, hlen, -, hmass⟩ := freeAt_inv req hS i
  obtain ⟨σ, hσ⟩ := exists_kcPick req hi hlen hmass (hS (i + 1))
  exact ⟨kcCode σ d, by simp [codeAt, kcOut, hi, hσ], length_kcCode (kcPick_some hσ).2.1⟩

/-! ## The machine -/

/-- Search for the request whose codeword is `x`, and output its value. -/
private noncomputable def kcMachine (x : List Bool) : Part ℕ :=
  (rfindB (fun x i => decide (codeAt req i = some x)) x).map
    fun i => ((req i).map Prod.snd).getD 0

private theorem mem_kcMachine (hS : ∀ n, reqMass req n ≤ 1) {i d y : ℕ} {u : List Bool}
    (hi : req i = some (d, y)) (hu : codeAt req i = some u) : y ∈ kcMachine req u := by
  obtain ⟨k, hk, hspec⟩ := exists_mem_rfindB
    (b := fun x k => decide (codeAt req k = some x)) (a := u) (i := i) (by simp [hu])
  obtain rfl := codeAt_prefix req hS (of_decide_eq_true hspec) hu (List.prefix_refl _)
  exact Part.mem_map_iff _ |>.2 ⟨k, hk, by simp [hi]⟩

private theorem kcMachine_dom {x : List Bool} (h : (kcMachine req x).Dom) :
    ∃ i, codeAt req i = some x := by
  obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 ((Part.map_Dom _ _).mp h)
  exact ⟨k, of_decide_eq_true (rfindB_spec hk)⟩

private theorem kcMachine_prefixFree (hS : ∀ n, reqMass req n ≤ 1) :
    IsPrefixFree {x | (kcMachine req x).Dom} := by
  rw [isPrefixFree_iff]
  intro u v hu huv
  obtain ⟨i, hi⟩ := kcMachine_dom req hu
  obtain ⟨j, hj⟩ := kcMachine_dom req huv
  obtain rfl := codeAt_prefix req hS hi hj (List.prefix_append u v)
  simpa [hi] using hj

section Computability

variable {req}
variable (hreq : Primrec req)
include hreq

@[fun_prop]
private theorem freeAt_primrec : Primrec (freeAt req) := by
  have hstep : Primrec₂ fun (i : ℕ) (F : List (List Bool)) => kcStep F (req i) :=
    kcStep_primrec.comp (Primrec.snd.pair (hreq.comp Primrec.fst))
  refine (Primrec.nat_rec₁ [[]] hstep).of_eq fun i => ?_
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (kcStep · (req i)) ih

@[fun_prop]
private theorem codeAt_primrec : Primrec (codeAt req) :=
  kcOut_primrec.comp ((freeAt_primrec hreq).pair hreq)

private theorem kcMachine_partrec : Partrec (kcMachine req) := by
  refine Partrec.map (rfindB_partrec (Primrec₂.to_comp ?_)) (Primrec₂.to_comp ?_) <;> primrec

end Computability

end Requests

/-- The Kraft–Chaitin machine for requests indexed by `ℕ`. -/
private theorem exists_kraftChaitin_machine_nat {req : ℕ → Option (ℕ × ℕ)} (hreq : Primrec req)
    (hW : ∑' i, reqWeight (req i) ≤ 1) :
    ∃ C : List Bool →. ℕ, Partrec C ∧ IsPrefixFree {x | (C x).Dom} ∧
      ∀ i d y, req i = some (d, y) → K C y ≤ d := by
  have hS := reqMass_le_one req hW
  refine ⟨kcMachine req, kcMachine_partrec hreq, kcMachine_prefixFree req hS, fun i d y hi => ?_⟩
  obtain ⟨u, hu, hlen⟩ := exists_codeAt req hS hi
  exact hlen ▸ K_le_length (mem_kcMachine req hS hi hu)

/-- **The Kraft–Chaitin machine** (Chaitin 1975). Primitive recursive requests `(d, y)` of
total weight at most `1` are met, each with a program of length `d`, by a partial computable
machine with prefix-free domain. A primitive recursive `req` is no loss over a computable or
c.e. list of requests: `exists_kraftChaitin_machine_re` takes a c.e. set and lists its elements
with a primitive recursive `req` (`reqRE`), padding with `none`. -/
theorem exists_kraftChaitin_machine {ι : Type*} [Primcodable ι] {req : ι → Option (ℕ × ℕ)}
    (hreq : Primrec req) (hW : ∑' i, reqWeight (req i) ≤ 1) :
    ∃ C : List Bool →. ℕ, Partrec C ∧ IsPrefixFree {x | (C x).Dom} ∧
      ∀ i d y, req i = some (d, y) → K C y ≤ d := by
  let req' : ℕ → Option (ℕ × ℕ) := fun n => (Encodable.decode₂ ι n).bind req
  have hW' : ∑' n, reqWeight (req' n) ≤ 1 := by
    rw [← Function.Injective.tsum_eq (Encodable.encode_injective (α := ι))
      (f := fun n => reqWeight (req' n))]
    · simpa [req', Encodable.encodek₂] using hW
    · intro n hn
      rcases hd : Encodable.decode₂ ι n with _ | i
      · simp [req', hd] at hn
      · exact ⟨i, Encodable.mem_decode₂.1 hd⟩
  have hreq' : Primrec req' := by unfold req'; primrec
  obtain ⟨C, hC, hpf, hK⟩ := exists_kraftChaitin_machine_nat hreq' hW'
  exact ⟨C, hC, hpf, fun i d y hi => hK (Encodable.encode i) d y (by simp [req', hi])⟩

/-- **Kraft–Chaitin** for an optimal machine `M`: primitive recursive requests of total weight
at most `1` are met by `M` up to a constant (`exists_kraftChaitin_machine` and invariance). -/
theorem IsOptimal.kraft_chaitin {M : List Bool →. ℕ} (hM : IsOptimal M)
    {ι : Type*} [Primcodable ι] {req : ι → Option (ℕ × ℕ)} (hreq : Primrec req)
    (hW : ∑' i, reqWeight (req i) ≤ 1) :
    ∃ c : ℕ, ∀ i d y, req i = some (d, y) → K M y ≤ (d + c : ℕ) := by
  obtain ⟨C, hC, hpf, hK⟩ := exists_kraftChaitin_machine hreq hW
  obtain ⟨c, hc⟩ := hM.invariance C hC hpf
  refine ⟨c, fun i d y hi => ?_⟩
  calc K M y ≤ K C y + c := hc y
    _ ≤ d + c := by gcongr; exact hK i d y hi
    _ = _ := by push_cast; rfl

/-! ## A c.e. set of requests -/

section RE

variable {W : ℕ × ℕ → Prop} (hW : REPred W)

/-- Stage `s` is the first at which the enumeration of `W` lists `p`. -/
private noncomputable def firstAt (p : ℕ × ℕ) (s : ℕ) : Bool :=
  enumAt hW s p && (List.range s).all fun t => !enumAt hW t p

/-- Request `p` at the first stage at which `W` lists it. -/
private noncomputable def reqRE (q : (ℕ × ℕ) × ℕ) : Option (ℕ × ℕ) :=
  bif firstAt hW q.1 q.2 then some q.1 else none

private theorem firstAt_iff {p : ℕ × ℕ} {s : ℕ} : firstAt hW p s = true ↔
    enumAt hW s p = true ∧ ∀ t < s, enumAt hW t p = false := by
  simp [firstAt]

private theorem firstAt_unique {p : ℕ × ℕ} {s s' : ℕ} (h : firstAt hW p s = true)
    (h' : firstAt hW p s' = true) : s = s' := by
  rw [firstAt_iff] at h h'
  rcases lt_trichotomy s s' with hl | rfl | hl
  · simp [h'.2 s hl] at h
  · rfl
  · simp [h.2 s' hl] at h'

private theorem mem_of_firstAt {p : ℕ × ℕ} {s : ℕ} (h : firstAt hW p s = true) : W p :=
  enumAt_sound hW ((firstAt_iff hW).1 h).1

private theorem exists_firstAt {p : ℕ × ℕ} (h : W p) : ∃ s, firstAt hW p s = true := by
  classical
  have hex := enumAt_complete hW h
  exact ⟨Nat.find hex, (firstAt_iff hW).2 ⟨Nat.find_spec hex, fun t ht => by
    simpa using Nat.find_min hex ht⟩⟩

private theorem reqRE_primrec : Primrec (reqRE hW) := by
  unfold reqRE firstAt; primrec

open Classical in
private theorem tsum_reqRE (hwt : ∑' p, (if W p then (2⁻¹ : ℝ≥0∞) ^ p.1 else 0) ≤ 1) :
    ∑' q, reqWeight (reqRE hW q) ≤ 1 := by
  refine le_trans (le_of_eq ?_) hwt
  rw [tsum_prod']
  refine tsum_congr fun p => ?_
  by_cases hp : W p
  · obtain ⟨s, hs⟩ := exists_firstAt hW hp
    rw [tsum_eq_single s]
    · simp [reqRE, hs, hp]
    · intro t ht
      have : firstAt hW p t = false := by
        by_contra h
        exact ht (firstAt_unique hW (by simpa using h) hs)
      simp [reqRE, this]
  · have : ∀ s, firstAt hW p s = false := fun s => by
      by_contra h
      exact hp (mem_of_firstAt hW (by simpa using h))
    simp [reqRE, this, hp]

end RE

open Classical in
/-- **Kraft–Chaitin for a c.e. set of requests.** If `W` is a c.e. set of pairs `(d, y)` with
`∑_{(d, y) ∈ W} 2^{-d} ≤ 1`, then `K_M(y) ≤ d + c` for every `(d, y) ∈ W`. -/
theorem IsOptimal.kraft_chaitin_re {M : List Bool →. ℕ} (hM : IsOptimal M)
    {W : ℕ × ℕ → Prop} (hW : REPred W)
    (hwt : ∑' p, (if W p then (2⁻¹ : ℝ≥0∞) ^ p.1 else 0) ≤ 1) :
    ∃ c : ℕ, ∀ d y, W (d, y) → K M y ≤ (d + c : ℕ) := by
  obtain ⟨c, hc⟩ := hM.kraft_chaitin (reqRE_primrec hW) (tsum_reqRE hW hwt)
  refine ⟨c, fun d y h => ?_⟩
  obtain ⟨s, hs⟩ := exists_firstAt hW h
  exact hc ((d, y), s) d y (by simp [reqRE, hs])

open Classical in
/-- **The Kraft–Chaitin machine for a c.e. set of requests.** -/
theorem exists_kraftChaitin_machine_re {W : ℕ × ℕ → Prop} (hW : REPred W)
    (hwt : ∑' p, (if W p then (2⁻¹ : ℝ≥0∞) ^ p.1 else 0) ≤ 1) :
    ∃ C : List Bool →. ℕ, Partrec C ∧ IsPrefixFree {x | (C x).Dom} ∧
      ∀ d y, W (d, y) → K C y ≤ d := by
  obtain ⟨C, hC, hpf, hK⟩ := exists_kraftChaitin_machine (reqRE_primrec hW) (tsum_reqRE hW hwt)
  refine ⟨C, hC, hpf, fun d y h => ?_⟩
  obtain ⟨s, hs⟩ := exists_firstAt hW h
  exact hK ((d, y), s) d y (by simp [reqRE, hs])

/-! ## Computable requests -/

section Computable

variable {ι : Type*} [Primcodable ι] {req : ι → Option (ℕ × ℕ)}

private theorem range_re (hreq : Computable req) : REPred fun p => ∃ i, req i = some p := by
  have he : Computable₂ fun a b : Option (ℕ × ℕ) => decide (a = b) :=
    (by primrec : Primrec₂ fun a b : Option (ℕ × ℕ) => decide (a = b)).to_comp
  exact (REPred.of_exists_computable (b := fun p i => decide (req i = some p))
    (he.comp (hreq.comp Computable.snd) (Computable.option_some.comp Computable.fst)).to₂).of_eq
    fun p => by simp

omit [Primcodable ι] in
open Classical in
/-- The weight of the set of requests is at most the weight of the list. -/
private theorem tsum_range_le (f : ℕ × ℕ → ℝ≥0∞) :
    ∑' p, (if ∃ i, req i = some p then f p else 0) ≤ ∑' i, (req i).elim 0 f := by
  calc ∑' p, (if ∃ i, req i = some p then f p else 0)
      ≤ ∑' p, ∑' i, (if req i = some p then f p else 0) := by
        refine tsum_le_tsum fun p => ?_
        split
        · next h =>
          obtain ⟨i, hi⟩ := h
          exact le_of_eq_of_le (by simp [hi]) (le_tsum _ i)
        · exact zero_le
    _ = ∑' i, ∑' p, (if req i = some p then f p else 0) := tsum_comm
    _ = ∑' i, (req i).elim 0 f := by
        refine tsum_congr fun i => ?_
        rcases hi : req i with _ | q
        · simp
        · rw [tsum_eq_single q fun p hp => by simp [Ne.symm hp]]
          simp

/-- **The Kraft–Chaitin machine for computable requests.** -/
theorem exists_kraftChaitin_machine_computable (hreq : Computable req)
    (hW : ∑' i, reqWeight (req i) ≤ 1) :
    ∃ C : List Bool →. ℕ, Partrec C ∧ IsPrefixFree {x | (C x).Dom} ∧
      ∀ i d y, req i = some (d, y) → K C y ≤ d := by
  classical
  obtain ⟨C, hC, hpf, hK⟩ := exists_kraftChaitin_machine_re (range_re hreq)
    ((tsum_range_le _).trans hW)
  exact ⟨C, hC, hpf, fun i d y hi => hK d y ⟨i, hi⟩⟩

/-- **Kraft–Chaitin for computable requests**, for an optimal machine `M`. -/
theorem IsOptimal.kraft_chaitin_computable {M : List Bool →. ℕ} (hM : IsOptimal M)
    (hreq : Computable req) (hW : ∑' i, reqWeight (req i) ≤ 1) :
    ∃ c : ℕ, ∀ i d y, req i = some (d, y) → K M y ≤ (d + c : ℕ) := by
  classical
  obtain ⟨c, hc⟩ := hM.kraft_chaitin_re (range_re hreq) ((tsum_range_le _).trans hW)
  exact ⟨c, fun i d y hi => hc d y ⟨i, hi⟩⟩

end Computable

end Chaitin.AIT
