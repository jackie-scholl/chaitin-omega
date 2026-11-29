import Chaitin.U.Tail
import Chaitin.U.Explore

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# The fused explorer equals `exploreC`

`exploreF_eq`: on a state reached by parsing, `exploreF fuel (mkFused tb ok)` (in
`Chaitin.U.Explore`) gives what `exploreC (baseVerdict fuel) (tb.potIf ok) false` gives. Then
`tailBoundsBasePar_eq` and `tailBounds_of_jobsFrom` carry `exploreC_sound` over to the parallel
explorer and the chunked certificates, which run the fused one.

The two explorers differ only one character above the leaves (`leaves_eq`). There each child
is a leaf, and its value depends only on its key, except through `extraDead` for a closing child
(`exploreC_leaf`, `extraDead_plain`, `extraDead_closing`). `feed_norm` and its converse
`feed_isSome_of_norm` show that the parser accepts exactly the characters the key accepts, into
the same key, so the per-key sums of `mkFused` add up the same children.
-/

namespace Chaitin.U

/-! ## Keys and their indices -/

theorem allModes_idx_ok : (allModes.zipIdx.all fun (m, i) => m.idx == i) = true := by
  decide +kernel

theorem allModes_getElem_idx (m : Mode) (hm : ∀ b, m ≠ .data b) : allModes[m.idx]? = some m.norm := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (m.norm_mem_allModes hm)
  have := List.all_eq_true.mp allModes_idx_ok (m.norm, i) (List.mem_zipIdx_iff_getElem?.mpr ?_)
  · simp only [beq_iff_eq, Mode.idx_norm] at this
    rw [this, List.getElem?_eq_getElem hi, hget]
  · simp [List.getElem?_eq_getElem hi, hget]

/-- The candidates are the alphabet minus characters that the parser rejects. -/
theorem charsFor_eq (ps : PState) (hp : ∀ b, ps.mode ≠ .data b) :
    charsFor ps = alphaBits.filter fun cb => (feed ps.norm cb.1).isSome := by
  simp [charsFor, charTable, allModes_getElem_idx _ hp, PState.norm]

theorem idx_lt_length {m : Mode} (hm : ∀ b, m ≠ .data b) : m.idx < allModes.length := by
  have h := allModes_getElem_idx m hm
  rw [List.getElem?_eq_some_iff] at h
  exact h.1

theorem charTable_idx {ps : PState} (hp : ∀ b, ps.mode ≠ .data b) :
    charTable[ps.mode.idx]? = some (charsFor ps) := by
  have hlt : ps.mode.idx < charTable.size := by
    simpa [charTable] using idx_lt_length hp
  simp [charsFor, Array.getElem?_eq_getElem hlt]

/-! ## The invariant -/

theorem PState.init_fewArgs : PState.init.FewArgs := fun _ _ _ h => by cases h

theorem PState.init_argsFit : PState.init.ArgsFit := fun _ _ _ h => by cases h

/-! ## The children of a character boundary -/

theorem Mode.closing_norm (m : Mode) : m.norm.closing = m.closing := by
  cases m with
  | idle => rfl
  | data => rfl
  | ops op args tok =>
    cases args with
    | nil => cases tok <;> rfl
    | cons a as =>
      obtain ⟨k, hk⟩ : ∃ k, min (as.length + 1) 2 = k + 1 := ⟨min as.length 1, by omega⟩
      simp only [Mode.norm, List.length_cons, hk, List.replicate_succ]
      cases tok <;> rfl

theorem leafPot_norm (tb : Tables) (ok : Bool) (m : Mode) : leafPot tb ok m.norm = leafPot tb ok m := by
  cases m with
  | idle => rfl
  | data => rfl
  | ops op args tok =>
    have h := Mode.idx_norm (.ops op args tok)
    simp only [Mode.norm] at h ⊢
    simp only [leafPot, Tables.potIf, Tables.pot, h]

theorem opOf_dump {c : Code} (h : opOf c = some .dump) : c.val = 47 := by
  unfold opOf at h
  split at h <;> simp_all

theorem PState.close_nregs {s s' : PState} (h : s.close = some s') : s'.nregs = s.nregs := by
  unfold PState.close at h
  split at h
  · cases h; rfl
  · cases ha : (‹Tok›).finish <;> simp_all [bind, Option.bind]
    split at h <;> simp_all
    obtain ⟨-, rfl⟩ := h
    rfl
  · cases h

theorem PState.close_done {s s' : PState} (h : s.close = some s') : s.close.map (·.done) = some s'.done := by
  simp [h]

/-- Only `%` leads to data mode. -/
theorem feed_data_percent {s s' : PState} {c : Code} (h : feed s c = some s') {b : List Bool}
    (hd : s'.mode = .data b) : c.val = 37 := by
  have hop : ∀ t : PState, t.mode = .idle → t.opcode c = some s' → False := by
    intro t ht h'
    unfold PState.opcode at h'
    split at h' <;> cases h' <;> simp_all
  unfold feed at h
  rcases hm : s.mode with _ | ⟨op, args, tok⟩ | bits <;> rw [hm] at h <;> simp only at h
  · split at h
    · assumption
    · exact (hop s hm h).elim
  · by_contra hc
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; simp at hd)
      | (cases hcl : s.close with
          | none => simp [hcl] at h
          | some s1 =>
            simp only [hcl, bind, Option.bind] at h
            exact hop s1 (PState.close_idle hm hcl) h)
  · cases h

/-- After a closing character other than `/` and `%`, the finished instructions are
`closeDone`. -/
theorem feed_closing {s s' : PState} {c : Code} (h : feed s c = some s')
    (hc : s'.mode.closing = true) (h47 : c.val ≠ 47) :
    closeDone s = some s'.done ∧ s'.nregs = s.nregs := by
  have hop : ∀ t : PState, t.opcode c = some s' → s'.done = t.done ∧ s'.nregs = t.nregs := by
    intro t h'
    unfold PState.opcode at h'
    split at h'
    · cases h'; exact ⟨rfl, rfl⟩
    · next hd => exact absurd (opOf_dump hd) h47
    · cases h'
  unfold feed at h
  rcases hm : s.mode with _ | ⟨op, args, tok⟩ | bits <;> rw [hm] at h <;> simp only at h
  · split at h
    · cases h; simp [Mode.closing] at hc
    · obtain ⟨h1, h2⟩ := hop s h
      simp [closeDone, hm, h1, h2]
  · repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; simp [Mode.closing] at hc)
      | (cases hcl : s.close with
          | none => simp [hcl] at h
          | some s1 =>
            simp only [hcl, bind, Option.bind] at h
            first
              | (cases h; simp [Mode.closing] at hc)
              | (obtain ⟨h1, h2⟩ := hop s1 h
                 simp [closeDone, hm, hcl, h1, h2, PState.close_nregs hcl]))
  · cases h

theorem exploreC_leaf (fuel : Nat) (pot : BState → Nat) (rev : List Bool) {ps : PState}
    (hp : ∀ b, ps.mode ≠ .data b) :
    exploreC (baseVerdict fuel) pot false 0 rev ⟨ps, 0, 0⟩ =
      if extraDead ⟨ps, 0, 0⟩ then (0, 0) else (0, pot ⟨ps, 0, 0⟩) := by
  have hc : classifyState fuel ⟨ps, 0, 0⟩ = .split := by
    unfold classifyState
    split
    · next b hb => exact absurd hb (hp b)
    · rfl
  rw [exploreC.eq_def]
  simp only [baseVerdict, stateVerdict_eq, hc]
  cases he : extraDead ⟨ps, 0, 0⟩ <;> simp

theorem extraDead_plain {ps : PState} (hp : ∀ b, ps.mode ≠ .data b)
    (hc : ps.mode.closing = false) : extraDead ⟨ps, 0, 0⟩ = false := by
  rcases ps with ⟨d, n, m⟩
  cases m with
  | idle => simp [Mode.closing] at hc
  | data b => exact absurd rfl (hp b)
  | ops op args tok =>
    cases args <;> cases tok <;> simp_all [Mode.closing, extraDead, cfgWorthIt, counterCheck]

theorem extraDead_closing {ps : PState} (hc : ps.mode.closing = true) :
    extraDead ⟨ps, 0, 0⟩ = extraDead ⟨⟨ps.done, ps.nregs, .idle⟩, 0, 0⟩ := by
  rcases ps with ⟨d, n, m⟩
  cases m with
  | idle => rfl
  | data b => simp [Mode.closing] at hc
  | ops op args tok =>
    cases args <;> cases tok <;> simp_all [Mode.closing, extraDead, cfgWorthIt, counterCheck]

theorem badLetter_min (ps : PState) (c : Code) :
    ps.badLetter c = (⟨[], min ps.nregs 26, .idle⟩ : PState).badLetter c := by
  unfold PState.badLetter Code.isLetter
  by_cases h1 : 97 ≤ c.val <;> by_cases h2 : c.val ≤ 122 <;> simp only [h1, h2, decide_true,
    decide_false, Bool.true_and, Bool.false_and, Bool.and_false]
  simp only [decide_eq_decide]
  omega

/-! ## Sums over the characters -/

/-- The sum of `f` over the characters of `L`. -/
def psum (f : Code → Nat × Nat) (L : List (Code × List Bool)) : Nat × Nat :=
  L.foldr (fun cb acc => addPair (f cb.1) acc) (0, 0)

theorem sumChars_eq_psum (ps : PState) (rev : List Bool) (k : PState → List Bool → Nat × Nat)
    (L : List (Code × List Bool)) :
    sumChars ps false rev k L = psum (fun c => if ps.badLetter c then (0, 0) else
      match feed ps c with
      | none => (0, 0)
      | some ps' => k ps' rev) L := by
  induction L with
  | nil => rfl
  | cons cb L ih =>
    obtain ⟨c, bits⟩ := cb
    simp only [sumChars, psum, List.foldr_cons] at ih ⊢
    rw [← ih]
    split
    · simp [addPair_zero_left]
    · split <;> simp_all [addPair_zero_left]

theorem psum_filter (f : Code → Nat × Nat) (q : Code → Bool) (L : List (Code × List Bool)) :
    psum f (L.filter fun cb => q cb.1) = psum (fun c => if q c then f c else (0, 0)) L := by
  induction L with
  | nil => rfl
  | cons cb L ih =>
    simp only [psum, List.filter_cons, List.foldr_cons] at ih ⊢
    split <;> simp_all [addPair_zero_left]

theorem psum_add (f g : Code → Nat × Nat) (L : List (Code × List Bool)) :
    psum (fun c => addPair (f c) (g c)) L = addPair (psum f L) (psum g L) := by
  induction L with
  | nil => rfl
  | cons cb L ih =>
    simp only [psum, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [addPair]
    ext <;> simp <;> omega

theorem psum_snd (h : Code → Nat) (L : List (Code × List Bool)) :
    psum (fun c => (0, h c)) L = (0, L.foldr (fun cb a => h cb.1 + a) 0) := by
  induction L with
  | nil => rfl
  | cons cb L ih =>
    simp only [psum, List.foldr_cons] at ih ⊢
    rw [ih]
    simp [addPair]

/-- The sum of `h` over the characters of `L`. -/
def nsum (h : Code → Nat) (L : List (Code × List Bool)) : Nat := L.foldr (fun cb a => h cb.1 + a) 0

theorem nsum_add (f g : Code → Nat) (L : List (Code × List Bool)) :
    nsum (fun c => f c + g c) L = nsum f L + nsum g L := by
  induction L with
  | nil => rfl
  | cons cb L ih => simp only [nsum, List.foldr_cons] at ih ⊢; omega

theorem nsum_ite (b : Bool) (f : Code → Nat) (L : List (Code × List Bool)) :
    nsum (fun c => if b then f c else 0) L = if b then nsum f L else 0 := by
  cases b
  · induction L with
    | nil => rfl
    | cons cb L ih => simp only [nsum, List.foldr_cons] at ih ⊢; simp
  · rfl

theorem sumChars_congr_false {ps : PState} {rev rev' : List Bool}
    {k k' : PState → List Bool → Nat × Nat}
    (h : ∀ c ps', feed ps c = some ps' → k ps' rev = k' ps' rev') :
    ∀ L, sumChars ps false rev k L = sumChars ps false rev' k' L := by
  intro L
  induction L with
  | nil => rfl
  | cons cb L ih =>
    obtain ⟨c, bits⟩ := cb
    simp only [sumChars, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ih
    · split
      · exact ih
      · next ps' hf => rw [h c ps' hf, ih]

theorem exploreC_zero_rev (fuel : Nat) (pot : BState → Nat) (rev rev' : List Bool) (s : BState) :
    exploreC (baseVerdict fuel) pot false 0 rev s = exploreC (baseVerdict fuel) pot false 0 rev' s := by
  rw [exploreC.eq_def, exploreC.eq_def]
  rfl

/-! ## One character above the leaves -/

theorem row_getD (tb : Tables) (ok cls : Bool) {ps : PState} (hp : ∀ b, ps.mode ≠ .data b) :
    ((Array.range (27 * allModes.length)).map fun j =>
      classSum tb ok ⟨[], 26, allModes.getD (j / 27) .idle⟩ ((charTable[j / 27]?).getD alphaBits)
        (j % 27) cls).getD (27 * ps.mode.idx + min ps.nregs 26) 0 =
      nsum (classVal tb ok ps.norm (min ps.nregs 26) cls) (charsFor ps) := by
  have hlt := idx_lt_length hp
  have hj : 27 * ps.mode.idx + min ps.nregs 26 < 27 * allModes.length := by omega
  have h1 : (27 * ps.mode.idx + min ps.nregs 26) / 27 = ps.mode.idx := by omega
  have h2 : (27 * ps.mode.idx + min ps.nregs 26) % 27 = min ps.nregs 26 := by omega
  have hm : allModes.getD ps.mode.idx .idle = ps.mode.norm := by
    simp [List.getD_eq_getElem?_getD, allModes_getElem_idx _ hp]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hj,
    ↓reduceIte, Option.map_some, Option.getD_some, h1, h2, hm, charTable_idx hp]
  rfl

/-- A leaf child's value in `sumChars`. -/
def leafG (fuel : Nat) (tb : Tables) (ok : Bool) (rev : List Bool) (ps : PState) (c : Code) :
    Nat × Nat :=
  if ps.badLetter c then (0, 0) else
    match feed ps c with
    | none => (0, 0)
    | some ps' => exploreC (baseVerdict fuel) (tb.potIf ok) false 0 rev ⟨ps', 0, 0⟩

/-- Each child splits into its exact part (`%` and `/`) and its plain and closing parts. -/
theorem leafG_split (fuel : Nat) (tb : Tables) (ok : Bool) (rev : List Bool) {ps : PState}
    (hfa : ps.FewArgs) (hfit : ps.ArgsFit) (on : Bool)
    (hon : ∀ d, closeDone ps = some d → on = !extraDead ⟨⟨d, ps.nregs, .idle⟩, 0, 0⟩) (c : Code) :
    leafG fuel tb ok rev ps c =
      addPair (if (c.val == 37 || c.val == 47) then leafG fuel tb ok rev ps c else (0, 0))
        (0, classVal tb ok ps.norm (min ps.nregs 26) false c +
          (if on then classVal tb ok ps.norm (min ps.nregs 26) true c else 0)) := by
  by_cases hpc : (c.val == 37 || c.val == 47) = true
  · have h0 : ∀ cls, classVal tb ok ps.norm (min ps.nregs 26) cls c = 0 := by
      intro cls; simp [classVal, hpc]
    simp [hpc, h0, addPair]
  simp only [hpc]
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hpc
  obtain ⟨hc37, hc47⟩ := hpc
  by_cases hb : ps.badLetter c = true
  · have hb' : (⟨[], min ps.nregs 26, .idle⟩ : PState).badLetter c = true := by
      rw [← badLetter_min]; exact hb
    simp [leafG, classVal, hb, hb', addPair]
  have hb' : (⟨[], min ps.nregs 26, .idle⟩ : PState).badLetter c = false := by
    rw [← badLetter_min]; simpa using hb
  cases hk : feed ps.norm c with
  | none =>
    have hf : feed ps c = none := by
      cases hf : feed ps c with
      | none => rfl
      | some ps' =>
        obtain ⟨t, ht, -⟩ := feed_norm hfa hf
        rw [hk] at ht; cases ht
    simp [leafG, classVal, hb, hf, hk, addPair]
  | some t =>
    obtain ⟨ps', hf⟩ := Option.isSome_iff_exists.mp
      (feed_isSome_of_norm hfa hfit (by simpa using hb) (by simp [hk]))
    obtain ⟨t', ht', htm⟩ := feed_norm hfa hf
    rw [hk] at ht'
    cases ht'
    have hp' : ∀ b, ps'.mode ≠ .data b := fun b hb' => hc37 (feed_data_percent hf hb')
    have hcl : t.mode.closing = ps'.mode.closing := by
      rw [← Mode.closing_norm t.mode, htm, Mode.closing_norm]
    have hpot : leafPot tb ok t.mode = tb.potIf ok ⟨ps', 0, 0⟩ := by
      rw [← leafPot_norm, htm, leafPot_norm]
      rfl
    have hG : leafG fuel tb ok rev ps c =
        if extraDead ⟨ps', 0, 0⟩ then (0, 0) else (0, tb.potIf ok ⟨ps', 0, 0⟩) := by
      simp [leafG, hb, hf, exploreC_leaf _ _ _ hp']
    rw [hG]
    cases hcls : ps'.mode.closing
    · rw [extraDead_plain hp' hcls]
      simp [classVal, hc37, hc47, hb', hk, hcl, hcls, hpot, addPair]
    · obtain ⟨hd, hn⟩ := feed_closing hf hcls hc47
      have hon' := hon _ hd
      rw [extraDead_closing hcls, hn]
      cases he : extraDead ⟨⟨ps'.done, ps.nregs, .idle⟩, 0, 0⟩ <;>
        simp_all [classVal, addPair]

/-- **One character above the leaves**, `Fused.leaves` adds up what `sumChars` does. -/
theorem leaves_eq (fuel : Nat) (tb : Tables) (ok : Bool) (rev : List Bool) {ps : PState}
    (hfa : ps.FewArgs) (hfit : ps.ArgsFit) (hp : ∀ b, ps.mode ≠ .data b) :
    (mkFused tb ok).leaves fuel ps = sumChars ps false rev
      (fun ps' rev' => exploreC (baseVerdict fuel) (tb.potIf ok) false 0 rev' ⟨ps', 0, 0⟩)
      (charsFor ps) := by
  have hon : ∀ d, closeDone ps = some d →
      closeLive ps = !extraDead ⟨⟨d, ps.nregs, .idle⟩, 0, 0⟩ := by
    intro d hd; simp [closeLive, hd]
  have hex : (exactTable[ps.mode.idx]?).getD [] =
      (charsFor ps).filter fun cb => cb.1.val == 37 || cb.1.val == 47 := by
    simp [exactTable, Array.getElem?_map, charTable_idx hp]
  rw [sumChars_eq_psum]
  change _ = psum (leafG fuel tb ok rev ps) _
  rw [show psum (leafG fuel tb ok rev ps) (charsFor ps) = psum (fun c => addPair
      (if (c.val == 37 || c.val == 47) then leafG fuel tb ok rev ps c else (0, 0))
      (0, classVal tb ok ps.norm (min ps.nregs 26) false c +
        (if closeLive ps then classVal tb ok ps.norm (min ps.nregs 26) true c else 0)))
      (charsFor ps) from
    congrArg (psum · _) (funext (leafG_split fuel tb ok rev hfa hfit _ hon)),
    psum_add, ← psum_filter, psum_snd]
  dsimp only [Fused.leaves]
  rw [hex, sumChars_eq_psum]
  change addPair (psum (leafG fuel tb ok [] ps) _) _ = _
  have hrev : leafG fuel tb ok [] ps = leafG fuel tb ok rev ps := by
    funext c
    simp only [leafG]
    split
    · rfl
    · split
      · rfl
      · exact exploreC_zero_rev _ _ _ _ _
  rw [hrev]
  refine congrArg (addPair _) (congrArg (Prod.mk 0) ?_)
  show _ = nsum (fun c => classVal tb ok ps.norm (min ps.nregs 26) false c +
    (if closeLive ps then classVal tb ok ps.norm (min ps.nregs 26) true c else 0)) (charsFor ps)
  have hpl : (mkFused tb ok).plain.getD (27 * ps.mode.idx + min ps.nregs 26) 0 =
      nsum (classVal tb ok ps.norm (min ps.nregs 26) false) (charsFor ps) := row_getD tb ok false hp
  have hcl : (mkFused tb ok).close.getD (27 * ps.mode.idx + min ps.nregs 26) 0 =
      nsum (classVal tb ok ps.norm (min ps.nregs 26) true) (charsFor ps) := row_getD tb ok true hp
  rw [nsum_add, nsum_ite, hpl, hcl]

/-! ## The fused explorer -/

theorem exploreF_eq (fuel : Nat) (tb : Tables) (ok : Bool) :
    ∀ r s rev, s.ps.FewArgs → s.ps.ArgsFit →
      exploreF fuel (mkFused tb ok) r s = exploreC (baseVerdict fuel) (tb.potIf ok) false r rev s := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro s rev hfa hfit
  rw [exploreF.eq_def, exploreC.eq_def]
  have hpot : (mkFused tb ok).pot = tb.potIf ok := rfl
  simp only [baseVerdict, hpot]
  cases stateVerdict fuel s with
  | halts => rfl
  | dead => rfl
  | unknown => rfl
  | split =>
    rcases r with _ | r
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hb : 6 ≤ r ∧ s.atBoundary = true
      · simp only [hb, and_self, ↓reduceDIte]
        have hp : ∀ b, s.ps.mode ≠ .data b := by
          intro b hb'
          have := hb.2
          simp [BState.atBoundary, hb'] at this
        by_cases h6 : r = 6
        · subst h6
          exact leaves_eq fuel tb ok rev hfa hfit hp
        · simp only [h6, ↓reduceIte]
          exact sumChars_congr_false (fun c ps' hf => ih (r - 6) (by omega) _ rev
            (feed_fewArgs hfa hf) (feed_argsFit hfit hf)) _
      · simp only [hb, ↓reduceDIte]
        have hbit : ∀ b, ((s.feedBit b).map (exploreF fuel (mkFused tb ok) r)).getD (0, 0) =
            ((s.feedBit b).map (exploreC (baseVerdict fuel) (tb.potIf ok) false r rev)).getD (0, 0) := by
          intro b
          cases hf : s.feedBit b with
          | none => rfl
          | some t =>
            exact ih r (by omega) t rev (BState.feedBit_fewArgs hfa hf) (BState.feedBit_argsFit hfit hf)
        rw [hbit false, hbit true]

/-! ## The parallel explorer and the chunked certificates -/

theorem frontierChars_mem {ps : PState} {keep : Bool} {rev : List Bool}
    {k : PState → List Bool → List Job} {j : Job} :
    ∀ {L : List (Code × List Bool)}, j ∈ frontierChars ps keep rev k L →
      ∃ c ps' rev', feed ps c = some ps' ∧ j ∈ k ps' rev'
  | [], h => by simp [frontierChars] at h
  | (c, bits) :: L, h => by
    simp only [frontierChars] at h
    split at h
    · exact frontierChars_mem h
    · split at h
      · exact frontierChars_mem h
      · next ps' hf =>
        rcases List.mem_append.mp h with h | h
        · exact ⟨c, ps', _, hf, h⟩
        · exact frontierChars_mem h

/-- The jobs of `frontier` are reached by parsing, as far as the invariants go. -/
theorem frontier_inv (C : List Bool → BState → Verdict) (keep : Bool) :
    ∀ d r rev s, s.ps.FewArgs → s.ps.ArgsFit →
      ∀ j ∈ frontier C keep d r rev s, j.2.2.ps.FewArgs ∧ j.2.2.ps.ArgsFit := by
  intro d
  induction d with
  | zero => intro r rev s hfa hfit j hj; simp [frontier] at hj; subst hj; exact ⟨hfa, hfit⟩
  | succ d ih =>
    intro r rev s hfa hfit j hj
    cases r with
    | zero => simp [frontier] at hj; subst hj; exact ⟨hfa, hfit⟩
    | succ r =>
      simp only [frontier] at hj
      split at hj
      · split at hj
        · obtain ⟨c, ps', rev', hf, hj⟩ := frontierChars_mem hj
          exact ih _ _ ⟨ps', 0, 0⟩ (feed_fewArgs hfa hf) (feed_argsFit hfit hf) j hj
        · simp at hj; subst hj; exact ⟨hfa, hfit⟩
      · simp at hj; subst hj; exact ⟨hfa, hfit⟩

theorem sumJobsF_eq (fuel : Nat) (tb : Tables) (ok : Bool) :
    ∀ L : List Job, (∀ j ∈ L, j.2.2.ps.FewArgs ∧ j.2.2.ps.ArgsFit) →
      sumJobsF fuel (mkFused tb ok) L = sumJobs (baseVerdict fuel) (tb.potIf ok) false L
  | [], _ => rfl
  | j :: L, h => by
    simp only [sumJobsF, sumJobs, List.foldr_cons] at *
    obtain ⟨hfa, hfit⟩ := h j (by simp)
    rw [exploreF_eq fuel tb ok _ _ j.2.1 hfa hfit]
    congr 1
    exact sumJobsF_eq fuel tb ok L fun j' hj' => h j' (by simp [hj'])

theorem baseJobs_inv (fuel d r : Nat) :
    ∀ j ∈ baseJobs fuel d r, j.2.2.ps.FewArgs ∧ j.2.2.ps.ArgsFit :=
  frontier_inv _ _ d r [] BState.init PState.init_fewArgs PState.init_argsFit

theorem tailBoundsBasePar_eq (fuel d r : Nat) :
    tailBoundsBasePar fuel d r = tailBounds (baseVerdict fuel) false r := by
  have h := sumJobs_frontier (baseVerdict fuel) ((mkTables tailRounds).potIf (mkTables tailRounds).ok)
    false d r [] BState.init
  have e := sumJobsF_eq fuel (mkTables tailRounds) (mkTables tailRounds).ok _ (baseJobs_inv fuel d r)
  simp only [sumJobsF, baseJobs] at e
  simp only [tailBoundsBasePar, exploreJobBase, tailBounds, exploreBounds, sumPar_eq,
    Fused.copy_eq, e, h]

theorem tailBounds_of_jobsFrom {fuel d r lo q : Nat} (h : jobsFrom fuel d r 0 = (lo, q)) :
    tailBounds (baseVerdict fuel) false r = (lo, lo * tailE + q) := by
  have e := sumJobs_frontier (baseVerdict fuel) basePot false d r [] BState.init
  have e' := sumJobsF_eq fuel (mkTables tailRounds) (mkTables tailRounds).ok _ (baseJobs_inv fuel d r)
  simp only [jobsFrom, List.drop_zero, baseFused, e'] at h
  simp only [baseJobs] at h
  rw [show (mkTables tailRounds).potIf (mkTables tailRounds).ok = basePot from rfl] at h
  rw [h] at e
  simp only [tailBounds, exploreBounds]
  rw [show (mkTables tailRounds).potIf (mkTables tailRounds).ok = basePot from rfl, ← e]

end Chaitin.U
