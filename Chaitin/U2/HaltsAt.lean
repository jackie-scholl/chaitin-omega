module

public import Chaitin.U2.Bounds
public import Mathlib.Data.Set.Card

/-!
# The halting words of one length

`haltsAt fuel L` lists the words of exactly `L` bits on which U2 halts, or gives `none` if a run
is still going after `fuel` steps. It walks the program text symbol by symbol and the data bit by
bit as the plain explorer does (`Chaitin.U2.Explore`), keeping only the words of `L` bits.
`haltsAt_iff` proves the list exact: a word of `L` bits halts if and only if it is listed, and
`haltsAtCounts_eq` turns the lengths of such lists into the number of halting words of each
length.
-/

@[expose] public section

namespace Chaitin.U2

/-- The concatenation of the lists, or `none` if one of them is `none`. -/
def catSome : List (Option (List Word)) → Option (List Word)
  | [] => some []
  | o :: os =>
    match o, catSome os with
    | some l, some l' => some (l ++ l')
    | _, _ => none

/-- The data suffixes of exactly `b` more bits below the data `d` on which `P` halts. -/
def haltsAtD (P : Program) (fuel : Nat) : Nat → List Bool → Option (List Word)
  | b, d =>
    match outcome P fuel d with
    | .halt => some (if b = 0 then [[]] else [])
    | .fatal | .loops => some []
    | .undecided _ => none
    | .eof _ =>
      match b with
      | 0 => some []
      | b + 1 =>
        match haltsAtD P fuel b (d ++ [false]), haltsAtD P fuel b (d ++ [true]) with
        | some l0, some l1 => some (l0.map (false :: ·) ++ l1.map (true :: ·))
        | _, _ => none

/-- The suffixes of exactly `b` more bits below the parser state `s`, at a symbol boundary in
program text, on which U2 halts. -/
def haltsAtT (fuel : Nat) : Nat → PState → Option (List Word)
  | b + 4, s =>
    catSome <| (List.finRange 16).map fun c : Code =>
      (match feed s c with
        | none => some []
        | some s' =>
          match s'.finish with
          | some (P, d) => haltsAtD P fuel b d
          | none => haltsAtT fuel b s').map (List.map (c.toBits ++ ·))
  | _, _ => some []

/-- The words of exactly `L` bits on which U2 halts (`haltsAt_iff`). -/
def haltsAt (fuel L : Nat) : Option (List Word) := haltsAtT fuel L PState.init

/-- The number of halting words of each length in `Ls`, or `none` if `haltsAt` gives `none` or
a list with a repeat. -/
def haltsAtCounts (fuel : Nat) : List Nat → Option (List Nat)
  | [] => some []
  | L :: Ls =>
    match haltsAt fuel L, haltsAtCounts fuel Ls with
    | some l, some cs => if l.Nodup then some (l.length :: cs) else none
    | _, _ => none

/-- `l` lists exactly the suffixes `u` of `b` bits with `Halts (p ++ u)`. -/
def HaltList (p : Word) (b : Nat) (l : List Word) : Prop :=
  ∀ u, (u.length = b ∧ Halts (p ++ u)) ↔ u ∈ l

theorem HaltList.dead {p : Word} {b : Nat} (h : ∀ u, u.length = b → ¬ Halts (p ++ u)) :
    HaltList p b [] := fun u => by simpa using h u

theorem HaltList.bit {p : Word} {b : Nat} {l0 l1 : List Word} (h0 : HaltList (p ++ [false]) b l0)
    (h1 : HaltList (p ++ [true]) b l1) :
    HaltList p (b + 1) (l0.map (false :: ·) ++ l1.map (true :: ·)) := by
  intro u
  cases u with
  | nil => simp
  | cons x u =>
    cases x
    · have : false :: u ∈ l0.map (false :: ·) ++ l1.map (true :: ·) ↔ u ∈ l0 := by simp
      rw [this, ← h0 u]
      simp
    · have : true :: u ∈ l0.map (false :: ·) ++ l1.map (true :: ·) ↔ u ∈ l1 := by simp
      rw [this, ← h1 u]
      simp

theorem catSome_eq_some {α : Type} (f : α → Option (List Word)) :
    ∀ (xs : List α) (l : List Word), catSome (xs.map f) = some l →
      (∀ x ∈ xs, ∃ lx, f x = some lx) ∧ ∀ w, w ∈ l ↔ ∃ x ∈ xs, ∃ lx, f x = some lx ∧ w ∈ lx
  | [], l, h => by cases h; simp
  | x :: xs, l, h => by
    simp only [List.map_cons, catSome] at h
    cases hx : f x with
    | none => rw [hx] at h; cases h
    | some lx =>
      cases hr : catSome (xs.map f) with
      | none => rw [hx, hr] at h; cases h
      | some l' =>
        rw [hx, hr] at h
        cases h
        obtain ⟨hall, hmem⟩ := catSome_eq_some f xs l' hr
        refine ⟨fun y hy => ?_, fun w => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨lx, hx⟩
          · exact hall y hy
        rw [List.mem_append, hmem w]
        constructor
        · rintro (hw | ⟨y, hy, ly, hfy, hw⟩)
          · exact ⟨x, by simp, lx, hx, hw⟩
          · exact ⟨y, by simp [hy], ly, hfy, hw⟩
        · rintro ⟨y, hy, ly, hfy, hw⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · rw [hx] at hfy; cases hfy; exact .inl hw
          · exact .inr ⟨y, hy, ly, hfy, hw⟩

theorem mem_bitStrings : ∀ {k : Nat} {v : Word}, v ∈ bitStrings k ↔ v.length = k
  | 0, v => by simp [bitStrings]
  | k + 1, [] => by simp [bitStrings]
  | k + 1, x :: v => by cases x <;> simp [bitStrings, mem_bitStrings]

theorem exists_code_of_length {u : Word} (h : u.length = 4) : ∃ c : Code, c.toBits = u := by
  have := mem_bitStrings.mpr h
  rw [bitStrings_four] at this
  simpa using this

/-- Below a text prefix at a symbol boundary, the words of `b + 4` bits split over the next
symbol. -/
theorem HaltList.codes {p : Word} {b : Nat} (g : Code → Option (List Word))
    (hg : ∀ c lc, g c = some lc → HaltList (p ++ c.toBits) b lc) {l : List Word}
    (h : catSome ((List.finRange 16).map fun c => (g c).map (List.map (c.toBits ++ ·))) = some l) :
    HaltList p (b + 4) l := by
  obtain ⟨hall, hmem⟩ := catSome_eq_some _ _ l h
  have hL : ∀ c, ∃ lc, g c = some lc := fun c => by
    obtain ⟨lx, hx⟩ := hall c (List.mem_finRange c)
    cases hc : g c with
    | none => rw [hc] at hx; cases hx
    | some lc => exact ⟨lc, rfl⟩
  choose L hL using hL
  have hl : ∀ w, w ∈ l ↔ ∃ c : Code, ∃ u ∈ L c, w = c.toBits ++ u := fun w => by
    rw [hmem w]
    simp only [hL, Option.map_some, Option.some.injEq, List.mem_finRange, true_and]
    constructor
    · rintro ⟨c, _, rfl, hw⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      exact ⟨c, u, hu, rfl⟩
    · rintro ⟨c, u, hu, rfl⟩
      exact ⟨c, _, rfl, List.mem_map.mpr ⟨u, hu, rfl⟩⟩
  intro w
  rw [hl]
  constructor
  · rintro ⟨hw, hh⟩
    obtain ⟨c, hc⟩ := exists_code_of_length (u := w.take 4) (by simp; omega)
    refine ⟨c, w.drop 4, (hg c _ (hL c) _).mp ⟨by simp; omega, ?_⟩, by
      rw [hc, List.take_append_drop]⟩
    rwa [hc, List.append_assoc, List.take_append_drop]
  · rintro ⟨c, u, hu, rfl⟩
    obtain ⟨h1, h2⟩ := (hg c _ (hL c) u).mpr hu
    exact ⟨by simp [Code.toBits_length, h1]; omega, by simpa using h2⟩

theorem haltsAtD_sound {P : Program} {fuel : Nat} :
    ∀ (b : Nat) (d : List Bool) (p : Word) (l : List Word), decode p = some (P, d) →
      haltsAtD P fuel b d = some l → HaltList p b l
  | b, d, p, l, hd, h => by
    unfold haltsAtD at h
    cases ho : outcome P fuel d with
    | halt =>
      rw [ho] at h
      cases h
      have hp := halts_of_outcome_halt hd ho
      intro u
      constructor
      · rintro ⟨hu, hh⟩
        have := halts_prefixFree p u hp hh
        subst this
        simp_all
      · intro hu
        split at hu
        · simp_all
        · simp at hu
    | fatal => rw [ho] at h; cases h; exact .dead fun u _ => dead_of_outcome_fatal hd ho u
    | loops => rw [ho] at h; cases h; exact .dead fun u _ => dead_of_outcome_loops hd ho u
    | undecided c => rw [ho] at h; cases h
    | eof c =>
      rw [ho] at h
      match b, h with
      | 0, h =>
        cases h
        exact .dead fun u hu => by
          rw [List.length_eq_zero_iff.mp hu, List.append_nil]
          exact not_halts_of_outcome_eof hd ho
      | b + 1, h =>
        simp only at h
        split at h
        · next l0 l1 h0 h1 =>
          cases h
          exact .bit (haltsAtD_sound b _ _ l0 (decode_append hd _) h0)
            (haltsAtD_sound b _ _ l1 (decode_append hd _) h1)
        · cases h

theorem haltsAtT_sound {fuel : Nat} :
    ∀ (b : Nat) (s : PState) (p : Word) (l : List Word), OpenText p s →
      haltsAtT fuel b s = some l → HaltList p b l
  | b + 4, s, p, l, ho, h => by
    rw [haltsAtT] at h
    refine HaltList.codes _ (fun c lc hc => ?_) h
    have hpc := ho.parse_code c
    cases hf : feed s c with
    | none =>
      rw [hf] at hpc hc
      cases hc
      exact .dead fun u _ => not_halts_of_parse_none hpc u
    | some s' =>
      rw [hf] at hpc hc
      simp only at hc
      cases hfin : s'.finish with
      | some x =>
        obtain ⟨P, d⟩ := x
        rw [hfin] at hc
        exact haltsAtD_sound b d _ lc (by simp [decode, hpc, hfin]) hc
      | none =>
        rw [hfin] at hc
        exact haltsAtT_sound b s' _ lc (ho.code hf hfin) hc
  | 0, s, p, l, ho, h | 1, s, p, l, ho, h | 2, s, p, l, ho, h | 3, s, p, l, ho, h => by
    simp only [haltsAtT] at h
    cases h
    exact .dead fun u hu => not_halts_partial ho u (by omega)

/-- **`haltsAt` lists the halting words of `L` bits exactly.** -/
theorem haltsAt_iff {fuel L : Nat} {l : List Word} (h : haltsAt fuel L = some l) (w : Word) :
    w.length = L ∧ Halts w ↔ w ∈ l :=
  haltsAtT_sound L PState.init [] l OpenText.init h w


theorem ncard_of_haltsAt {fuel L : Nat} {l : List Word} (h : haltsAt fuel L = some l)
    (hl : l.Nodup) : {w : Word | w.length = L ∧ Halts w}.ncard = l.length := by
  have : {w : Word | w.length = L ∧ Halts w} = (l.toFinset : Set Word) := by
    ext w
    simp [haltsAt_iff h]
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup hl]

/-- **`haltsAtCounts` counts the halting words of each length.** -/
theorem haltsAtCounts_eq {fuel : Nat} :
    ∀ {Ls : List Nat} {cs : List Nat}, haltsAtCounts fuel Ls = some cs →
      Ls.map (fun L => {w : Word | w.length = L ∧ Halts w}.ncard) = cs
  | [], cs, h => by cases h; rfl
  | L :: Ls, cs, h => by
    simp only [haltsAtCounts] at h
    split at h
    · next l cs' hl hcs =>
      split at h
      · next hn =>
        cases h
        rw [List.map_cons, ncard_of_haltsAt hl hn, haltsAtCounts_eq hcs]
      · cases h
    · cases h

end Chaitin.U2
