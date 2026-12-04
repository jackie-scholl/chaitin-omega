module

public import Chaitin.U2.BestSound
public import Chaitin.U2.Cells

/-!
# Soundness of the cells

A `CellVal` holds of a cell (`CellVal.Holds`) when it bounds the halting mass of the programs
extending the cell's prefix: `lo ≤ potD · 2^exp · tailOf Halts c.word ≤ hi`. That is a statement
about U2 alone, whatever code produced the value: `Cell.val_holds` proves it of every cell's value
at any settings (from `jobValQ_sound`), `CellVal.Holds.inter` keeps it when two values of a cell are
intersected, and `CellVal.trivial` holds of every cell.

Values that hold of the cells of a frontier, each at its own exponent, add up to bounds on the
mass below the frontier's root at any larger exponent (`frontier_cells`), since the frontier
leaves out only text below which no program halts. So the sum of the values of a partition's
cells bounds `Ω_U2` (`Ω_U2_bounds_facts`), and in particular the sum of the cells' values at any
assignment of settings, which need not share a depth (`Ω_U2_bounds_cells`).
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

/-- `v` bounds `x`: `lo ≤ potD · 2^exp · x ≤ hi`. -/
def CellVal.Brackets (v : CellVal) (x : ℝ≥0∞) : Prop :=
  Chaitin.Brackets v.lo v.hi potD (2 ^ v.exp * x)

/-- **A fact about a cell**: `v` bounds the halting mass of the programs extending the cell's
prefix, `lo ≤ potD · 2^exp · tailOf Halts c.word ≤ hi`. -/
def CellVal.Holds (v : CellVal) (c : Cell) : Prop := v.Brackets (tailOf Halts c.word)

/-! ## The words of cells -/

theorem feedPath_eq_feedText (l : List Nat) : ∀ s, feedPath s l = feedText s (Cell.text ⟨l⟩) := by
  induction l with
  | nil => intro s; rfl
  | cons c l ih =>
    intro s
    simp only [feedPath, Cell.text, List.map_cons, feedText_cons]
    exact congrArg _ (funext fun s' => ih s')

theorem Cell.parse_word {c : Cell} {s : PState} (h : c.state = some s) :
    parse c.word = some ⟨s, 0, 0⟩ := by
  rw [Cell.state, feedPath_eq_feedText] at h
  exact foldlM_text _ _ _ h

theorem Cell.word_nil : Cell.word ⟨[]⟩ = [] := rfl

theorem Cell.word_length (c : Cell) : c.word.length = 4 * c.path.length := by
  simp [Cell.word, Cell.text, length_toBits]

theorem Cell.word_snoc (path : List Nat) (c : Code) :
    Cell.word ⟨path ++ [c.val]⟩ = Cell.word ⟨path⟩ ++ c.toBits := by
  have hc : (⟨c.val % 16, Nat.mod_lt _ (by decide)⟩ : Code) = c :=
    Fin.ext (Nat.mod_eq_of_lt c.isLt)
  simp [Cell.word, Cell.text, Text.toBits, hc]

/-! ## Facts -/

theorem CellVal.trivial_holds (c : Cell) : CellVal.trivial.Holds c := by
  refine Brackets.of_le_one ?_
  change (2 : ℝ≥0∞) ^ 0 * _ ≤ 1
  rw [pow_zero, one_mul]
  calc tailOf Halts c.word ≤ weight c.word := tailOf_le_weight halts_prefixFree _
    _ = 1 * weight c.word := (one_mul _).symm
    _ ≤ 2 ^ c.word.length * weight c.word := by
        gcongr; exact one_le_pow₀ (by norm_num)
    _ = 1 := two_pow_length_mul_weight _

/-- **The value of a cell holds**, at any settings: the cell-level fact. -/
theorem Cell.val_holds (c : Cell) (st : Settings) : (c.val st).Holds c := by
  unfold Cell.val
  split
  · next j hj =>
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hj
    have hb := jobValQ_sound (u2KitX (Job.depth ⟨c.path, st.R - 4 * c.path.length, s⟩))
      slTable_loSoundN (dbAt (Job.depth ⟨c.path, st.R - 4 * c.path.length, s⟩)) eqDefault st.fuel
      (u2Thresh st.R st.t) (u2Thresh st.R st.td) c.path (st.R - 4 * c.path.length) s c.word
      (Cell.parse_word hs)
    rw [u2KitX_parts, ← u2JobVal_eq, Cell.word_length] at hb
    exact hb
  · exact CellVal.trivial_holds c

/-- A value at a larger exponent. -/
theorem CellVal.Brackets.at {v : CellVal} {x : ℝ≥0∞} (h : v.Brackets x) {E : Nat}
    (hE : v.exp ≤ E) : Chaitin.Brackets (v.loAt E) (v.hiAt E) potD (2 ^ E * x) := by
  have h' := h.mul (2 ^ (E - v.exp))
  have he : ((2 ^ (E - v.exp) : Nat) : ℝ≥0∞) * (2 ^ v.exp * x) = 2 ^ E * x := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hE]
  rw [he] at h'
  simpa only [CellVal.loAt, CellVal.hiAt, Nat.mul_comm _ (2 ^ (E - v.exp))] using h'

/-- Two values of one cell that hold intersect to one that holds. -/
theorem CellVal.Holds.inter {a b : CellVal} {c : Cell} (ha : a.Holds c) (hb : b.Holds c) :
    (a.inter b).Holds c := by
  have ha' := CellVal.Brackets.at ha (le_max_left a.exp b.exp)
  have hb' := CellVal.Brackets.at hb (le_max_right a.exp b.exp)
  constructor
  · rcases le_total (a.loAt (max a.exp b.exp)) (b.loAt (max a.exp b.exp)) with h | h
    · simpa only [CellVal.inter, max_eq_right h] using hb'.1
    · simpa only [CellVal.inter, max_eq_left h] using ha'.1
  · rcases le_total (a.hiAt (max a.exp b.exp)) (b.hiAt (max a.exp b.exp)) with h | h
    · simpa only [CellVal.inter, min_eq_left h] using ha'.2
    · simpa only [CellVal.inter, min_eq_right h] using hb'.2

/-! ## Frontiers -/

theorem sum_map_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- The jobs of `frontier chk splits path (n + 4) s` below the symbol `c`, when `path` is split. -/
def frontierChild (chk : TextCheck) (splits : List (List Nat)) (path : List Nat) (n : Nat)
    (s : PState) (c : Code) : List Job :=
  match feed s c with
  | none => []
  | some s' =>
    match s'.finish with
    | some _ => [⟨path ++ [c.val], n, s'⟩]
    | none => if chk s' then [] else frontier chk splits (path ++ [c.val]) n s'

theorem frontier_split {chk : TextCheck} {splits : List (List Nat)} {path : List Nat} {n : Nat}
    {s : PState} (hs : splits.contains path = true) :
    frontier chk splits path (n + 4) s =
      (List.finRange 16).flatMap (frontierChild chk splits path n s) := by
  rw [frontier, ite_eq_left hs]
  rfl

/-- The leaf of a frontier. -/
theorem brackets_single {F : Cell → CellVal} {E : Nat} {j : Job} {x : ℝ≥0∞}
    (h : (F ⟨j.path⟩).Brackets x) (hE : (F ⟨j.path⟩).exp ≤ E) :
    Chaitin.Brackets (([j].map fun j => (F ⟨j.path⟩).loAt E).sum)
      (([j].map fun j => (F ⟨j.path⟩).hiAt E).sum) potD (2 ^ E * x) := by
  simpa using h.at hE

/-- **Values that hold of the cells of a frontier bound the mass below its root**, each at its own
exponent, at any exponent `E` at least all of theirs. -/
theorem frontier_cells {chk : TextCheck} (hchk : chk.Sound) (splits : List (List Nat))
    (F : Cell → CellVal) (E : Nat) :
    ∀ (b : Nat) (path : List Nat) (s : PState), OpenText (Cell.word ⟨path⟩) s →
      (∀ j ∈ frontier chk splits path b s, (F ⟨j.path⟩).Holds ⟨j.path⟩ ∧ (F ⟨j.path⟩).exp ≤ E) →
      Chaitin.Brackets (((frontier chk splits path b s).map fun j => (F ⟨j.path⟩).loAt E).sum)
        (((frontier chk splits path b s).map fun j => (F ⟨j.path⟩).hiAt E).sum) potD
        (2 ^ E * tailOf Halts (Cell.word ⟨path⟩)) := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
  intro path s ho hF
  have leaf : frontier chk splits path b s = [⟨path, b, s⟩] →
      Chaitin.Brackets (((frontier chk splits path b s).map fun j => (F ⟨j.path⟩).loAt E).sum)
        (((frontier chk splits path b s).map fun j => (F ⟨j.path⟩).hiAt E).sum) potD
        (2 ^ E * tailOf Halts (Cell.word ⟨path⟩)) := by
    intro he
    have hj := hF ⟨path, b, s⟩ (by rw [he]; exact List.mem_singleton_self _)
    rw [he]
    exact brackets_single hj.1 hj.2
  obtain ⟨n, rfl⟩ | hb : (∃ n, b = n + 4) ∨ b < 4 := by
    by_cases h4 : 4 ≤ b
    · exact .inl ⟨b - 4, by omega⟩
    · exact .inr (by omega)
  · by_cases hs : splits.contains path
    · rw [frontier_split hs] at hF ⊢
      rw [sum_map_flatMap, sum_map_flatMap, tailOf_eq_codes ho, ← List.sum_map_mul_left]
      refine Brackets.sum _ fun c _ => ?_
      have hFc : ∀ j ∈ frontierChild chk splits path n s c,
          (F ⟨j.path⟩).Holds ⟨j.path⟩ ∧ (F ⟨j.path⟩).exp ≤ E :=
        fun j hj => hF j (List.mem_flatMap.mpr ⟨c, List.mem_finRange c, hj⟩)
      have hpc := ho.parse_code c
      have dead : (∀ u, ¬ Halts (Cell.word ⟨path⟩ ++ c.toBits ++ u)) →
          frontierChild chk splits path n s c = [] →
          Chaitin.Brackets (((frontierChild chk splits path n s c).map
              fun j => (F ⟨j.path⟩).loAt E).sum)
            (((frontierChild chk splits path n s c).map fun j => (F ⟨j.path⟩).hiAt E).sum) potD
            (2 ^ E * tailOf Halts (Cell.word ⟨path⟩ ++ c.toBits)) := by
        intro hu he
        rw [he, tailOf_of_dead hu, mul_zero]
        exact Brackets.zero
      cases hf : feed s c with
      | none =>
        rw [hf] at hpc
        exact dead (not_halts_of_parse_none (by simpa using hpc)) (by simp [frontierChild, hf])
      | some s' =>
        rw [hf] at hpc
        have hpc' : parse (Cell.word ⟨path⟩ ++ c.toBits) = some ⟨s', 0, 0⟩ := by simpa using hpc
        cases hfin : s'.finish with
        | some x =>
          have he : frontierChild chk splits path n s c = [⟨path ++ [c.val], n, s'⟩] := by
            simp [frontierChild, hf, hfin]
          rw [he] at hFc ⊢
          have hj := hFc _ (List.mem_singleton_self _)
          have := brackets_single hj.1 hj.2
          rwa [Cell.word_snoc] at this
        | none =>
          by_cases hk : chk s' = true
          · exact dead (hchk _ _ hpc' hk) (by simp [frontierChild, hf, hfin, hk])
          · have he : frontierChild chk splits path n s c =
                frontier chk splits (path ++ [c.val]) n s' := by
              simp [frontierChild, hf, hfin, hk]
            rw [he] at hFc ⊢
            have := ih n (by omega) (path ++ [c.val]) s'
              (by rw [Cell.word_snoc]; exact ho.code hf hfin) hFc
            rwa [Cell.word_snoc] at this
    · exact leaf (by rw [frontier, ite_eq_right (by simpa using hs)])
  · exact leaf (by match b, hb with | 0, _ | 1, _ | 2, _ | 3, _ => simp [frontier])

/-! ## Bounds on `Ω_U2` -/

theorem le_maxExp {vs : List CellVal} {v : CellVal} (h : v ∈ vs) : v.exp ≤ maxExp vs := by
  induction vs with
  | nil => cases h
  | cons w vs ih =>
    simp only [maxExp, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-- **The sum of facts about the cells of a partition bounds `Ω_U2`**: `CellVal.sum` of values
that hold of the cells, if they tile, in units of `2^{-exp} / potD`. -/
theorem Ω_U2_brackets_facts {P : Partition} {F : Cell → CellVal} {v : CellVal}
    (hF : ∀ c ∈ P.cells, (F c).Holds c) (h : P.value F = some v) : v.Brackets Ω_U2 := by
  unfold Partition.value at h
  split at h
  · next ht =>
    obtain rfl := Option.some.inj h
    have hc : P.cells = frontierCells P.R0 P.splits := eq_of_beq ht
    have hs := frontier_cells textCheck_sound P.splits F (maxExp (P.cells.map F)) P.R0 []
      PState.init OpenText.init fun j hj => by
        have hm : (⟨j.path⟩ : Cell) ∈ P.cells := by
          rw [hc]; exact List.mem_map_of_mem hj
        exact ⟨hF _ hm, le_maxExp (List.mem_map_of_mem hm)⟩
    rw [hc] at hs ⊢
    simpa [CellVal.Brackets, CellVal.sum, CellVal.sumAt, frontierCells, u2Jobs, Ω_U2, Cell.word_nil,
      List.map_map, Function.comp_def] using hs
  · cases h

/-- A value that brackets `Ω_U2` bounds it: `lo / 2^exp ≤ Ω_U2 ≤ hi / 2^exp` for its
`CellVal.bounds`. -/
theorem CellVal.Brackets.Ω_U2_bounds {v : CellVal} {lo hi : Nat} (hs : v.Brackets Ω_U2)
    (hb : v.bounds = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ v.exp ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ v.exp := by
  have ht : (Tally.ofText v.lo v.hi).Bounds potD [] v.exp := by
    simpa [Tally.Bounds, CellVal.Brackets, Ω_U2] using hs
  have hr := Ω_U2_bounds_of_tally (by simp [potD]) ht
  simp only [CellVal.bounds, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simpa [Tally.lo, Tally.hi, Weights.lo, Weights.hi, Tally.weights, Tally.ofText] using hr

/-- **Bounds on `Ω_U2` from facts about the cells of a partition**: `lo / 2^exp ≤ Ω_U2 ≤
hi / 2^exp` for the `CellVal.bounds` of the sum of values that hold of its cells. -/
theorem Ω_U2_bounds_facts {P : Partition} {F : Cell → CellVal} {v : CellVal} {lo hi : Nat}
    (hF : ∀ c ∈ P.cells, (F c).Holds c) (h : P.value F = some v) (hb : v.bounds = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ v.exp ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ v.exp :=
  (Ω_U2_brackets_facts hF h).Ω_U2_bounds hb

/-- **Bounds on `Ω_U2` from the cells of a partition, each at settings of its own**:
`lo / 2^exp ≤ Ω_U2 ≤ hi / 2^exp` for the `CellVal.bounds` of `Partition.valueAt`. The cells need
not share a depth. -/
theorem Ω_U2_bounds_cells {P : Partition} {A : Assignment} {v : CellVal} {lo hi : Nat}
    (h : P.valueAt A = some v) (hb : v.bounds = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ v.exp ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ v.exp :=
  Ω_U2_bounds_facts (fun c _ => c.val_holds (A c)) h hb

/-! ## Disjoint cells and cells that cover the halting programs -/

/-- The words of the cells are pairwise incomparable: none is a prefix of another, nor equal to
it. -/
def CellsDisjoint (cs : List Cell) : Prop :=
  (cs.map Cell.word).Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a

/-- Every halting program extends the word of one of the cells. -/
def CellsCoverHalting (cs : List Cell) : Prop := ∀ p, Halts p → ∃ c ∈ cs, c.word <+: p

open Classical in
theorem tailOf_eq_tsum_prefix (S : Word → Prop) (w : Word) :
    tailOf S w = ∑' p, if w <+: p ∧ S p then weight p else 0 := by
  have h := (List.append_right_injective w).tsum_eq
    (f := fun p => if w <+: p ∧ S p then weight p else 0) fun p hp => by
      by_contra hn
      refine hp ?_
      have : ¬ w <+: p := fun ⟨u, hu⟩ => hn ⟨u, hu⟩
      simp [this]
  rw [← h, tailOf]
  refine tsum_congr fun u => ?_
  simp

theorem sum_tsum_list {α : Type} (l : List α) (f : α → Word → ℝ≥0∞) :
    (l.map fun a => ∑' p, f a p).sum = ∑' p, (l.map fun a => f a p).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [tsum_add]

open Classical in
theorem sum_ite_prefix_le (S : Word → Prop) (p : Word) : ∀ ws : List Word,
    ws.Pairwise (fun a b => ¬ a <+: b ∧ ¬ b <+: a) →
    (ws.map fun w => if w <+: p ∧ S p then weight p else 0).sum ≤ if S p then weight p else 0
  | [], _ => by simp
  | w :: ws, h => by
    rw [List.pairwise_cons] at h
    rw [List.map_cons, List.sum_cons]
    by_cases hw : w <+: p ∧ S p
    · have h0 : (ws.map fun w => if w <+: p ∧ S p then weight p else 0).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hx
        have : ¬ w' <+: p := fun h' => by
          rcases List.prefix_or_prefix_of_prefix hw.1 h' with h'' | h''
          · exact (h.1 w' hw').1 h''
          · exact (h.1 w' hw').2 h''
        simp [this]
      rw [h0, add_zero, ite_eq_left hw, ite_eq_left hw.2]
    · rw [ite_eq_right hw, zero_add]
      exact sum_ite_prefix_le S p ws h.2

open Classical in
theorem le_sum_ite_prefix (S : Word → Prop) (p : Word) (ws : List Word)
    (h : S p → ∃ w ∈ ws, w <+: p) :
    (if S p then weight p else 0) ≤
      (ws.map fun w => if w <+: p ∧ S p then weight p else 0).sum := by
  by_cases hs : S p
  · obtain ⟨w, hw, hp⟩ := h hs
    rw [ite_eq_left hs]
    calc weight p = (if w <+: p ∧ S p then weight p else 0) := by rw [ite_eq_left ⟨hp, hs⟩]
      _ ≤ _ := List.le_sum_of_mem
          (List.mem_map_of_mem (f := fun w => if w <+: p ∧ S p then weight p else 0) hw)
  · rw [ite_eq_right hs]
    exact zero_le

open Classical in
theorem tailOf_nil_eq_tsum (S : Word → Prop) :
    tailOf S [] = ∑' p, if S p then weight p else 0 := by
  simp [tailOf]

/-- The masses below pairwise incomparable words add up to at most the whole mass. -/
theorem sum_tailOf_le_of_pairwise {S : Word → Prop} {ws : List Word}
    (h : ws.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a) : (ws.map (tailOf S)).sum ≤ tailOf S [] := by
  classical
  rw [tailOf_nil_eq_tsum, funext (tailOf_eq_tsum_prefix S), sum_tsum_list]
  exact tsum_le_tsum fun p => sum_ite_prefix_le S p ws h

/-- The masses below words that every word of `S` extends add up to at least the whole mass. -/
theorem tailOf_le_sum_of_cover {S : Word → Prop} {ws : List Word}
    (h : ∀ p, S p → ∃ w ∈ ws, w <+: p) : tailOf S [] ≤ (ws.map (tailOf S)).sum := by
  classical
  rw [tailOf_nil_eq_tsum, funext (tailOf_eq_tsum_prefix S), sum_tsum_list]
  exact tsum_le_tsum fun p => le_sum_ite_prefix S p ws (h p)

theorem sum_tailOf_le_Ω_U2 {cs : List Cell} (hd : CellsDisjoint cs) :
    (cs.map fun c => tailOf Halts c.word).sum ≤ Ω_U2 := by
  have := sum_tailOf_le_of_pairwise (S := Halts) hd
  simpa [List.map_map, Function.comp_def, Ω_U2] using this

theorem Ω_U2_le_sum_tailOf {cs : List Cell} (hc : CellsCoverHalting cs) :
    Ω_U2 ≤ (cs.map fun c => tailOf Halts c.word).sum := by
  have := tailOf_le_sum_of_cover (S := Halts) (ws := cs.map Cell.word) fun p hp => by
    obtain ⟨c, hc, h⟩ := hc p hp
    exact ⟨c.word, List.mem_map_of_mem hc, h⟩
  simpa [List.map_map, Function.comp_def, Ω_U2] using this

/-- The sum of values that hold of cells brackets the sum of their masses. -/
theorem brackets_sum_facts {cs : List Cell} {F : Cell → CellVal}
    (hF : ∀ c ∈ cs, (F c).Holds c) :
    Chaitin.Brackets (CellVal.sum (cs.map F)).lo (CellVal.sum (cs.map F)).hi potD
      (2 ^ (CellVal.sum (cs.map F)).exp * (cs.map fun c => tailOf Halts c.word).sum) := by
  have h := Brackets.sum cs (D := potD) (lo := fun c => (F c).loAt (maxExp (cs.map F)))
    (hi := fun c => (F c).hiAt (maxExp (cs.map F)))
    (x := fun c => 2 ^ maxExp (cs.map F) * tailOf Halts c.word)
    fun c hc => (hF c hc).at (le_maxExp (List.mem_map_of_mem hc))
  rw [List.sum_map_mul_left] at h
  simpa [CellVal.sum, CellVal.sumAt, List.map_map, Function.comp_def] using h

/-- **A lower bound on `Ω_U2` from disjoint cells**: the sum of values that hold of cells whose
words are pairwise incomparable, `lo ≤ potD · 2^exp · Ω_U2`. -/
theorem Ω_U2_lo_disjoint {cs : List Cell} {F : Cell → CellVal} (hF : ∀ c ∈ cs, (F c).Holds c)
    (hd : CellsDisjoint cs) :
    ((CellVal.sum (cs.map F)).lo : ℝ≥0∞) ≤ potD * (2 ^ (CellVal.sum (cs.map F)).exp * Ω_U2) :=
  (brackets_sum_facts hF).1.trans (by gcongr; exact sum_tailOf_le_Ω_U2 hd)

/-- **An upper bound on `Ω_U2` from cells that cover the halting programs**: the sum of values
that hold of cells that every halting program extends, `potD · 2^exp · Ω_U2 ≤ hi`. -/
theorem Ω_U2_hi_cover {cs : List Cell} {F : Cell → CellVal} (hF : ∀ c ∈ cs, (F c).Holds c)
    (hc : CellsCoverHalting cs) :
    (potD : ℝ≥0∞) * (2 ^ (CellVal.sum (cs.map F)).exp * Ω_U2) ≤ (CellVal.sum (cs.map F)).hi :=
  le_trans (by gcongr; exact Ω_U2_le_sum_tailOf hc) (brackets_sum_facts hF).2

/-- The sum of values that hold of disjoint cells that cover the halting programs brackets
`Ω_U2`. -/
theorem CellVal.brackets_Ω_U2 {cs : List Cell} {F : Cell → CellVal}
    (hF : ∀ c ∈ cs, (F c).Holds c) (hd : CellsDisjoint cs) (hc : CellsCoverHalting cs) :
    (CellVal.sum (cs.map F)).Brackets Ω_U2 :=
  ⟨Ω_U2_lo_disjoint hF hd, Ω_U2_hi_cover hF hc⟩

/-! ## The frontier covers the halting programs -/

/-- **Every halting program below the root of a frontier extends one of its jobs**: the frontier
drops only text below which no program halts. -/
theorem frontier_covers {chk : TextCheck} (hchk : chk.Sound) (splits : List (List Nat)) :
    ∀ (b : Nat) (path : List Nat) (s : PState), OpenText (Cell.word ⟨path⟩) s →
      ∀ p, Halts p → Cell.word ⟨path⟩ <+: p →
        ∃ j ∈ frontier chk splits path b s, Cell.word ⟨j.path⟩ <+: p := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
  intro path s ho p hp hpre
  have leaf : frontier chk splits path b s = [⟨path, b, s⟩] →
      ∃ j ∈ frontier chk splits path b s, Cell.word ⟨j.path⟩ <+: p := by
    intro he
    rw [he]
    exact ⟨_, List.mem_singleton_self _, hpre⟩
  obtain ⟨n, rfl⟩ | hb : (∃ n, b = n + 4) ∨ b < 4 := by
    by_cases h4 : 4 ≤ b
    · exact .inl ⟨b - 4, by omega⟩
    · exact .inr (by omega)
  · by_cases hs : splits.contains path
    · rw [frontier_split hs]
      obtain ⟨u, rfl⟩ := hpre
      by_cases hu : u.length < 4
      · exact absurd hp (not_halts_partial ho u hu)
      obtain ⟨c, hc⟩ : ∃ c : Code, u.take 4 = c.toBits := by
        have hm : u.take 4 ∈ bitStrings 4 := mem_bitStrings.mpr (by simp; omega)
        rw [bitStrings_four] at hm
        obtain ⟨c, _, hc⟩ := List.mem_map.mp hm
        exact ⟨c, hc.symm⟩
      have hu' : u = c.toBits ++ u.drop 4 := by rw [← hc, List.take_append_drop]
      rw [hu', ← List.append_assoc] at hp ⊢
      suffices h : ∃ j ∈ frontierChild chk splits path n s c,
          Cell.word ⟨j.path⟩ <+: Cell.word ⟨path⟩ ++ c.toBits ++ u.drop 4 by
        obtain ⟨j, hj, hjp⟩ := h
        exact ⟨j, List.mem_flatMap.mpr ⟨c, List.mem_finRange c, hj⟩, hjp⟩
      have hpc := ho.parse_code c
      cases hf : feed s c with
      | none =>
        rw [hf] at hpc
        exact absurd hp (not_halts_of_parse_none (by simpa using hpc) _)
      | some s' =>
        rw [hf] at hpc
        have hpc' : parse (Cell.word ⟨path⟩ ++ c.toBits) = some ⟨s', 0, 0⟩ := by simpa using hpc
        cases hfin : s'.finish with
        | some x =>
          refine ⟨⟨path ++ [c.val], n, s'⟩, by simp [frontierChild, hf, hfin], ?_⟩
          rw [Cell.word_snoc]
          exact List.prefix_append _ _
        | none =>
          by_cases hk : chk s' = true
          · exact absurd hp (hchk _ _ hpc' hk _)
          · have he : frontierChild chk splits path n s c =
                frontier chk splits (path ++ [c.val]) n s' := by
              simp [frontierChild, hf, hfin, hk]
            rw [he]
            exact ih n (by omega) (path ++ [c.val]) s'
              (by rw [Cell.word_snoc]; exact ho.code hf hfin) _ hp
              (by rw [Cell.word_snoc]; exact List.prefix_append _ _)
    · exact leaf (by rw [frontier, ite_eq_right (by simpa using hs)])
  · exact leaf (by match b, hb with | 0, _ | 1, _ | 2, _ | 3, _ => simp [frontier])

/-- Every halting program extends a cell of the frontier of any splits at any depth. -/
theorem frontierCells_cover (R0 : Nat) (splits : List (List Nat)) :
    CellsCoverHalting (frontierCells R0 splits) := by
  intro p hp
  obtain ⟨j, hj, h⟩ := frontier_covers textCheck_sound splits R0 [] PState.init OpenText.init p hp
    (by rw [Cell.word_nil]; exact List.nil_prefix)
  exact ⟨⟨j.path⟩, List.mem_map_of_mem (f := fun j : Job => (⟨j.path⟩ : Cell)) hj, h⟩

/-! ## The check of the cells -/

theorem wordsDistinct_spec : ∀ (ws : List Word) (H : Std.HashSet Word),
    wordsDistinct ws H = true → ws.Nodup ∧ ∀ w ∈ ws, H.contains w = false
  | [], _, _ => by simp
  | w :: ws, H, h => by
    simp only [wordsDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hn, hd⟩ := wordsDistinct_spec ws (H.insert w) h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hw => ?_, hn⟩, fun x hx => ?_⟩
    · have := hd w hw
      simp [Std.HashSet.contains_insert] at this
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · have := hd x hx
        simp only [Std.HashSet.contains_insert, Bool.or_eq_false_iff] at this
        exact this.2

theorem cellsDisjoint_spec {cs : List Cell} (h : cellsDisjoint cs = true) : CellsDisjoint cs := by
  simp only [cellsDisjoint, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at h
  obtain ⟨hd, hp⟩ := h
  have key : ∀ a ∈ cs, ∀ b ∈ cs, a.word <+: b.word → a.word = b.word := by
    intro a ha b hb hab
    by_contra hne
    have hlt : a.path.length < b.path.length := by
      have hl := hab.length_le
      rw [Cell.word_length, Cell.word_length] at hl
      rcases Nat.lt_or_ge a.path.length b.path.length with h | h
      · exact h
      · exact absurd (hab.eq_of_length (by rw [Cell.word_length, Cell.word_length]; omega)) hne
    have hc := hp b hb a.path.length hlt
    rw [Std.HashSet.contains_ofList] at hc
    have he : b.word.take (4 * a.path.length) = a.word := by
      rw [← Cell.word_length]
      exact (List.prefix_iff_eq_take.mp hab).symm
    rw [he] at hc
    simp only [List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq] at hc
    exact hc _ (List.mem_map_of_mem ha) rfl
  unfold CellsDisjoint
  refine (wordsDistinct_spec _ _ hd).1.pairwise_of_forall_ne fun x hx y hy hxy => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  exact ⟨fun h => hxy (key a ha b hb h), fun h => hxy (key b hb a ha h).symm⟩

theorem cellsCover_spec {cs ds : List Cell} (h : cellsCover cs ds = true) :
    ∀ d ∈ ds, ∃ c ∈ cs, c.word <+: d.word := by
  intro d hd
  simp only [cellsCover, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨w, hw, hc⟩ := h d hd
  simp only [Cell.prefixWords, List.mem_map, List.mem_range] at hw
  obtain ⟨k, _, rfl⟩ := hw
  rw [Std.HashSet.contains_ofList] at hc
  simp only [List.contains_eq_any_beq, List.any_eq_true, beq_iff_eq, List.mem_map] at hc
  obtain ⟨_, ⟨c, hc, rfl⟩, he⟩ := hc
  exact ⟨c, hc, he ▸ List.take_prefix _ _⟩

theorem Partition.mem_live {P : Partition} {c d : Cell} (hc : c ∈ P.cells) (hd : d ∈ P.frontier)
    (h : c.word <+: d.word) : c ∈ P.live := by
  simp only [Partition.live, List.mem_filter]
  refine ⟨hc, ?_⟩
  rw [Std.HashSet.contains_ofList]
  simp only [List.contains_eq_any_beq, List.any_eq_true, beq_iff_eq, List.mem_flatMap]
  refine ⟨c.word, ⟨d, hd, ?_⟩, rfl⟩
  simp only [Cell.prefixWords, List.mem_map, List.mem_range]
  refine ⟨c.path.length, ?_, ?_⟩
  · have hl := h.length_le
    rw [Cell.word_length, Cell.word_length] at hl
    omega
  · rw [← Cell.word_length]
    exact (List.prefix_iff_eq_take.mp h).symm

theorem Partition.Covers.disjoint {P : Partition} (h : P.Covers = true) : CellsDisjoint P.live := by
  simp only [Partition.Covers, Bool.and_eq_true] at h
  exact (cellsDisjoint_spec h.1).sublist (List.filter_sublist.map _)

/-- **Cells that cover the frontier cover every halting program**, by their live cells. -/
theorem Partition.Covers.halting {P : Partition} (h : P.Covers = true) :
    CellsCoverHalting P.live := by
  simp only [Partition.Covers, Bool.and_eq_true] at h
  intro p hp
  obtain ⟨d, hd, hdp⟩ := frontierCells_cover P.R0 P.splits p hp
  obtain ⟨c, hc, hcd⟩ := cellsCover_spec h.2 d hd
  exact ⟨c, Partition.mem_live hc hd hcd, hcd.trans hdp⟩

/-! ## Bounds on `Ω_U2` from cells that cover the frontier -/

/-- **The sum of facts about the live cells of cells that cover the frontier brackets `Ω_U2`**. -/
theorem Ω_U2_brackets_cover {P : Partition} {F : Cell → CellVal} {v : CellVal}
    (hF : ∀ c ∈ P.live, (F c).Holds c) (h : P.coverValue F = some v) : v.Brackets Ω_U2 := by
  unfold Partition.coverValue at h
  split at h
  · next hc =>
    obtain rfl := Option.some.inj h
    exact CellVal.brackets_Ω_U2 hF (Partition.Covers.disjoint hc) (Partition.Covers.halting hc)
  · cases h

/-- **Bounds on `Ω_U2` from facts about cells that cover the frontier**: `lo / 2^exp ≤ Ω_U2 ≤
hi / 2^exp` for the `CellVal.bounds` of `Partition.coverValue`. -/
theorem Ω_U2_bounds_cover_facts {P : Partition} {F : Cell → CellVal} {v : CellVal} {lo hi : Nat}
    (hF : ∀ c ∈ P.live, (F c).Holds c) (h : P.coverValue F = some v) (hb : v.bounds = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ v.exp ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ v.exp :=
  (Ω_U2_brackets_cover hF h).Ω_U2_bounds hb

/-- **Bounds on `Ω_U2` from cells that cover the frontier, each at settings of its own**:
`lo / 2^exp ≤ Ω_U2 ≤ hi / 2^exp` for the `CellVal.bounds` of `Partition.coverValueAt`, whenever
the cells are disjoint and every cell of the frontier of the splits extends one of them
(`Partition.Covers`), in any order. -/
theorem Ω_U2_bounds_cover {P : Partition} {A : Assignment} {v : CellVal} {lo hi : Nat}
    (h : P.coverValueAt A = some v) (hb : v.bounds = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ v.exp ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ v.exp :=
  Ω_U2_bounds_cover_facts (fun c _ => c.val_holds (A c)) h hb

end Chaitin.U2
