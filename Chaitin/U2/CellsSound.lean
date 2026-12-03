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
    have hb := jobValQ_sound (u2Kit (Job.depth ⟨c.path, st.R - 4 * c.path.length, s⟩))
      slTable_loSoundN dbDefault eqDefault st.fuel
      (u2Thresh st.R st.t) (u2Thresh st.R st.td) c.path (st.R - 4 * c.path.length) s c.word
      (Cell.parse_word hs)
    rw [u2Kit_parts, ← u2JobVal_eq, Cell.word_length] at hb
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

/-- **Bounds on `Ω_U2` from facts about the cells of a partition**: `lo / 2^exp ≤ Ω_U2 ≤
hi / 2^exp` for the `CellVal.bounds` of the sum of values that hold of its cells. -/
theorem Ω_U2_bounds_facts {P : Partition} {F : Cell → CellVal} {v : CellVal} {lo hi : Nat}
    (hF : ∀ c ∈ P.cells, (F c).Holds c) (h : P.value F = some v) (hb : v.bounds = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ v.exp ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ v.exp := by
  have hs := Ω_U2_brackets_facts hF h
  have ht : (Tally.ofText v.lo v.hi).Bounds potD [] v.exp := by
    simpa [Tally.Bounds, CellVal.Brackets, Ω_U2] using hs
  have hr := Ω_U2_bounds_of_tally (by simp [potD]) ht
  simp only [CellVal.bounds, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simpa [Tally.lo, Tally.hi, Weights.lo, Weights.hi, Tally.weights, Tally.ofText] using hr

/-- **Bounds on `Ω_U2` from the cells of a partition, each at settings of its own**:
`lo / 2^exp ≤ Ω_U2 ≤ hi / 2^exp` for the `CellVal.bounds` of `Partition.valueAt`. The cells need
not share a depth. -/
theorem Ω_U2_bounds_cells {P : Partition} {A : Assignment} {v : CellVal} {lo hi : Nat}
    (h : P.valueAt A = some v) (hb : v.bounds = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ v.exp ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ v.exp :=
  Ω_U2_bounds_facts (fun c _ => c.val_holds (A c)) h hb

end Chaitin.U2
