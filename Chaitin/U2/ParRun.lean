module

public import Chaitin.U2.Best

/-!
# The parallel run of the proved bounds function

`u2RunValue` values all the jobs of `u2JobsFrom`, heaviest first (`runOrder`), each in a task of
its own (`parMap`) on a fresh copy of its job (`freshJob`), and sums them; the order changes no
sum (`Tally.sum_perm`), and `u2RunValue_eq` proves its weights equal to `u2JobsFrom … 0`.

`omega u2-run` values the frontier of the chunked certificates (`u2ChunkSplits`,
`Chaitin.U2.Frontier`) one slice at a time: `u2SliceValue` values a range of jobs as `u2RunValue`
values them all, `u2SliceValue_eq` proves its weights equal to the slice's `u2ChunkSum`, and
`u2JobsFrom_tiles` adds up the slices of a cut (`Tiles`) into `u2JobsFrom … 0`. What the run
computes is `u2RunSliced`: it checks the cut and sums the slices, each either computed or read
from the cache (`Chaitin.U2.Run`), and `u2RunSliced_eq` proves its weights equal to
`u2JobsFrom … 0` when every cached value is right, so `Ω_U2_bounds_jobs` (and
`Ω_U2_bounds_sliced`) turn what the run prints into bounds on `Ω_U2`. The run computes the slice
values on threads of their own, in any order, and sums them with `u2RunSlicedOf`, as
`u2RunSliced` does: `u2RunSlicedOf_eq` (and `u2RunSlicedOf_computed`, with no cache) proves that
sum `u2RunSliced` when each value is that of its slice.
-/

@[expose] public section

namespace Chaitin

/-- `l.map f`, with every element evaluated in a task on the default thread pool. -/
def parMap {α β : Type} (f : α → β) (l : List α) : List β :=
  (l.map fun a => Task.spawn fun _ => f a).map Task.get

theorem parMap_eq {α β : Type} (f : α → β) (l : List α) : parMap f l = l.map f := by
  simp [parMap, Task.spawn]

end Chaitin

namespace Chaitin.U2

/-- The parser state after the symbols `p` from `s`. -/
def feedPath : PState → List Nat → Option PState
  | s, [] => some s
  | s, c :: p => (feed s ⟨c % 16, Nat.mod_lt _ (by decide)⟩).bind (feedPath · p)

/-- The job `j` with its parser state rebuilt from its path. A task that values a job from a
shared list should value its fresh copy: the shared states are marked as shared between threads,
so that every reference count change on them, and on the instructions of every program built
from them, is atomic, and contended between the tasks of sibling jobs. -/
def freshJob (j : Job) : Job :=
  match feedPath PState.init j.path with
  | some s => { j with state := s }
  | none => j

theorem frontier_feedPath (chk : TextCheck) (splits : List (List Nat)) :
    ∀ (b : Nat) (path : List Nat) (s : PState) (j : Job), j ∈ frontier chk splits path b s →
      ∃ q, j.path = path ++ q ∧ feedPath s q = some j.state := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
  intro path s j h
  have base : j = ⟨path, b, s⟩ → ∃ q, j.path = path ++ q ∧ feedPath s q = some j.state := by
    rintro rfl
    exact ⟨[], by simp, rfl⟩
  obtain ⟨n, rfl⟩ | hb : (∃ n, b = n + 4) ∨ b < 4 := by
    by_cases h4 : 4 ≤ b
    · exact .inl ⟨b - 4, by omega⟩
    · exact .inr (by omega)
  · rw [frontier] at h
    split at h
    · simp only [List.mem_flatMap] at h
      obtain ⟨c, -, hc⟩ := h
      have hcv : (⟨c.val % 16, Nat.mod_lt _ (by decide)⟩ : Code) = c :=
        Fin.ext (Nat.mod_eq_of_lt c.isLt)
      split at hc
      · simp at hc
      · rename_i s' hs'
        split at hc
        · simp only [List.mem_singleton] at hc
          subst hc
          exact ⟨[c.val], by simp, by simp [feedPath, hcv, hs']⟩
        · split at hc
          · simp at hc
          · obtain ⟨q, hq, hf⟩ := ih n (by omega) _ _ _ hc
            exact ⟨c.val :: q, by simp [hq], by simp [feedPath, hcv, hs', hf]⟩
    · exact base (List.mem_singleton.mp h)
  · have : frontier chk splits path b s = [⟨path, b, s⟩] := by
      match b, hb with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp [frontier]
    rw [this] at h
    exact base (List.mem_singleton.mp h)

theorem freshJob_of_mem {splits : List (List Nat)} {R : Nat} {j : Job}
    (h : j ∈ u2Jobs splits R) : freshJob j = j := by
  obtain ⟨q, hq, hf⟩ := frontier_feedPath _ _ _ _ _ _ h
  simp only [List.nil_append] at hq
  unfold freshJob
  rw [hq, hf, ← hq]

/-- The value of every job, in parallel, each on its fresh copy (`freshJob`), heaviest first
(`runOrder`), summed. -/
def u2RunValue (fuel E Ed R : Nat) (splits : List (List Nat)) : Tally :=
  (parMap (fun j => u2JobVal fuel E Ed (freshJob j)) (runOrder (u2Jobs splits R))).sum

/-- A sum of tallies does not depend on the order. -/
theorem Tally.sum_perm {l₁ l₂ : List Tally} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  simp only [List.sum]
  exact h.foldr_eq' (fun x _ y _ z => Tally.add_left_comm y x z) 0

theorem u2RunValue_eq (fuel E Ed R : Nat) (splits : List (List Nat)) :
    (u2RunValue fuel E Ed R splits).weights = u2JobsFrom fuel E Ed R splits 0 := by
  have hp := List.mergeSort_perm (u2Jobs splits R) fun a b => decide (b.weight ≤ a.weight)
  simp only [u2RunValue, parMap_eq, u2JobsFrom, List.drop_zero, runOrder]
  rw [Tally.sum_perm (hp.map _)]
  refine congrArg (fun l : List Tally => l.sum.weights) ?_
  exact List.map_congr_left fun j hj => by rw [freshJob_of_mem hj]

/-- The slice of the jobs `jobs` from `a` to `a + n - 1`, valued as `u2RunValue` values all the
jobs: their values in parallel, summed. -/
def u2SliceValueOf (fuel E Ed : Nat) (jobs : List Job) (a n : Nat) : Tally :=
  (parMap (fun j => u2JobVal fuel E Ed (freshJob j)) (runOrder ((jobs.drop a).take n))).sum

/-- What `u2-run` computes for each slice, of jobs `a` to `a + n - 1`: their values in parallel,
as `u2RunValue` computes them, summed. -/
def u2SliceValue (fuel E Ed R : Nat) (splits : List (List Nat)) (a n : Nat) : Tally :=
  u2SliceValueOf fuel E Ed (u2Jobs splits R) a n

theorem u2SliceValue_eq (fuel E Ed R : Nat) (splits : List (List Nat)) (a n : Nat) :
    (u2SliceValue fuel E Ed R splits a n).weights = u2ChunkSum fuel E Ed R splits a n := by
  have hp := List.mergeSort_perm (((u2Jobs splits R).drop a).take n)
    fun a b => decide (b.weight ≤ a.weight)
  simp only [u2SliceValue, u2SliceValueOf, parMap_eq, u2ChunkSum, runOrder]
  rw [Tally.sum_perm (hp.map _)]
  refine congrArg (fun l : List Tally => l.sum.weights) ?_
  exact List.map_congr_left fun j hj =>
    by rw [freshJob_of_mem (List.mem_of_mem_drop (List.mem_of_mem_take hj))]

/-- Whether the slices `(start, count)` cut the jobs `a` to `len - 1` in order, the last one
ending at `len`. -/
def Tiles : List (Nat × Nat) → Nat → Nat → Bool
  | [], a, len => a == len
  | (b, n) :: cs, a, len => b == a && Tiles cs (a + n) len

theorem u2JobsFrom_tiles {fuel E Ed R : Nat} {splits : List (List Nat)} :
    ∀ {cuts : List (Nat × Nat)} {a : Nat}, Tiles cuts a (u2Jobs splits R).length →
      u2JobsFrom fuel E Ed R splits a =
        (cuts.map fun c => u2ChunkSum fuel E Ed R splits c.1 c.2).sum
  | [], _, h => u2JobsFrom_of_length (by simp only [Tiles, beq_iff_eq] at h; omega)
  | (b, n) :: cs, a, h => by
    simp only [Tiles, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [List.map_cons, List.sum_cons]
    exact u2JobsFrom_step rfl (u2JobsFrom_tiles h)

theorem Tally.weights_sum (l : List Tally) : l.sum.weights = (l.map Tally.weights).sum := by
  induction l with
  | nil => exact Tally.weights_zero
  | cons x l ih => rw [List.sum_cons, Tally.weights_add, ih, List.map_cons, List.sum_cons]

/-- The value of the slice `c` of the jobs `jobs`: the one that `cached` gives for its range, or
else its `u2SliceValueOf`. -/
def u2SliceOr (fuel E Ed : Nat) (jobs : List Job) (cached : Nat → Nat → Option Tally)
    (c : Nat × Nat) : Tally :=
  match cached c.1 c.2 with
  | some x => x
  | none => u2SliceValueOf fuel E Ed jobs c.1 c.2

/-- The sum of the values `vals` of the slices `cuts`, if the slices cut the jobs `jobs`
(`Tiles`). -/
def u2RunSlicedOf (jobs : List Job) (cuts : List (Nat × Nat)) (vals : List Tally) :
    Option Tally :=
  if Tiles cuts 0 jobs.length then some vals.sum else none

/-- What `omega u2-run` computes: the slices `cuts` of the jobs of `splits`, each valued by
`u2SliceValue` unless `cached` gives its value (`u2SliceOr`), summed, or `none` if the slices do
not cut the jobs. The jobs are listed once, for the check and for every slice. A run with every
slice computed passes `fun _ _ => none`. -/
def u2RunSliced (fuel E Ed R : Nat) (splits : List (List Nat)) (cuts : List (Nat × Nat))
    (cached : Nat → Nat → Option Tally) : Option Tally :=
  let jobs := u2Jobs splits R
  u2RunSlicedOf jobs cuts (cuts.map (u2SliceOr fuel E Ed jobs cached))

/-- The glue of `omega u2-run`: slice values computed in any order, one per slice, each the one
`u2SliceOr` gives, summed by `u2RunSlicedOf`, are `u2RunSliced`. -/
theorem u2RunSlicedOf_eq {fuel E Ed R : Nat} {splits : List (List Nat)}
    {cuts : List (Nat × Nat)} {cached : Nat → Nat → Option Tally} {vals : List Tally}
    (hl : vals.length = cuts.length)
    (hv : ∀ i (hi : i < vals.length) (hc : i < cuts.length),
      vals[i] = u2SliceOr fuel E Ed (u2Jobs splits R) cached cuts[i]) :
    u2RunSlicedOf (u2Jobs splits R) cuts vals = u2RunSliced fuel E Ed R splits cuts cached := by
  have : vals = cuts.map (u2SliceOr fuel E Ed (u2Jobs splits R) cached) :=
    List.ext_getElem (by simp [hl]) fun i h1 h2 => by simp [hv i h1 (by simpa using h2)]
  subst this
  rfl

/-- With no cache: slice values each its `u2SliceValue`, summed by `u2RunSlicedOf`, are the call
`u2RunSliced … (fun _ _ => none)` of `Ω_U2_bounds_sliced`. -/
theorem u2RunSlicedOf_computed {fuel E Ed R : Nat} {splits : List (List Nat)}
    {cuts : List (Nat × Nat)} {vals : List Tally} (hl : vals.length = cuts.length)
    (hv : ∀ i (hi : i < vals.length) (hc : i < cuts.length),
      vals[i] = u2SliceValue fuel E Ed R splits cuts[i].1 cuts[i].2) :
    u2RunSlicedOf (u2Jobs splits R) cuts vals =
      u2RunSliced fuel E Ed R splits cuts (fun _ _ => none) :=
  u2RunSlicedOf_eq hl hv

theorem u2RunSliced_eq {fuel E Ed R : Nat} {splits : List (List Nat)} {cuts : List (Nat × Nat)}
    {cached : Nat → Nat → Option Tally} {x : Tally}
    (hc : ∀ a n y, cached a n = some y → y.weights = u2ChunkSum fuel E Ed R splits a n)
    (h : u2RunSliced fuel E Ed R splits cuts cached = some x) :
    x.weights = u2JobsFrom fuel E Ed R splits 0 := by
  unfold u2RunSliced u2RunSlicedOf at h
  simp only at h
  split at h
  · rename_i ht
    obtain rfl := Option.some.inj h
    rw [u2JobsFrom_tiles ht, Tally.weights_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
    simp only [Function.comp_apply, u2SliceOr]
    split
    · next y hy => exact hc _ _ _ hy
    · exact u2SliceValue_eq ..
  · exact absurd h (by simp)

end Chaitin.U2
