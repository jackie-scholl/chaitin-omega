module

public import Chaitin.U2.Best
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# The parallel run of the proved bounds function

`u2RunValue` values all the jobs of `u2JobsFrom`, heaviest first (`runOrder`), each in a task of
its own (`parMap`) on a fresh copy of its job (`freshJob`), and sums them; the order changes no
sum (`Tally.sum_perm`), and `u2RunValue_eq` proves its weights equal to `u2JobsFrom … 0`.

`omega u2-run` values the frontier of the chunked certificates (`u2ChunkSplits`) one slice at a
time: `u2SliceValue` values a range of jobs as `u2RunValue` values them all, `u2SliceValue_eq`
proves its weights equal to the slice's `u2ChunkSum`, and `u2JobsFrom_tiles` adds up the slices
of a cut (`Tiles`) into `u2JobsFrom … 0`. What the run computes is `u2RunSliced`: it checks the
cut and sums the slices, each either computed or read from the cache, and `u2RunSliced_eq` proves
its weights equal to `u2JobsFrom … 0` when every cached value is right, so `Ω_U2_bounds_jobs`
(and `Ω_U2_bounds_sliced`) turn what the run prints into bounds on `Ω_U2`.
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
  congr 2
  exact List.map_congr_left fun j hj => by rw [freshJob_of_mem hj]

/-- What `u2-run` computes for each slice, of jobs `a` to `a + n - 1`: their values in parallel,
as `u2RunValue` computes them, summed. -/
def u2SliceValue (fuel E Ed R : Nat) (splits : List (List Nat)) (a n : Nat) : Tally :=
  (parMap (fun j => u2JobVal fuel E Ed (freshJob j))
    (runOrder (((u2Jobs splits R).drop a).take n))).sum

theorem u2SliceValue_eq (fuel E Ed R : Nat) (splits : List (List Nat)) (a n : Nat) :
    (u2SliceValue fuel E Ed R splits a n).weights = u2ChunkSum fuel E Ed R splits a n := by
  have hp := List.mergeSort_perm (((u2Jobs splits R).drop a).take n)
    fun a b => decide (b.weight ≤ a.weight)
  simp only [u2SliceValue, parMap_eq, u2ChunkSum, runOrder]
  rw [Tally.sum_perm (hp.map _)]
  congr 2
  exact List.map_congr_left fun j hj =>
    by rw [freshJob_of_mem (List.mem_of_mem_drop (List.mem_of_mem_take hj))]

/-- Whether the slices `(start, count)` cut the jobs `a` to `len - 1` in order. -/
def Tiles : List (Nat × Nat) → Nat → Nat → Bool
  | [], a, len => len ≤ a
  | (b, n) :: cs, a, len => b == a && Tiles cs (a + n) len

theorem u2JobsFrom_tiles {fuel E Ed R : Nat} {splits : List (List Nat)} :
    ∀ {cuts : List (Nat × Nat)} {a : Nat}, Tiles cuts a (u2Jobs splits R).length →
      u2JobsFrom fuel E Ed R splits a =
        (cuts.map fun c => u2ChunkSum fuel E Ed R splits c.1 c.2).sum
  | [], _, h => u2JobsFrom_of_length (by simpa [Tiles] using h)
  | (b, n) :: cs, a, h => by
    simp only [Tiles, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [List.map_cons, List.sum_cons]
    exact u2JobsFrom_step rfl (u2JobsFrom_tiles h)

theorem Tally.weights_sum (l : List Tally) : l.sum.weights = (l.map Tally.weights).sum := by
  induction l with
  | nil => exact Tally.weights_zero
  | cons x l ih => rw [List.sum_cons, Tally.weights_add, ih, List.map_cons, List.sum_cons]

/-- The value of each slice of `cuts`, to compute when asked: the one that `cached` gives for its
range, or else its `u2SliceValue`. A `Thunk` keeps its value once computed, so `u2-run` computes
each slice once, in turn, stores it in its cache, and then sums these same thunks. -/
def u2SliceThunks (fuel E Ed R : Nat) (splits : List (List Nat)) (cuts : List (Nat × Nat))
    (cached : Nat → Nat → Option Tally) : List (Thunk Tally) :=
  cuts.map fun c => match cached c.1 c.2 with
    | some x => Thunk.pure x
    | none => Thunk.mk fun _ => u2SliceValue fuel E Ed R splits c.1 c.2

/-- The sum of the values `ts` of the slices `cuts`, if the slices cut the jobs (`Tiles`). -/
def u2RunSlicedOf (R : Nat) (splits : List (List Nat)) (cuts : List (Nat × Nat))
    (ts : List (Thunk Tally)) : Option Tally :=
  if Tiles cuts 0 (u2Jobs splits R).length then some (ts.map Thunk.get).sum else none

/-- What `omega u2-run` computes: the slices `cuts` of the jobs of `splits`, each valued by
`u2SliceValue` unless `cached` gives its value, summed, or `none` if the slices do not cut the
jobs. A run with every slice computed passes `fun _ _ => none`. -/
def u2RunSliced (fuel E Ed R : Nat) (splits : List (List Nat)) (cuts : List (Nat × Nat))
    (cached : Nat → Nat → Option Tally) : Option Tally :=
  u2RunSlicedOf R splits cuts (u2SliceThunks fuel E Ed R splits cuts cached)

theorem u2RunSliced_eq {fuel E Ed R : Nat} {splits : List (List Nat)} {cuts : List (Nat × Nat)}
    {cached : Nat → Nat → Option Tally} {x : Tally}
    (hc : ∀ a n y, cached a n = some y → y.weights = u2ChunkSum fuel E Ed R splits a n)
    (h : u2RunSliced fuel E Ed R splits cuts cached = some x) :
    x.weights = u2JobsFrom fuel E Ed R splits 0 := by
  unfold u2RunSliced u2RunSlicedOf at h
  split at h
  · rename_i ht
    obtain rfl := Option.some.inj h
    rw [u2JobsFrom_tiles ht, Tally.weights_sum, u2SliceThunks, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
    simp only [Function.comp_apply]
    split
    · next y hy => exact hc _ _ _ hy
    · exact u2SliceValue_eq ..
  · exact absurd h (by simp)

/-! ### The frontier of the chunked certificates -/

/-- The text bits that the frontier of the chunked certificates drops from a job to measure its
cost cheaply: the cost then is about a percent of the job's. -/
def chunkShift (R : Nat) : Nat := min 20 R

/-- The cost of a job measured `shift` text bits short: the nodes its value visits. Deterministic,
so the frontier and the cut that it decides are too. -/
def proxyCost (fuel E Ed shift : Nat) (j : Job) : Nat :=
  let x := u2JobVal fuel E Ed (freshJob (j.dropBits shift))
  x.tnodes + x.dnodes

/-- The frontier at depth `depth`: split uniformly until there are at least 256 jobs, then
measure every new job (`measure` gives a cost and a payload per job, or `none` when it was cut
short) and split the jobs that cost more than `1 / (4 · share)` of the total, while `more round`
holds. A round that is cut short is dropped, so the result is `none` only when the first one is.
-/
def refineFrontier {m : Type → Type} [Monad m] {α : Type} [Inhabited α] (depth share : Nat)
    (measure : Array Job → m (Option (Array (Nat × α)))) (more : Nat → m Bool)
    (report : Nat → Nat → Nat → m Unit) :
    m (Option (List (List Nat) × Array Job × Array (Nat × α))) := do
  let mut splits : List (List Nat) := []
  let mut split : Std.HashSet (List Nat) := {}
  for _ in [0:12] do
    let jobs := u2Jobs splits depth
    if jobs.length ≥ 256 then break
    let new := (jobs.filter fun j =>
      j.bits ≥ 4 && j.state.finish.isNone && !split.contains j.path).map (·.path)
    splits := splits ++ new
    split := split.insertMany new
  let mut known : Std.HashMap (List Nat) (Nat × α) := {}
  let mut best := none
  let mut round := 0
  repeat
    let jobs := (u2Jobs splits depth).toArray
    let todo := jobs.filter fun j => !known.contains j.path
    let some c ← measure todo | break
    for j in todo, x in c do
      known := known.insert j.path x
    let px := jobs.map fun j => known.getD j.path default
    best := some (splits, jobs, px)
    let total := px.foldl (· + ·.1) 0
    let big := (jobs.zip px).filter fun (j, (x, _)) =>
      4 * share * x > total && j.bits ≥ 4 && j.state.finish.isNone
    report jobs.size total big.size
    round := round + 1
    if big.isEmpty || !(← more round) then break
    splits := splits ++ big.toList.map (·.1.path)
  return best

/-- The jobs that the frontier of the chunked certificates ends with at least, so that `u2-run`
keeps every thread busy to the end. -/
def chunkFine : Nat := 4096

/-- `splits` refined level by level, splitting every unfinished job with at least 8 text bits
left, until there are at least `fine` jobs. Any splits give sound bounds (`Ω_U2_bounds_jobs`);
the tests use `refineUniform R n []`, a uniform frontier of the root. -/
def refineUniform (depth fine : Nat) (splits : List (List Nat)) : List (List Nat) := Id.run do
  let mut splits := splits
  for _ in [0:depth / 4] do
    let jobs := u2Jobs splits depth
    if jobs.length ≥ fine then break
    let more := jobs.filter fun j => j.bits ≥ 8 && j.state.finish.isNone
    if more.isEmpty then break
    splits := splits ++ more.map (·.path)
  return splits

/-- The `refineFrontier` of `u2ChunkSplits`, with every job's `proxyCost` measured in parallel:
its splits, the jobs it measured last and their costs. -/
def u2ChunkFrontier (fuel R t td share : Nat) :
    Option (List (List Nat) × Array Job × Array (Nat × Unit)) :=
  let cost := proxyCost fuel (u2Thresh R t) (u2Thresh R td) (chunkShift R)
  let measure (todo : Array Job) : Id (Option (Array (Nat × Unit))) :=
    some (parMap (fun j => (cost j, ())) todo.toList).toArray
  Id.run (refineFrontier R share measure (fun _ => pure true) fun _ _ _ => pure ())

/-- The splits of a `u2ChunkFrontier`, refined uniformly to `chunkFine` jobs. -/
def u2ChunkSplitsOf (R : Nat) :
    Option (List (List Nat) × Array Job × Array (Nat × Unit)) → List (List Nat)
  | some (splits, _, _) => refineUniform R chunkFine splits
  | none => []

/-- The frontier of the chunked certificates of `u2-chunks-best R t td` (and of `u2-run`) for
`share` slices: `refineFrontier` with every job's `proxyCost` `chunkShift R` bits short, measured
in parallel, then `refineUniform` to `chunkFine` jobs. Any splits give sound bounds
(`Ω_U2_bounds_jobs`). -/
def u2ChunkSplits (fuel R t td share : Nat) : List (List Nat) :=
  u2ChunkSplitsOf R (u2ChunkFrontier fuel R t td share)

end Chaitin.U2
