module

public import Chaitin.U2.Best

/-!
# The parallel run of the proved bounds function

`omega u2-run` computes `u2RunValue`: the jobs of `u2JobsFrom`, heaviest first (`runOrder`), each
valued in a task of its own (`parMap`) on a fresh copy of its job (`freshJob`), and summed; the
order changes no sum (`Tally.sum_perm`).
`u2RunValue_eq` proves its weights equal to `u2JobsFrom … 0`, so `Ω_U2_bounds_jobs` turns what
the run prints into bounds on `Ω_U2`.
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

/-- What `u2-run` computes: the value of every job, in parallel, each on its fresh copy
(`freshJob`), heaviest first (`runOrder`), summed. -/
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

end Chaitin.U2
