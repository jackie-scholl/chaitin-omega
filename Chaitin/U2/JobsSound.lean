import Chaitin.U2.Jobs
import Chaitin.U2.PotentialSound

/-!
# The jobs sum to the explorer

`sumT_frontier`: the values of the jobs of a frontier sum to `exploreTP` at its root, whichever
prefixes it splits. So `u2JobsFrom fuel k r splits 0 = u2TallyPotK fuel r k`, and
`omega2_bounds_jobs` gives bounds on `Ω_U2` from it.
-/

open scoped ENNReal

namespace Chaitin.U2

theorem Tally.add_zero (a : Tally) : a + 0 = a := by
  cases a
  show Tally.mk _ _ _ _ = _
  simp only [Tally.mk.injEq]
  exact ⟨Nat.add_zero _, Nat.add_zero _, Nat.add_zero _, Nat.add_zero _⟩

theorem sumT_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Tally) :
    sumT ((l.flatMap g).map f) = l.foldr (init := 0) fun c acc => sumT ((g c).map f) + acc := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.flatMap_cons, List.map_append, sumT_append, ih]; rfl

theorem sumT_frontier (fuel k : Nat) (splits : List (List Nat)) :
    ∀ b path s, s.finish = none →
      sumT ((frontier splits path b s).map (u2JobVal fuel k)) =
        exploreTP u2Dead fuel u2Pot k b s
  | b + 4, path, s, hs => by
    rw [frontier]
    split
    · rw [sumT_flatMap, exploreTP]
      congr 1
      funext c acc
      congr 1
      cases feed s c with
      | none => rfl
      | some s' =>
        simp only
        cases hf : s'.finish with
        | some x =>
          obtain ⟨P, d⟩ := x
          show u2JobVal fuel k _ + 0 = _
          rw [Tally.add_zero]
          simp only [u2JobVal, hf]
        | none => exact sumT_frontier fuel k splits b _ s' hf
    · show u2JobVal fuel k _ + 0 = _
      rw [Tally.add_zero]
      simp only [u2JobVal, hs]
  | 0, path, s, hs => by
    show u2JobVal fuel k _ + 0 = _
    rw [Tally.add_zero]; simp only [u2JobVal, hs]
  | 1, path, s, hs => by
    show u2JobVal fuel k _ + 0 = _
    rw [Tally.add_zero]; simp only [u2JobVal, hs]
  | 2, path, s, hs => by
    show u2JobVal fuel k _ + 0 = _
    rw [Tally.add_zero]; simp only [u2JobVal, hs]
  | 3, path, s, hs => by
    show u2JobVal fuel k _ + 0 = _
    rw [Tally.add_zero]; simp only [u2JobVal, hs]

theorem u2JobsFrom_zero (fuel k r : Nat) (splits : List (List Nat)) :
    u2JobsFrom fuel k r splits 0 = u2TallyPotK fuel r k := by
  rw [u2JobsFrom, List.drop_zero, u2Jobs, sumT_frontier fuel k splits r [] _ rfl]
  rfl

/-- **Bounds on `Ω_U2` from the jobs**, as in `omega2_bounds_potK`. -/
theorem omega2_bounds_jobs {fuel k r : Nat} {splits : List (List Nat)} {t : Tally} {lo hi : Nat}
    (h : u2JobsFrom fuel k r splits 0 = t) (hlo : t.halt = lo) (hhi : t.hiPot = hi) :
    (lo : ℝ≥0∞) / 2 ^ (r + k) ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ (r + k) := by
  rw [u2JobsFrom_zero] at h
  exact omega2_bounds_potK fuel r k lo hi (by rw [u2BoundsPotK, h, hlo, hhi])

end Chaitin.U2
