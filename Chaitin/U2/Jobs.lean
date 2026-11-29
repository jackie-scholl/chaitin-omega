import Chaitin.U2.Potential

/-!
# The U2 explorer split into jobs

`u2TallyPotK fuel r k` is a sum over a *frontier* of the text tree: `u2Jobs splits r` walks the
text from the empty word and descends into a text prefix (by its path of symbols, `List Nat`)
when its path is in `splits`, so the frontier can be refined where the work is. Each job is a
prefix just after a symbol, with its text bits left; its value `u2JobVal` is what `exploreTP`
(or, after `%`, `exploreDS`) gives below it. `u2ChunkSum` sums the jobs `a, …, a + n - 1`, and
`u2JobsFrom` the jobs from `a` on. The chunked certificates (`omega u2-chunks`) prove one slice
per module by `native_decide`; `Chaitin.U2.omega2_bounds_jobs` turns the sum of all of them into
bounds on `Ω_U2`.
-/

namespace Chaitin.U2

/-- A job: the path of symbols, the text bits left, and the parser state. -/
abbrev Job := List Nat × Nat × PState

def sumT : List Tally → Tally := List.foldr (· + ·) 0

/-- The potential of the certificates. -/
def u2Pot : PState → Nat :=
  let tb := mkPotTable potRounds
  tb.potIf tb.ok

def u2Dead : DeadCheck := fun P pc regs => deadFrom P deadCap deadBudget pc regs

/-- The tally below a job. -/
def u2JobVal (fuel k : Nat) (j : Job) : Tally :=
  match j.2.2.finish with
  | some (P, d) => exploreDS u2Dead P fuel (j.2.1 + k) d
  | none => exploreTP u2Dead fuel u2Pot k j.2.1 j.2.2

/-- The frontier below the text prefix at `path` with parser state `s` and `b` bits left. -/
def frontier (splits : List (List Nat)) : List Nat → Nat → PState → List Job
  | path, b + 4, s =>
    if splits.contains path then
      (List.finRange 16).flatMap fun c =>
        match feed s c with
        | none => []
        | some s' =>
          match s'.finish with
          | some _ => [(path ++ [c.val], b, s')]
          | none => frontier splits (path ++ [c.val]) b s'
    else [(path, b + 4, s)]
  | path, b, s => [(path, b, s)]

def u2Jobs (splits : List (List Nat)) (r : Nat) : List Job := frontier splits [] r PState.init

def u2ChunkSum (fuel k r : Nat) (splits : List (List Nat)) (a n : Nat) : Tally :=
  sumT ((((u2Jobs splits r).drop a).take n).map (u2JobVal fuel k))

def u2JobsFrom (fuel k r : Nat) (splits : List (List Nat)) (a : Nat) : Tally :=
  sumT (((u2Jobs splits r).drop a).map (u2JobVal fuel k))

theorem Tally.add_assoc (a b c : Tally) : a + b + c = a + (b + c) := by
  show Tally.mk _ _ _ _ = Tally.mk _ _ _ _
  simp only [Tally.mk.injEq]
  exact ⟨Nat.add_assoc .., Nat.add_assoc .., Nat.add_assoc .., Nat.add_assoc ..⟩

theorem Tally.zero_add (a : Tally) : 0 + a = a := by
  cases a
  show Tally.mk _ _ _ _ = _
  simp only [Tally.mk.injEq]
  exact ⟨Nat.zero_add _, Nat.zero_add _, Nat.zero_add _, Nat.zero_add _⟩

theorem sumT_append (l₁ l₂ : List Tally) : sumT (l₁ ++ l₂) = sumT l₁ + sumT l₂ := by
  induction l₁ with
  | nil => exact (Tally.zero_add _).symm
  | cons x l ih =>
    show x + sumT (l ++ l₂) = x + sumT l + sumT l₂
    rw [ih, Tally.add_assoc]

theorem u2JobsFrom_step {fuel k r : Nat} {splits : List (List Nat)} {a n b : Nat} {x y : Tally}
    (hx : u2ChunkSum fuel k r splits a n = x) (hy : u2JobsFrom fuel k r splits b = y)
    (hab : a + n = b := by rfl) : u2JobsFrom fuel k r splits a = x + y := by
  subst hab hx hy
  unfold u2JobsFrom u2ChunkSum
  calc _ = sumT ((((u2Jobs splits r).drop a).take n ++
        ((u2Jobs splits r).drop a).drop n).map (u2JobVal fuel k)) := by
        rw [List.take_append_drop]
    _ = _ := by rw [List.map_append, sumT_append, List.drop_drop]

theorem u2JobsFrom_of_length {fuel k r : Nat} {splits : List (List Nat)} {a : Nat}
    (h : (u2Jobs splits r).length ≤ a) : u2JobsFrom fuel k r splits a = 0 := by
  simp [u2JobsFrom, List.drop_eq_nil_of_le h, sumT]

end Chaitin.U2
