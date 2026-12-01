module

public import Chaitin.U2.RelDead
public import Chaitin.U2.Explore
public import Chaitin.U2.Potential
public import Chaitin.U2.TextDead

/-!
# The U2 text tree split into jobs

`u2Jobs splits r` walks the text from the empty word and descends into a text prefix (by its path
of symbols, `List Nat`) when its path is in `splits`, so the frontier can be refined where the
work is. Each job is a prefix just after a symbol, with its text bits left. A child on which the
text check (`textCheck`) holds gives no job, as the combined explorer drops it, so the jobs of any
splits give the bounds of the unsplit explorer wherever it expands the split prefixes. The combined explorer
values the jobs (`Chaitin.U2.u2JobVal`), and the chunked certificates (`omega u2-chunks-best`)
prove one slice of them per module by `u2_slice%` (`Chaitin.U2.SliceCmd`).

Also here: the dead check `u2Dead` of the certificates.
-/

@[expose] public section

namespace Chaitin.U2

/-- A job: a text prefix just after a symbol. -/
structure Job where
  /-- The path of symbols from the empty text. -/
  path : List Nat
  /-- The text bits left. -/
  bits : Nat
  /-- The parser state after the path. -/
  state : PState
  deriving Inhabited

/-- The job with `n` fewer text bits left. -/
def Job.dropBits (j : Job) (n : Nat) : Job := { j with bits := j.bits - n }

/-- The second cap of `u2Dead`. A smaller cap merges more values, so a search that runs out of
budget at `deadCap` can close at it: reading loops that count a register up, for one. -/
def deadRetryCap : Nat := 8

/-- A dead check: `deadFrom` at the cap `cap` with the budget `budget`; where that fails and
`retry` holds, at `deadRetryCap`; and where that fails too and `rel` holds, the relational check
`aDeadWith` at the cap `rcap` with the budget `rbudget`. Running `deadRetryCap` first is no
faster. -/
def deadWith (cap budget : Nat) (retry rel : Bool) (rcap rbudget : Nat) : DeadCheck :=
  fun P pc regs =>
    deadFrom P cap budget pc regs || (retry && deadFrom P deadRetryCap budget pc regs) ||
      (rel && aDeadWith P rcap rbudget pc regs)

/-- The dead check of the combined explorer: `deadWith` with the default caps and budgets, the
retry and the relational check `aDead`, which keeps exact differences between registers and so
closes loops that move two registers in step. -/
def u2Dead : DeadCheck := deadWith deadCap deadBudget true true deadCap deadBudget

/-- The frontier below the text prefix at `path` with parser state `s` and `b` bits left, with
the text check `chk`: the walk of the text that splits the prefixes in `splits`
(`frontier_eq_walkText`). -/
def frontier (chk : TextCheck) (splits : List (List Nat)) : List Nat → Nat → PState → List Job
  | path, b + 4, s =>
    if splits.contains path then
      (List.finRange 16).flatMap fun c =>
        match feed s c with
        | none => []
        | some s' =>
          match s'.finish with
          | some _ => [⟨path ++ [c.val], b, s'⟩]
          | none => if chk s' then [] else frontier chk splits (path ++ [c.val]) b s'
    else [⟨path, b + 4, s⟩]
  | path, b, s => [⟨path, b, s⟩]

theorem foldr_append_eq_flatMap {α β : Type} (l : List α) (f : α → List β) :
    l.foldr (fun c acc => f c ++ acc) [] = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.foldr_cons, ih, List.flatMap_cons]

/-- The frontier is a walk of the text (`walkText`). It is written with `flatMap`, which copies
less than appending the children's lists one by one. -/
theorem frontier_eq_walkText (chk : TextCheck) (splits : List (List Nat)) :
    ∀ b path s, frontier chk splits path b s =
      walkText [] (· ++ ·) [] chk (fun _ path _ => splits.contains path)
        (fun b path s => [⟨path, b, s⟩]) (fun b path c s' _ _ => [⟨path ++ [c.val], b, s'⟩])
        (fun path c _ => path ++ [c.val]) b path s
  | b + 4, path, s => by
    rw [frontier, walkText]
    split
    · rw [foldr_append_eq_flatMap]
      refine congrArg (List.flatMap · _) (funext fun c => ?_)
      cases feed s c with
      | none => rfl
      | some s' =>
        simp only
        cases s'.finish with
        | some x => rfl
        | none =>
          simp only
          split
          · rfl
          · exact frontier_eq_walkText chk splits b _ s'
    · rfl
  | 0, path, s | 1, path, s | 2, path, s | 3, path, s => by simp [frontier, walkText]

/-- `frontier` with the splits in a hash set. -/
def frontierH (chk : TextCheck) (H : Std.HashSet (List Nat)) : List Nat → Nat → PState → List Job
  | path, b + 4, s =>
    if H.contains path then
      (List.finRange 16).flatMap fun c =>
        match feed s c with
        | none => []
        | some s' =>
          match s'.finish with
          | some _ => [⟨path ++ [c.val], b, s'⟩]
          | none => if chk s' then [] else frontierH chk H (path ++ [c.val]) b s'
    else [⟨path, b + 4, s⟩]
  | path, b, s => [⟨path, b, s⟩]

/-- `frontier` by `frontierH`, which looks the paths up in a hash set (`frontier_eq_fast`). -/
def frontierFast (chk : TextCheck) (splits : List (List Nat)) (path : List Nat) (b : Nat)
    (s : PState) : List Job :=
  frontierH chk (Std.HashSet.ofList splits) path b s

theorem frontierH_eq (chk : TextCheck) (splits : List (List Nat)) :
    ∀ b path s, frontierH chk (Std.HashSet.ofList splits) path b s = frontier chk splits path b s
  | b + 4, path, s => by
    rw [frontierH, frontier, Std.HashSet.contains_ofList]
    by_cases h : splits.contains path
    · rw [ite_eq_left h, ite_eq_left h]
      refine congrArg (List.flatMap · _) (funext fun c => ?_)
      cases feed s c with
      | none => rfl
      | some s' =>
        simp only
        cases s'.finish with
        | some x => rfl
        | none =>
          simp only
          split
          · rfl
          · exact frontierH_eq chk splits b _ s'
    · rw [ite_eq_right h, ite_eq_right h]
  | 0, path, s | 1, path, s | 2, path, s | 3, path, s => by simp [frontier, frontierH]

@[csimp] theorem frontier_eq_fast : @frontier = @frontierFast := by
  funext chk splits path b s
  exact (frontierH_eq chk splits b path s).symm

/-- The jobs of the whole text tree for words of at most `r` bits, split at `splits`. -/
def u2Jobs (splits : List (List Nat)) (r : Nat) : List Job :=
  frontier textCheck splits [] r PState.init

end Chaitin.U2
