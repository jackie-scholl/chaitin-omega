import Chaitin.U2.TextDead

/-!
# The U2 text tree split into jobs

`u2Jobs splits r` walks the text from the empty word and descends into a text prefix (by its path
of symbols, `List Nat`) when its path is in `splits`, so the frontier can be refined where the
work is. Each job is a prefix just after a symbol, with its text bits left. A child on which the
text check (`textCheck`) holds gives no job, as the combined explorer drops it, so the jobs of any
splits give the bounds of the unsplit explorer wherever it expands the split prefixes. The combined explorer
values the jobs (`Chaitin.U2.u2JobVal`), and the chunked certificates (`omega u2-chunks-best`)
prove one slice of them per module by `native_decide`.

Also here: the potential `u2Pot` and the dead check `u2Dead` of the certificates.
-/

namespace Chaitin.U2

/-- A job: the path of symbols, the text bits left, and the parser state. -/
abbrev Job := List Nat × Nat × PState

/-- The potential of the certificates. -/
def u2Pot : PState → Nat :=
  let tb := mkPotTable potRounds
  tb.potIf tb.ok

def u2Dead : DeadCheck := fun P pc regs => deadFrom P deadCap deadBudget pc regs

/-- The frontier below the text prefix at `path` with parser state `s` and `b` bits left, with
the text check `chk`: the walk of the text (`walkText`) that splits the prefixes in `splits`. -/
def frontier (chk : TextCheck) (splits : List (List Nat)) (path : List Nat) (b : Nat)
    (s : PState) : List Job :=
  walkText [] (· ++ ·) [] chk (fun _ path _ => splits.contains path)
    (fun b path s => [(path, b, s)]) (fun b path c s' _ _ => [(path ++ [c.val], b, s')])
    (fun path c _ => path ++ [c.val]) b path s

theorem foldr_append_eq_flatMap {α β : Type} (l : List α) (f : α → List β) :
    l.foldr (fun c acc => f c ++ acc) [] = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.foldr_cons, ih, List.flatMap_cons]

def u2Jobs (splits : List (List Nat)) (r : Nat) : List Job :=
  frontier textCheck splits [] r PState.init

end Chaitin.U2
