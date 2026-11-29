import Chaitin.U2.Potential

/-!
# The U2 text tree split into jobs

`u2Jobs splits r` walks the text from the empty word and descends into a text prefix (by its path
of symbols, `List Nat`) when its path is in `splits`, so the frontier can be refined where the
work is. Each job is a prefix just after a symbol, with its text bits left. The combined explorer
values the jobs (`Chaitin.U2.u2JobVal`), and the chunked certificates (`omega u2-chunks-best`)
prove one slice of them per module by `native_decide`.

`frontier` applies no text check at the split prefixes it descends through: a job applies the
check at its own root, but `textCheck` holds only at states where an instruction was just
finished (`PState.atBoundary`), so the jobs below a split prefix that the check would remove
are not all removed. Finer splits are as sound but can widen the gap.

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

end Chaitin.U2
