import Lean
import Chaitin.Cli

/-!
# Reading the docs

The helpers of the checks of `README.md` and `docs/` (`ChaitinFileTest/Readme.lean`,
`Versions.lean` and `CommandLines.lean`): a file of the repository read while the check is built,
and its words.
-/

namespace Chaitin.DocText

open Lean

/-- The words of `s`, split at spaces and line breaks. -/
def words (s : String) : List String :=
  ((s.splitOn "\n").flatMap (·.splitOn " ")).filter (· ≠ "")

/-- `s` with its line breaks and runs of spaces replaced by single spaces. -/
def flat (s : String) : String := " ".intercalate (words s)

/-- Whether `t` occurs in `s`. -/
def has (s t : String) : Bool := (s.splitOn t).length > 1

/-- The file at `rel` from the repository root. -/
def readRel (rel : System.FilePath) : MetaM String := do
  IO.FS.readFile ((← Cli.repoRoot (← getFileName)) / rel)

end Chaitin.DocText
