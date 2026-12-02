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

/-- The names of the files in the directory `rel` from the repository root, sorted. -/
def filesIn (rel : System.FilePath) : MetaM (List String) := do
  let es ← ((← Cli.repoRoot (← getFileName)) / rel).readDir
  return (es.map (·.fileName)).toList.mergeSort (· ≤ ·)

/-- `s` without `t` at its start and `u` at its end, if it has both. -/
def strip (s t u : String) : Option String :=
  if s.startsWith t && s.endsWith u && s.length ≥ t.length + u.length then
    some ((s.drop t.length).dropEnd u.length).toString
  else none

/-- The cells of a table row `| a | b |`, trimmed. -/
def rowCells (l : String) : List String :=
  (((l.trimAscii.toString.splitOn "|").drop 1).dropLast).map (·.trimAscii.toString)

/-- The tables of a Markdown text: runs of lines starting with `|` (after indentation), each as
its header cells and the cells of its rows, without the separator row `|---|`. -/
def tables (s : String) : List (List String × List (List String)) := Id.run do
  let mut out : Array (List String × List (List String)) := #[]
  let mut cur : Array (List String) := #[]
  for l in (s.splitOn "\n") ++ [""] do
    if l.trimAscii.toString.startsWith "|" then cur := cur.push (rowCells l)
    else
      if let some h := cur[0]? then
        let sep (c : String) := c.all fun ch : Char => ch == '-' || ch == ':' || ch == ' '
        let rows := (cur.toList.drop 1).filter fun r => !r.all sep
        out := out.push (h, rows)
      cur := #[]
  return out.toList

/-- The cell of `row` in the column `col` of the header `h`, if the table has that column. -/
def cell (h row : List String) (col : String) : Option String := do
  let i ← h.findIdx? (· == col)
  row[i]?

end Chaitin.DocText
