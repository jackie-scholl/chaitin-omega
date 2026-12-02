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

/-- The blocks of a Markdown text, each flattened to one line: its paragraphs, list items and
headings, and its tables (as `some` their header, with no text). Code blocks are left out. -/
def mdBlocks (s : String) : List (Option (List String) × String) := Id.run do
  let mut out : Array (Option (List String) × String) := #[]
  let mut cur : Array String := #[]
  let mut inTable := false
  let mut fence := false
  for l in (s.splitOn "\n") ++ [""] do
    let t := l.trimAscii.toString
    let row := !fence && t.startsWith "|"
    if t.startsWith "```" || fence || row || t.isEmpty || t.startsWith "#" ||
        t.startsWith "* " || t.startsWith "- " then
      unless cur.isEmpty do out := out.push (none, " ".intercalate cur.toList)
      cur := #[]
    if t.startsWith "```" then fence := !fence
    else if fence then pure ()
    else if row then
      unless inTable do out := out.push (some (rowCells l), "")
    else if t.startsWith "#" then out := out.push (none, t)
    else if !t.isEmpty then cur := cur.push t
    inTable := row
  return out.toList

/-- The text blocks of a Markdown text (`mdBlocks` without the tables). -/
def textBlocks (s : String) : List String :=
  (mdBlocks s).filterMap fun (h, b) => if h.isNone then some b else none

/-- The text block just before the first table whose header `p` accepts. -/
def blockBefore (s : String) (p : List String → Bool) : Option String := do
  let bs := mdBlocks s
  let i ← bs.findIdx? fun (h, _) => h.any p
  let (none, b) ← bs[i - 1]? | none
  return b

/-- The code spans of a flattened text. -/
def codeSpans (b : String) : List String :=
  let parts := b.splitOn "`"
  (List.range parts.length).filterMap fun i => if i % 2 == 1 then parts[i]? else none

/-- The prose of a flattened text: without its code spans and the targets `](…)` of its links. -/
def prose (b : String) : String :=
  let parts := b.splitOn "`"
  let text := " ".intercalate ((List.range parts.length).filterMap fun i =>
    if i % 2 == 0 then parts[i]? else none)
  let ps := text.splitOn "]("
  " ".intercalate ((ps.headD "") :: (ps.drop 1).map fun p => ")".intercalate ((p.splitOn ")").drop 1))

/-- Whether `w` is a number such as `61` or `45.64`. -/
def isNumber (w : String) : Bool :=
  w.front.isDigit && w.back.isDigit && w.all (fun c => c.isDigit || c == '.') &&
    (w.toList.filter (· == '.')).length ≤ 1

/-- The numbers of the prose of a text, in order: words such as `61`, `45.64` or `(42`, and each
end of a range `62–67`. Not code, link targets, words such as `U2` or `§6`, nor the names
`Table 2` and `Theorem 3`. -/
def numbersIn (b : String) : List String :=
  let ws := words (prose b)
  ((ws.zip ("" :: ws)).flatMap fun (w, prev) =>
    let prev := (prev.dropWhile fun c : Char => "([*".contains c).toString
    if prev == "Table" || prev == "Theorem" then [] else
      (w.splitOn "–").filterMap fun p =>
        let p := (p.dropWhile fun c : Char => "([*~\"".contains c).toString
        let p := (p.dropEndWhile fun c : Char => ",.;:)]*!?'s".contains c).toString
        if isNumber p then some p else none)

/-- The text block of `blocks` that contains every anchor, and the problem if there is not exactly
one. -/
def blockWith (file : String) (blocks : List String) (anchors : List String) :
    Except String String :=
  match blocks.filter fun b => anchors.all (has b ·) with
  | [b] => .ok b
  | [] => .error s!"{file}: no paragraph has all of {anchors}"
  | bs => .error s!"{file}: {bs.length} paragraphs have all of {anchors}"

end Chaitin.DocText
