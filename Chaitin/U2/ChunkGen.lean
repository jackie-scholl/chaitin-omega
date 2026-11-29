import Chaitin.Cli
import Chaitin.U2.Best

/-!
The text of the chunked certificates that `omega u2-chunks-best` writes, and the parsers that
read the settings, cuts and slice values back when it resumes. Untrusted: the certificates are
checked by Lean when they are built.

A certificate `<pkg>.<base>` has a jobs module `<pkg>.<base>.Jobs` (the frontier `splits` and
the thresholds), one module per slice `<pkg>.<base>.C<i>` (the value of a range of jobs, by
`native_decide`), and a root module `<pkg>.<base>` that adds them up with `u2JobsFromBest_step`
and `u2JobsFromBest_of_length` into a bound on `Ω_U2` by `omega2_bounds_jobsBest`.
-/

namespace Chaitin.U2.ChunkGen

open Chaitin.Cli

/-- What `u2-chunks-best` writes: the job value, its slice statements and the root module. -/
structure ChunkMode (τ : Type) where
  /-- The module prefix of the certificate. -/
  pkg : String
  base : String
  /-- The line of the jobs file that names the settings, to resume only with the same ones. -/
  header : String
  /-- The command, for the docstrings. -/
  cmd : String
  /-- The module that defines the job value, imported by the jobs file. -/
  imp : String
  /-- The total exponent `n` of the units `2^{-n}`. -/
  n : Nat
  val : Job → τ
  /-- A deterministic cost of computing a value, to balance the slices. -/
  cost : τ → Nat
  /-- Definitions of the jobs file besides `splits`. -/
  defs : String
  /-- The statement of slice `(a, n)`. -/
  stmt : Nat → Nat → τ → String
  /-- The `(a, n)` and value of a slice module written by `stmt`, if its settings match. -/
  read : String → Option (Nat × Nat × τ)
  /-- The root module from the slice names, their values, the cuts and the number of jobs. -/
  top : Array String → Array τ → Array (Nat × Nat) → Nat → String
  /-- The bounds `(lo, hi)` in units of `2^{-n}`, and a line on the gap. -/
  summary : τ → Nat × Nat × String

/-- The numerals of a string, ignoring everything else. -/
def numsOf (l : String) : List Nat :=
  let rec go : List Char → Option Nat → List Nat
    | [], cur => cur.toList
    | c :: cs, cur =>
      if c.isDigit then go cs (some (10 * cur.getD 0 + (c.toNat - '0'.toNat)))
      else cur.toList ++ go cs none
  go l.toList none

def showPath (p : List Nat) : String := "[" ++ ", ".intercalate (p.map toString) ++ "]"

def showATally (t : ATally) : List String :=
  [t.halt, t.undec, t.text, t.dlo, t.dhi, t.tnodes, t.dnodes].map toString

/-- A tally as `⟨…⟩`, the first line starting with `first`, wrapped below it. -/
def wrapATally (first : String) (t : ATally) (tail : String) : String :=
  wrapList (first ++ "⟨") (String.ofList (List.replicate (first.length + 1) ' ')) (showATally t)
    (100 - tail.length - 1) ++ "⟩" ++ tail

/-- The text after `pre` in `s` up to `post`. -/
def between (s pre post : String) : Option String :=
  match s.splitOn pre with
  | [_, rest] => (rest.splitOn post).head?
  | _ => none

def ChunkMode.dir {τ : Type} (m : ChunkMode τ) : System.FilePath :=
  (⟨m.pkg.replace "." "/"⟩ : System.FilePath) / m.base

def ChunkMode.topPath {τ : Type} (m : ChunkMode τ) : System.FilePath :=
  (⟨m.pkg.replace "." "/"⟩ : System.FilePath) / s!"{m.base}.lean"

def ChunkMode.full {τ : Type} (m : ChunkMode τ) : String := s!"{m.pkg}.{m.base}"

/-- The words of `s`, keeping each code span in backticks as one word. -/
def wordsOf (s : String) : List String :=
  let rec go : List String → Option String → List String
    | [], cur => cur.toList
    | w :: ws, none =>
      if (w.toList.filter (· == '`')).length % 2 == 1 then go ws (some w) else w :: go ws none
    | w :: ws, some cur =>
      if (w.toList.filter (· == '`')).length % 2 == 1 then (cur ++ " " ++ w) :: go ws none
      else go ws (some (cur ++ " " ++ w))
  go (s.splitOn " ") none

/-- A module docstring, wrapped. -/
def doc (s : String) : String :=
  wrap "/-! " "" (wordsOf s) 97 ++ " -/"

def jobsFile {τ : Type} (m : ChunkMode τ) (splits : List (List Nat)) (cuts : Array (Nat × Nat)) :
    String :=
  s!"import {m.imp}\n\n" ++
  doc s!"The frontier of `{m.full}`, written by `omega {m.cmd}`: the text prefixes split into their children, and the thresholds." ++
  s!"\n\n{m.header}\n" ++
  wrap "-- cuts " "-- cuts " (cuts.toList.map fun (a, n) => s!"{a} {n}") ++
  s!"\n\nnamespace {m.full}\n\n{m.defs}\n" ++
  s!"def splits : List (List Nat) := [\n" ++ wrapList "  " "  " (splits.map showPath) ++ "]\n\n" ++
  s!"end {m.full}\n"

/-- The frontier and cuts of a jobs file written by `jobsFile` with the same settings. -/
def parseJobs {τ : Type} (m : ChunkMode τ) (text : String) : Option (List (List Nat) × Array (Nat × Nat)) := do
  let ls := text.splitOn "\n"
  guard (ls.contains m.header)
  let cutNums := (ls.filterMap fun l => (l.dropPrefix? "-- cuts").map (·.toString)).flatMap numsOf
  let rec pairs : List Nat → List (Nat × Nat)
    | a :: n :: r => (a, n) :: pairs r
    | _ => []
  let body ← between text "def splits : List (List Nat) := [" s!"end {m.full}"
  let paths := (body.splitOn "]").filterMap fun s =>
    match s.splitOn "[" with
    | [_, inner] => some (numsOf inner)
    | _ => none
  return (paths, (pairs cutNums).toArray)

def sliceFile {τ : Type} (m : ChunkMode τ) (c : String) (i count a n : Nat) (v : τ) : String :=
  s!"import {m.full}.Jobs\n\n" ++
  doc s!"Slice {i} of {count} of `{m.full}`, written by `omega {m.cmd}`: jobs {a} to {a + n - 1}." ++
  s!"\n\nnamespace {m.full}.{c}\n\nopen Chaitin.U2\n\n" ++
  s!"{m.stmt a n v}\n\nend {m.full}.{c}\n"

/-- The `have` chain from the last slice down to the first. -/
def chunkHaves (base step : String) (names : Array String) : String :=
  String.join ((List.range names.size).reverse.map fun i =>
    s!"  have e{i} := {step} {base}.{names[i]!}.chunk e{i + 1}\n")

/-- A check that the headline theorem `thm` of a certificate `pkg.base` depends only on the
standard axioms and on `nat` axioms of `native_decide` in its own modules. -/
def axiomCheck (full thm : String) (nat : Nat) : String :=
  s!"open Lean in\nrun_cmd do\n  let axs ← collectAxioms ``{thm}\n" ++
  s!"  let own := axs.filter (`{full}).isPrefixOf\n" ++
  s!"  unless own.size == {nat} && axs.all fun a =>\n" ++
  s!"      own.contains a || [``propext, ``Classical.choice, ``Quot.sound].contains a do\n" ++
  s!"    throwError \"unexpected axioms: \{axs}\"\n\n"

/-- How the thresholds stop the walk, for the docstrings. -/
def stopsText (t td : Nat) : String :=
  s!"text stopping below 2^-{t} and " ++
    if td == 0 then "no data bits walked (td = 0)" else s!"data below 2^-{td}"

/-- The combined job value with the thresholds of `u2-best R t td`, the certificate under the
module prefix `pkg`. -/
def u2BestMode (pkg : String) (fuel R t td slices : Nat) : ChunkMode ATally :=
  let base := s!"B{R}T{t}D{td}"
  let full := s!"{pkg}.{base}"
  { pkg, base,
    header := s!"-- u2-chunks-best R {R} t {t} td {td} slices {slices} fuel {fuel}",
    cmd := s!"u2-chunks-best {R} {t} {td}", imp := "Chaitin.U2.Best", n := R,
    val := u2JobValBest fuel (u2Thresh R t) (u2Thresh R td),
    cost := fun x => x.tnodes + x.dnodes
    defs := s!"def E : Nat := Chaitin.U2.u2Thresh {R} {t}\n\ndef Ed : Nat := Chaitin.U2.u2Thresh {R} {td}\n"
    stmt := fun a n v =>
      s!"theorem chunk :\n    u2ChunkSumBest {fuel} E Ed {R} splits {a} {n} =\n" ++
      wrapATally "      " v " := by" ++ "\n  native_decide"
    read := fun text => do
      let s ← between text "theorem chunk :" ":= by"
      let s ← s.trimAscii.toString.dropPrefix? "u2ChunkSumBest"
      match numsOf s.toString with
      | [f, r, a, n, h, u, x, dl, dh, tn, dn] =>
        if f == fuel && r == R then some (a, n, ⟨h, u, x, dl, dh, tn, dn⟩) else none
      | _ => none
    top := fun names vals cuts njobs =>
      let total := vals.foldr (· + ·) 0
      let imports := String.join (names.toList.map fun c => s!"import {full}.{c}\n")
      let m := names.size
      let fn := s!"u2JobsFromBest {fuel} {base}.E {base}.Ed {R} {base}.splits"
      s!"import Chaitin.U2.BestSound\n{imports}\n" ++
      doc (s!"The certificate for Ω_U2 from the combined explorer with depth at most {R}, " ++
        s!"{stopsText t td}, from {m} slices of the {njobs} jobs of `{base}.splits`, written by " ++
        s!"`omega u2-chunks-best {R} {t} {td}`. Build it with `lake build {full}`.") ++
      s!"\n\nopen scoped ENNReal\n\nnamespace {pkg}\n\nopen Chaitin.U2\n\n" ++
      s!"theorem {base}.length : (u2Jobs {base}.splits {R}).length = {njobs} := by native_decide\n\n" ++
      s!"theorem {base}.total :\n    {fn} 0 =\n" ++ wrapATally "      " total " := by" ++ "\n" ++
      s!"  have e{m} : {fn} {(cuts.back?.map fun (a, n) => a + n).getD 0} = 0 :=\n" ++
      s!"    u2JobsFromBest_of_length (Nat.le_of_eq {base}.length)\n" ++
      s!"{chunkHaves base "u2JobsFromBest_step" names}  exact e0.trans rfl\n\n" ++
      s!"theorem omega2_bounds_{base} :\n" ++
      wrap "    " "      " [s!"({total.lo potD} : ℝ≥0∞) / 2 ^ {R} ≤ Ω_U2 ∧",
        s!"Ω_U2 ≤ {total.hi potD} / 2 ^ {R} :="] ++
      s!"\n  omega2_bounds_jobsBest {base}.total rfl rfl\n\n" ++
      axiomCheck full s!"omega2_bounds_{base}" (m + 1) ++
      s!"end {pkg}\n"
    summary := fun x =>
      let up (n : Nat) := (n + potD - 1) / potD
      (x.lo potD, x.hi potD,
        s!"open text and data leaves {up (x.text + x.dhi - x.dlo)} (open text above {up x.text}), undecided {x.undec}") }

/-- Every file of a certificate, relative to the package root, from its frontier, cuts and slice
values. -/
def certFiles {τ : Type} [Add τ] [Zero τ] (m : ChunkMode τ) (splits : List (List Nat))
    (cuts : Array (Nat × Nat)) (vals : Array τ) : List (System.FilePath × String) :=
  let names := sliceNames cuts.size
  let njobs := (u2Jobs splits m.n).length
  [(m.dir / "Jobs.lean", jobsFile m splits cuts)] ++
  (List.range cuts.size).map (fun i =>
    let (a, n) := cuts[i]!
    (m.dir / s!"{names[i]!}.lean", sliceFile m names[i]! i cuts.size a n (vals.getD i 0))) ++
  [(m.topPath, m.top names vals cuts njobs)]

end Chaitin.U2.ChunkGen
