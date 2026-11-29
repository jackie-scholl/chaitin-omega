import Chaitin.Cli
import Chaitin.U2.Best

/-!
The text of the chunked certificates that `omega u2-chunks-best` writes, and the parser that
reads the settings and cuts back when it runs again. Untrusted: the certificates are checked by
Lean when they are built.

A certificate `<pkg>.<base>` has a jobs module `<pkg>.<base>.Jobs` (the frontier `splits` and
the thresholds), one module per slice `<pkg>.<base>.C<i>`, which states and computes the value of
a range of jobs with `u2_slice%` (`Chaitin.U2.SliceCmd`) while it is built, and a root module
`<pkg>.<base>.Total` whose `u2_total%` (`Chaitin.U2.TotalCmd`) adds them up with
`u2JobsFrom_step` and `u2JobsFrom_of_length` into a bound on `Ω_U2` by `omega2_bounds_jobs`. The
generator computes no slice value.
-/

namespace Chaitin.U2.ChunkGen

open Chaitin.Cli

/-- What `u2-chunks-best` writes: the job value, its slice commands and the root module. -/
structure ChunkMode (τ : Type) where
  /-- The module prefix of the certificate. -/
  pkg : String
  /-- The last component of the certificate's module name. -/
  base : String
  /-- The line of the jobs file that names the settings, to run again only with the same ones. -/
  header : String
  /-- The command, for the docstrings. -/
  cmd : String
  /-- The module that defines the job value, imported by the jobs file. -/
  imp : String
  /-- The total exponent `n` of the units `2^{-n}`. -/
  n : Nat
  /-- The value of a job, computed by each slice. -/
  val : Job → τ
  /-- A deterministic cost of computing a value, to balance the slices. -/
  cost : τ → Nat
  /-- Definitions of the jobs file besides `splits`. -/
  defs : String
  /-- The command of slice `(a, n)`. -/
  stmt : Nat → Nat → String
  /-- The root module from the slice names, the cuts and the number of jobs. -/
  top : Array String → Array (Nat × Nat) → Nat → String

/-- The numerals of a string, ignoring everything else. -/
def numsOf (l : String) : List Nat :=
  let rec /-- The numerals of the remaining characters, given the numeral being read. -/
    go : List Char → Option Nat → List Nat
    | [], cur => cur.toList
    | c :: cs, cur =>
      if c.isDigit then go cs (some (10 * cur.getD 0 + (c.toNat - '0'.toNat)))
      else cur.toList ++ go cs none
  go l.toList none

/-- A frontier path as a Lean list literal. -/
def showPath (p : List Nat) : String := "[" ++ ", ".intercalate (p.map toString) ++ "]"

/-- The text after `pre` in `s` up to `post`. -/
def between (s pre post : String) : Option String :=
  match s.splitOn pre with
  | [_, rest] => (rest.splitOn post).head?
  | _ => none

/-- The directory of the jobs and slice modules. -/
def ChunkMode.dir {τ : Type} (m : ChunkMode τ) : System.FilePath :=
  (⟨m.pkg.replace "." "/"⟩ : System.FilePath) / m.base

/-- The file of the root module, next to the slices, so that no module of the certificate is a
prefix of another (`leanchecker` reads its arguments as module prefixes). -/
def ChunkMode.topPath {τ : Type} (m : ChunkMode τ) : System.FilePath := m.dir / "Total.lean"

/-- The common prefix of the certificate's modules, and the namespace of its definitions. -/
def ChunkMode.full {τ : Type} (m : ChunkMode τ) : String := s!"{m.pkg}.{m.base}"

/-- The module name of the root module. -/
def ChunkMode.rootModule {τ : Type} (m : ChunkMode τ) : String := s!"{m.full}.Total"

/-- The words of `s`, keeping each code span in backticks as one word. -/
def wordsOf (s : String) : List String :=
  let rec /-- The words from the remaining pieces, given the open code span being joined. -/
    go : List String → Option String → List String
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

/-- The text of the jobs module: the settings header, the cuts and the frontier `splits`. -/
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
  let rec /-- The numbers taken two at a time. -/ pairs : List Nat → List (Nat × Nat)
    | a :: n :: r => (a, n) :: pairs r
    | _ => []
  let body ← between text "def splits : List (List Nat) := [" s!"end {m.full}"
  let paths := (body.splitOn "]").filterMap fun s =>
    match s.splitOn "[" with
    | [_, inner] => some (numsOf inner)
    | _ => none
  return (paths, (pairs cutNums).toArray)

/-- The text of the slice module `c`, number `i` of `count`, for jobs `a` to `a + n - 1`. -/
def sliceFile {τ : Type} (m : ChunkMode τ) (c : String) (i count a n : Nat) : String :=
  s!"import {m.full}.Jobs\nimport Chaitin.U2.SliceCmd\n\n" ++
  doc s!"Slice {i} of {count} of `{m.full}`, written by `omega {m.cmd}`: jobs {a} to {a + n - 1}, computed once by `u2_slice%` when the module is built." ++
  s!"\n\nnamespace {m.full}.{c}\n\nopen Chaitin.U2\n\n" ++
  s!"{m.stmt a n}\n\nend {m.full}.{c}\n"

/-- The order of `#print axioms` (`Lean.Name.lt`): fewer components first, then the components
from the root. -/
def nameLt (a b : String) : Bool :=
  let ca := a.splitOn "."
  let cb := b.splitOn "."
  ca.length < cb.length || ca.length == cb.length && decide (ca < cb)

/-- A `#guard_msgs` check that the theorem `thm` depends on exactly the standard axioms and the
axioms `own`. -/
def axiomCheck (thm : String) (own : List String) : String :=
  let axs := (["propext", "Classical.choice", "Quot.sound"] ++ own).toArray.qsort nameLt
  s!"/--\ninfo: '{thm}' depends on axioms: [" ++ ",\n ".intercalate axs.toList ++ "]\n-/\n" ++
  s!"#guard_msgs in\n#print axioms {thm}\n"

/-- How the thresholds stop the walk, for the docstrings. -/
def stopsText (t td : Nat) : String :=
  s!"text stopping below 2^-{t} and " ++
    if td == 0 then "no data bits walked (td = 0)" else s!"data below 2^-{td}"

/-- The combined job value with the thresholds of `u2-best R t td`, the certificate under the
module prefix `pkg`. -/
def u2BestMode (pkg : String) (fuel R t td slices : Nat) : ChunkMode Tally :=
  let base := s!"B{R}T{t}D{td}"
  let full := s!"{pkg}.{base}"
  { pkg, base,
    header := s!"-- u2-chunks-best R {R} t {t} td {td} slices {slices} fuel {fuel}",
    cmd := s!"u2-chunks-best {R} {t} {td}", imp := "Chaitin.U2.Best", n := R,
    val := u2JobVal fuel (u2Thresh R t) (u2Thresh R td),
    cost := fun x => x.tnodes + x.dnodes
    defs := s!"def E : Nat := Chaitin.U2.u2Thresh {R} {t}\n\ndef Ed : Nat := Chaitin.U2.u2Thresh {R} {td}\n"
    stmt := fun a n => s!"u2_slice% chunk : u2ChunkSum {fuel} E Ed {R} splits {a} {n}"
    top := fun names _ njobs =>
      let imports := String.join (names.toList.map fun c => s!"import {full}.{c}\n")
      let m := names.size
      let thm := s!"{pkg}.omega2_bounds_{base}"
      s!"import Chaitin.U2.TotalCmd\n{imports}\n" ++
      doc (s!"The certificate for Ω_U2 from the combined explorer with depth at most {R}, " ++
        s!"{stopsText t td}, from {m} slices of the {njobs} jobs of `{base}.splits`, written by " ++
        s!"`omega u2-chunks-best {R} {t} {td}`. Build it with `lake build {full}.Total`: " ++
        "`u2_total%` adds up the values of the slices and states the bounds " ++
        s!"`omega2_bounds_{base}`, which it prints.") ++
      s!"\n\nnamespace {pkg}\n\nopen Chaitin.U2\n\n" ++
      s!"theorem {base}.length : (u2Jobs {base}.splits {R}).length = {njobs} := by native_decide\n\n" ++
      wrap "u2_total% " "  " ([s!"{base}.total,", s!"omega2_bounds_{base}", "from",
        s!"{base}.length"] ++ names.toList.map fun c => s!"{base}.{c}.chunk") ++
      s!"\n\nend {pkg}\n\n" ++
      axiomCheck thm (s!"{full}.length._native.native_decide.ax_1_1" ::
        names.toList.map fun c => s!"{full}.{c}.chunk._native.u2_slice.ax_1") }

/-- Every file of a certificate, relative to the package root, from its frontier and cuts. -/
def certFiles {τ : Type} (m : ChunkMode τ) (splits : List (List Nat))
    (cuts : Array (Nat × Nat)) : List (System.FilePath × String) :=
  let names := sliceNames cuts.size
  let njobs := (u2Jobs splits m.n).length
  [(m.dir / "Jobs.lean", jobsFile m splits cuts)] ++
  (List.range cuts.size).map (fun i =>
    let (a, n) := cuts[i]!
    (m.dir / s!"{names[i]!}.lean", sliceFile m names[i]! i cuts.size a n)) ++
  [(m.topPath, m.top names cuts njobs)]

end Chaitin.U2.ChunkGen
