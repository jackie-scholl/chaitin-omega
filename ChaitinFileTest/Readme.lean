import Certificates
import Chaitin.Cli
import Chaitin.U2.Cli
import Chaitin.U2.FixedBits
import ChaitinFileTest.DocText

/-!
# The docs state the certified bounds and the recorded runs

Reads `README.md`, `docs/RESULTS.md`, `docs/HISTORY.md` and the recorded runs in `docs/runs/` (at
the repository root, `Chaitin.Cli.repoRoot`) while this module is built, and checks the numbers
the docs state:

* every row of a table of `docs/RESULTS.md` with bounds: it names its theorem (a column
  `certificate`) or its recorded run (a column `record`), and its cells are the depth, bounds,
  gap, precision and fixed bits of that theorem or run (the check `none` or `dead` of the plain
  explorer is the theorem its proof applies); a certificate of the default build is read from
  its type, with `bitString_binPrefix_Ω_U2` applied to it so that the fixed bits are bits of
  `Ω_U2`, one of `ChaitinDeep` (outside the default build) from its source text;
* that `docs/RESULTS.md` names every certificate, links every recorded run, and states the bits
  of every `binPrefix Ω_U2` theorem;
* that the lower bound of the best certificate of the default build (`Ω_U2_bounds_56`) is below
  the paper's final lower bound `paperLower` and its upper bound below the paper's
  `paperUpper`, as `docs/RESULTS.md` says;
* each recorded `u2-run R` (the depths from the names of the files): that the file is the
  output of its `# Command:` line (its gap and precision lines are those of the bounds, its call
  of `u2JobsFrom` that of the command's arguments with the defaults of `omega`'s command table,
  and it has no timing); that a theorem its `# Theorem:` line names in a file (`Ω_U2_bounds_run_40`
  in `ChaitinTest/U2/Cli.lean`) states its bounds on that call, read from the source; that the
  lower bound of each run in the table of `docs/RESULTS.md` is at least `paperLower`; for the
  deepest run that `README.md` states its bounds, precision and fixed bits (`Cli.fixedBits`, the
  first bits of `Ω_U2` by `bitString_binPrefix_Ω_U2_jobs`), and that those bits begin with those
  of `Ω_U2_pre_40`;
* the recorded `u2-table N`: no undecided length, Table 2 up to the bound of `halts_counts_61`,
  the rows of the exact counts above it and how they exceed Table 2's lower bounds, and the most
  `=` executions;
* the tables of `docs/HISTORY.md`, whose bounds are at archive tags: the gap, precision and
  fixed bits of each row, against the recorded run at its depth for a row without an upper
  bound, and the lower bound that the text calls `Ω^k_{U2}` against the recorded `u2-table`.

The versions of Lean and Mathlib that the docs name are checked in `Versions.lean`, and their
command lines of `omega` in `CommandLines.lean`.

Line breaks and indentation of the docs are ignored. The check reads the recorded files and does
not run `omega`. A changed certificate or recorded run without a docs update fails `lake test`,
and so does a docs edit that breaks a row (the library `ChaitinReadme` depends on `README.md`,
`docs/`, `Certificates/Deep/` and `ChaitinTest/U2/Cli.lean`).
-/

namespace Chaitin.U2.ReadmeTests

open Lean Meta Chaitin.DocText

/-- The value of a numeric literal `OfNat.ofNat _ n _`. -/
def litOf (e : Expr) : MetaM Nat := do
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => return n
  | _ => throwError "not a numeric literal: {e}"

/-- `lo` and `r` of `lo / 2 ^ r`. -/
def fracOf (e : Expr) : MetaM (Nat × Nat) := do
  match e.getAppFnArgs with
  | (``HDiv.hDiv, #[_, _, _, _, n, p]) =>
    match p.getAppFnArgs with
    | (``HPow.hPow, #[_, _, _, _, two, r]) =>
      unless (← litOf two) == 2 do throwError "not a power of 2: {p}"
      return (← litOf n, ← litOf r)
    | _ => throwError "not a power: {p}"
  | _ => throwError "not a quotient: {e}"

/-- The bits of a theorem `binPrefix Ω_U2 k = numeral k N`. -/
def bitsOf (thm : Name) : MetaM String := do
  let t := (← getConstInfo thm).type
  match t.getAppFnArgs with
  | (``Eq, #[_, _, rhs]) =>
    match rhs.getAppFnArgs with
    | (``numeral, #[k, n]) =>
      let k ← litOf k
      let n ← litOf n
      return String.ofList ((List.range k).reverse.map fun i =>
        if n / 2 ^ i % 2 == 1 then '1' else '0')
    | _ => throwError "{thm}: not a numeral"
  | _ => throwError "{thm}: not an equation"

/-! ### The certificates

The theorems `lo / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ hi / 2 ^ r` of the modules `Certificates.*` that this
module imports, read from their types, and those of `ChaitinDeep` (`Certificates/Deep/`), outside
the default build, read from their source text. -/

/-- A certificate: a theorem `lo / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ hi / 2 ^ r`. -/
structure Cert where
  /-- The theorem's name in `Chaitin.U2`. -/
  name : String
  /-- The depth. -/
  r : Nat
  /-- The lower bound, times `2 ^ r`. -/
  lo : Nat
  /-- The upper bound, times `2 ^ r`. -/
  hi : Nat
  /-- Checked by the kernel alone: no `native_decide` in its proof. -/
  kernel : Bool
  /-- The theorem its proof applies, such as `Ω_U2_bounds_plain`. -/
  proof : String
  /-- In the default build, not read from the source of `ChaitinDeep`. -/
  built : Bool

/-- `(r, lo, hi)` of a theorem `lo / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ hi / 2 ^ r`. -/
def boundsOf (thm : Name) : MetaM (Nat × Nat × Nat) := do
  let t := (← getConstInfo thm).type
  match t.getAppFnArgs with
  | (``And, #[l, u]) =>
    match l.getAppFnArgs, u.getAppFnArgs with
    | (``LE.le, #[_, _, a, _]), (``LE.le, #[_, _, _, b]) =>
      let (lo, r) ← fracOf a
      let (hi, r') ← fracOf b
      unless r == r' do throwError "{thm}: two depths"
      return (r, lo, hi)
    | _, _ => throwError "{thm}: not two inequalities"
  | _ => throwError "{thm}: not a conjunction"

/-- Whether the theorem `thm` is in a module of `Certificates`. -/
def inCertificates (thm : Name) : MetaM Bool := do
  let env ← getEnv
  let some i := env.getModuleIdxFor? thm | return false
  return (`Certificates).isPrefixOf (env.header.moduleNames[i.toNat]?.getD .anonymous)

/-- The theorems of the modules of `Certificates` whose type `p` accepts, sorted by name. -/
def certificateTheorems (p : Name → MetaM Bool) : MetaM (List Name) := do
  let mut out := #[]
  for (n, ci) in (← getEnv).constants.map₁.toList do
    if ci matches .thmInfo _ then
      if ← inCertificates n then
        if ← p n then out := out.push n
  return out.toList.mergeSort (·.toString ≤ ·.toString)

/-- Whether `x` succeeds. -/
def succeeds {α : Type} (x : MetaM α) : MetaM Bool := do
  try discard x; return true catch _ => return false

/-- `(r, lo, hi)` of the text of a statement `(lo : ℝ≥0∞) / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ hi / 2 ^ r`. -/
def boundsText (s : String) : Option (Nat × Nat × Nat) :=
  match words (((s.replace "(" " ").replace ")" " ").replace ": ℝ≥0∞" " ") with
  | [lo, "/", "2", "^", r, "≤", "Ω_U2", "∧", "Ω_U2", "≤", hi, "/", "2", "^", r'] =>
    if r == r' then
      match r.toNat?, lo.toNat?, hi.toNat? with
      | some r, some lo, some hi => some (r, lo, hi)
      | _, _, _ => none
    else none
  | _ => none

/-- The theorems of a Lean source text: name, statement and proof, each proof up to the next
blank line. -/
def sourceTheorems (src : String) : List (String × String × String) :=
  (src.splitOn "\ntheorem ").drop 1 |>.filterMap fun p => do
    let name ← (words p).head?
    let rest := (p.drop name.length).toString
    let st ← (rest.splitOn ":=").head?
    let pf ← (((rest.splitOn ":=").drop 1 |> ":=".intercalate).splitOn "\n\n").head?
    return (name, (st.trimAscii.toString.drop 1).toString.trimAscii.toString, pf)

/-- The certificates of `ChaitinDeep`, read from the source text of `Certificates/Deep/`. -/
def deepCerts : MetaM (List Cert) := do
  let mut out := #[]
  for f in ← filesIn "Certificates/Deep" do
    unless f.endsWith ".lean" do continue
    for (name, st, pf) in sourceTheorems (← readRel ("Certificates/Deep" / f)) do
      let some (r, lo, hi) := boundsText st
        | throwError "Certificates/Deep/{f}: {name} is not a bounds theorem: {st}"
      out := out.push { name, r, lo, hi, built := false, kernel := !has pf "native_decide",
                        proof := (words pf).headD "" }
  return out.toList

#guard (boundsText ":\n  (1 : ℝ≥0∞) / 2 ^ 4 ≤ Ω_U2 ∧ Ω_U2 ≤ 3 / 2 ^ 4").isNone
#guard boundsText "(1 : ℝ≥0∞) / 2 ^ 4 ≤ Ω_U2 ∧ Ω_U2 ≤ 3 / 2 ^ 4" == some (4, 1, 3)
#guard sourceTheorems "\ntheorem a :\n    s :=\n  p q\n\nend" == [("a", "s", "\n  p q")]

/-- The proof text of the theorem `thm`, from the source of its module (a module of the
library imported here, so that a change to the source rebuilds this module). -/
def proofText (thm : Name) : MetaM String := do
  let env ← getEnv
  let some i := env.getModuleIdxFor? thm | throwError "{thm}: no module"
  let some m := env.header.moduleNames[i.toNat]? | throwError "{thm}: no module"
  let file := ("/".intercalate (m.components.map (·.toString))) ++ ".lean"
  let some (_, _, pf) := (sourceTheorems (← readRel file)).find? (·.1 == thm.lastComponentAsString)
    | throwError "{file}: no theorem {thm}"
  return pf

/-- The certificates in the default build, after checking that `bitString_binPrefix_Ω_U2`
applies to each, so that its fixed bits are the first bits of `Ω_U2`. -/
def builtCerts : MetaM (List Cert) := do
  let thms ← certificateTheorems fun n => succeeds (boundsOf n)
  thms.mapM fun thm => do
    let (r, lo, hi) ← boundsOf thm
    let pf ← mkAppM ``bitString_binPrefix_Ω_U2 #[mkConst thm]
    let want ← mkEq (← mkAppM ``Cli.bitString #[← mkAppM ``binPrefix #[mkConst ``Ω_U2,
      ← mkAppM ``Cli.sharedBits #[toExpr r, toExpr lo, toExpr hi]]])
      (← mkAppM ``Cli.fixedBits #[toExpr r, toExpr lo, toExpr hi])
    unless ← isDefEq (← inferType pf) want do
      throwError "{thm}: bitString_binPrefix_Ω_U2 gives {← inferType pf}"
    let pf ← proofText thm
    return { name := thm.lastComponentAsString, r, lo, hi, built := true,
             kernel := !has pf "native_decide", proof := (words pf).headD "" }

/-- The cells of bounds, by column, with the precision and fixed bits as `omega` prints them
(`Chaitin.Cli.precision`, `Chaitin.Cli.sharedBits`). -/
def boundsCells (r lo hi : Nat) : List (String × String) :=
  [("depth", toString r), ("lower bound", s!"`{lo}/2^{r}`"), ("upper bound", s!"`{hi}/2^{r}`"),
   ("gap", toString (hi - lo)), ("precision", Cli.precision r lo hi),
   ("fixed bits", toString (Cli.sharedBits r lo hi))]

/-- The cells of `row` (under the header `h`) that differ from `want`. -/
def badCells (h row : List String) (want : List (String × String)) : List String :=
  want.filterMap fun (col, v) =>
    match cell h row col with
    | some c => if c == v then none else some s!"{col} {c}, not {v}"
    | none => none

/-! ### The recorded runs -/

/-- The lines of a recorded run after its header (the lines starting with `#`). -/
def outputLines (s : String) : List String :=
  (s.splitOn "\n").filter fun l => !l.startsWith "#"

/-- `(r, lo, hi)` of the bounds line `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r` of a recorded run. -/
def runBounds (file : String) : MetaM (Nat × Nat × Nat) := do
  let s ← readRel file
  let some l := (outputLines s).find? (has · " ≤ Ω_U2 ≤ ") | throwError "{file}: no bounds"
  match words l with
  | [lo, "/", p, "≤", "Ω_U2", "≤", hi, "/", p'] =>
    match (p.dropPrefix? "2^").bind (·.toString.toNat?), lo.toNat?, hi.toNat? with
    | some r, some lo, some hi => if p == p' then return (r, lo, hi) else
      throwError "{file}: two depths: {l}"
    | _, _, _ => throwError "{file}: not numbers: {l}"
  | _ => throwError "{file}: not a bounds line: {l}"

/-- The depths `R` of the recorded runs `docs/runs/u2-run-<R>.txt`. -/
def runDepths : MetaM (List Nat) := do
  return (← filesIn "docs/runs").filterMap fun f =>
    (strip f "u2-run-" ".txt").bind String.toNat?

/-! ### The tables of `docs/RESULTS.md`

Every row with bounds names its theorem (a column `certificate`) or its recorded run (a column
`record`), and its cells are those of that theorem or run. -/

/-- The problems of the tables of `docs/RESULTS.md` with bounds. -/
def checkTables (results : String) (certs : List Cert) : MetaM (Array String) := do
  let mut bad := #[]
  for (h, rows) in tables results do
    unless h.contains "lower bound" do continue
    for row in rows do
      let where_ := s!"docs/RESULTS.md: | {" | ".intercalate row} |"
      if let some c := cell h row "certificate" then
        let name := ((strip c "`" "`").getD c)
        let some t := certs.find? (·.name == name)
          | bad := bad.push s!"{where_}: no certificate {name}"; continue
        for e in badCells h row (boundsCells t.r t.lo t.hi) do bad := bad.push s!"{where_}: {e}"
        if let some ch := cell h row "check" then
          let want := if t.proof == "Ω_U2_bounds_plain_dead" then "dead"
            else if t.proof == "Ω_U2_bounds_plain" then "none" else s!"({t.proof})"
          unless ch == want do bad := bad.push s!"{where_}: check {ch}, but {name} is {want}"
      else if let some c := cell h row "record" then
        let some p := (c.splitOn "](").getLast?.bind (strip · "" ")")
          | bad := bad.push s!"{where_}: no link in {c}"; continue
        let (r, lo, hi) ← runBounds s!"docs/{p}"
        for e in badCells h row (boundsCells r lo hi) do bad := bad.push s!"{where_}: {e}"
        unless binValue paperLower.toList ≤ (lo : Rat) / 2 ^ r do
          bad := bad.push s!"{where_}: the lower bound is below the paper's (paperLower)"
      else bad := bad.push s!"{where_}: no certificate or record"
  for t in certs do
    unless has results s!"`{t.name}`" do bad := bad.push s!"docs/RESULTS.md: no `{t.name}`"
  for r in ← runDepths do
    unless has results s!"(runs/u2-run-{r}.txt)" do
      bad := bad.push s!"docs/RESULTS.md: no link to runs/u2-run-{r}.txt"
  return bad

/-- The settings of a recorded `u2-run`, from the arguments of its `# Command:` line with the
defaults of the command table (`Chaitin.U2.Cli.commands`): the depth, the call of `u2JobsFrom`
that it prints, and the arguments it was given after the depth. -/
def runSettings (file s : String) : MetaM (Nat × String × List String) := do
  let some l := (s.splitOn "\n").findSome? (·.dropPrefix? "# Command: lake exe omega u2-run ")
    | throwError "{file}: no command `lake exe omega u2-run`"
  let args := words ((l.toString.splitOn "  (").headD "")
  let some c := Chaitin.U2.Cli.commands.find? (·.names.contains "u2-run")
    | throwError "no command u2-run"
  let a ← match Chaitin.Cli.parseArgs c args with
    | .ok a => pure a
    | .error e => throwError "{file}: {e}"
  let [R, t, td, fuel, slices, cache, _] := a.vals.toList | throwError "{file}: {a.vals}"
  unless cache == "none" do throwError "{file}: a run from the cache {cache}"
  let share := if slices == "0" then toString Chaitin.U2.Run.autoShare else slices
  return (a.nat 0, s!"u2JobsFrom {fuel} (u2Thresh {R} {t}) (u2Thresh {R} {td}) {R} \
    (u2ChunkSplits {fuel} {R} {t} {td} {share}) 0", (args.drop 1).filter (!·.startsWith "-"))

/-- The theorem `X` and the file `F` of a phrase `X in F.lean` of the `# Theorem:` line of a
recorded run, if it has one. -/
def runTheorem (s : String) : Option (String × String) := do
  let l ← (s.splitOn "\n").find? (·.startsWith "# Theorem:")
  let ws := words l
  let i ← (List.range ws.length).find? fun i =>
    ws[i + 1]? == some "in" && (ws[i + 2]?.getD "").endsWith ".lean"
  return (← ws[i]?, ← ws[i + 2]?)

/-- Checks a recorded `u2-run r` against the docs, adding what is missing to `missing`. -/
def checkRun (r : Nat) (readme results : String) (missing : Array String) :
    MetaM (Array String) := do
  let file := s!"docs/runs/u2-run-{r}.txt"
  let s ← readRel file
  let (r', lo, hi) ← runBounds file
  let (rc, call, _) ← runSettings file s
  unless r' == r && rc == r do throwError "{file}: depth {r'}, command depth {rc}"
  let mut missing := missing
  let k := Cli.sharedBits r lo hi
  let bits := Cli.fixedBits r lo hi
  let inFile := [s!"\n  gap {hi - lo} / 2^{r}: ", "\n" ++ Cli.sharedLine r lo hi ++ "\n",
    s!"\n  by Ω_U2_bounds_jobs (in Chaitin.U2) on {call}, with Lean "]
  for t in inFile do
    unless has s t do missing := missing.push s!"{file} lacks: {t}"
  if has s " ms)" then missing := missing.push s!"{file} has a timing"
  if let some (thm, src) := runTheorem s then
    match (sourceTheorems (← readRel src)).find? (·.1 == thm) with
    | some (_, st, pf) =>
      unless boundsText st == some (r, lo, hi) do
        missing := missing.push s!"{src}: {thm} does not state the bounds of {file}"
      unless has (flat pf) s!"(t := {call})" do
        missing := missing.push s!"{src}: {thm} is not on the call of {file}: {call}"
    | none => missing := missing.push s!"{src}: no theorem {thm}, which {file} names"
  if r == (← runDepths).foldl max 0 then
    let pre40 ← bitsOf ``Ω_U2_pre_40
    unless pre40.isPrefixOf bits do
      missing := missing.push s!"{file}: bits not those of Ω_U2_pre_40"
    for t in [s!"`{lo}/2^{r} ≤ Ω_U2 ≤ {hi}/2^{r}`", s!"precision {Cli.precision r lo hi}",
        s!"the first {k} bits ({Cli.significantBits r lo hi} significant): `0.{bits}`",
        "`bitString_binPrefix_Ω_U2_jobs`"] do
      unless has readme t do missing := missing.push s!"README.md: {t}"
    let t := s!"The {k} bits fixed by the interval of `omega u2-run {r}`"
    unless has results t do missing := missing.push s!"docs/RESULTS.md: {t}"
  return missing

/-! ### The recorded `u2-table` -/

/-- The bound `n` of the first hypothesis `_ ≤ n` of the theorem `thm`, such as `61` of
`halts_counts_61 : ∀ {L}, L ≤ 61 → …`. -/
def leBound (thm : Name) : MetaM Nat := do
  forallTelescope (← getConstInfo thm).type fun xs _ => do
    for x in xs do
      if let (``LE.le, #[_, _, _, n]) := (← inferType x).getAppFnArgs then return ← litOf n
    throwError "{thm}: no hypothesis _ ≤ n"

/-- The depth `N` of the recorded `docs/runs/u2-table-<N>.txt`. -/
def tableDepth : MetaM Nat := do
  let ns := (← filesIn "docs/runs").filterMap fun f =>
    (strip f "u2-table-" ".txt").bind String.toNat?
  let [n] := ns | throwError "docs/runs: not one record of u2-table: {ns}"
  return n

/-- The rows `(bits, count, Table 2, unknown, Ω^k)` of the recorded `u2-table`. -/
def tableRows (file s : String) : MetaM (List (Nat × Nat × Nat × String × String)) := do
  (outputLines s).filterMapM fun l => do
    match words l with
    | [len, c, t, u, sum] =>
      let some len := len.toNat? | return none
      let (some c, some t) := (c.toNat?, t.toNat?) | throwError "{file}: {l}"
      return some (len, c, t, u, sum)
    | _ => return none

/-- Checks the recorded `u2-table` against the docs. -/
def checkTable (results : String) (missing : Array String) : MetaM (Array String) := do
  let n ← tableDepth
  let file := s!"docs/runs/u2-table-{n}.txt"
  let s ← readRel file
  let mut missing := missing
  unless has s s!"# Command: lake exe omega u2-table {n} " do
    missing := missing.push s!"{file}: not the output of u2-table {n}"
  let rows ← tableRows file s
  let paper ← leBound ``halts_counts_61
  for (len, c, t, u, _) in rows do
    unless u == "0" do missing := missing.push s!"{file}: undecided at {len}"
    if len ≤ paper then
      unless c == t do missing := missing.push s!"{file}: {len} bits differ from Table 2"
    else
      let rowS := s!"| {len} | {c} | {t} |"
      unless has results rowS do missing := missing.push s!"docs/RESULTS.md: {rowS}"
  unless rows.map (·.1) == (List.range n).map (· + 1) do
    missing := missing.push s!"{file}: not the lengths 1 to {n}"
  -- Above Table 2's exact counts, ours exceed its lower bounds by `d` up to `last`, then by more.
  let diffs := (rows.filter (·.1 > paper)).map fun (len, c, t, _) => (len, (c : Int) - t)
  let d := (diffs.head?.map (·.2)).getD 0
  let last := ((diffs.takeWhile (·.2 == d)).getLast?.map (·.1)).getD paper
  unless (diffs.dropWhile (·.2 == d)).all (·.2 > d) do
    missing := missing.push s!"{file}: a count beyond {last} bits exceeds Table 2 by at most {d}"
  for t in [s!"From {paper + 1} bits the paper gives lower bounds",
      s!"plus {d} at each of {paper + 1}–{last} bits, and larger from {last + 1} bits"] do
    unless has results t do missing := missing.push s!"docs/RESULTS.md: {t}"
  unless has s s!"\nevery count below {n + 1} bits is exact\n" do
    missing := missing.push s!"{file}: not every count is exact"
  unless has results s!"Every count up to {n} bits is exact" do
    missing := missing.push s!"docs/RESULTS.md: Every count up to {n} bits is exact"
  let pfx := "most `=` executions in a halting run: "
  let some l := (outputLines s).find? (·.startsWith pfx) | throwError "{file}: no `=` count"
  let e := ((l.drop pfx.length).takeWhile (· != ' ')).toString
  for t in [s!"executes `=` more than {e} times", s!"which executes `=` {e} times"] do
    unless has results t do missing := missing.push s!"docs/RESULTS.md: {t}"
  return missing

/-! ### The tables of `docs/HISTORY.md`

Their bounds are at archive tags, so only their own numbers are checked: the gap, precision and
fixed bits of each row with both bounds; the gap, precision and fixed bits of a row with only a
lower bound against the upper bound of the recorded run at its depth (they have "the same upper
bounds"); and the lower bound of the row at depth `k` against the partial sum of the recorded
`u2-table` where the text names `Ω^k_{U2}`. -/

/-- `(lo, r)` of a cell `` `lo/2^r` ``. -/
def fracCell (c : String) : Option (Nat × Nat) := do
  let [lo, r] := ((← strip c "`" "`").splitOn "/2^") | none
  return (← lo.toNat?, ← r.toNat?)

/-- The depth of a row: its column `depth` or `` `R` ``. -/
def depthCell (h row : List String) : Option Nat :=
  ((cell h row "depth").orElse fun _ => cell h row "`R`").bind String.toNat?

/-- The problems of the tables of `docs/HISTORY.md`. -/
def checkHistory (history : String) : MetaM (Array String) := do
  let n ← tableDepth
  let sums := (← tableRows "u2-table" (← readRel s!"docs/runs/u2-table-{n}.txt")).map
    fun (len, _, _, _, sum) => (len, sum)
  let named := (flat history).splitOn "`Ω^" |>.drop 1 |>.filterMap fun p =>
    (strip ((p.splitOn "`").headD "") "" "_{U2}").bind String.toNat?
  let mut bad := #[]
  let mut seen := #[]
  for (h, rows) in tables history do
    unless h.contains "lower bound" do continue
    for row in rows do
      let where_ := s!"docs/HISTORY.md: | {" | ".intercalate row} |"
      let some r := depthCell h row | bad := bad.push s!"{where_}: no depth"; continue
      let some (lo, r') := (cell h row "lower bound").bind fracCell
        | bad := bad.push s!"{where_}: no lower bound"; continue
      let hi ← match (cell h row "upper bound").bind fracCell with
        | some (hi, _) => pure hi
        | none => do let (_, _, hi) ← runBounds s!"docs/runs/u2-run-{r}.txt"; pure hi
      unless r' == r do bad := bad.push s!"{where_}: depth {r}, bounds at {r'}"
      for e in badCells h row (boundsCells r lo hi) do bad := bad.push s!"{where_}: {e}"
      if named.contains r then
        seen := seen.push r
        unless sums.lookup r == some ("0." ++ Cli.binString lo (2 ^ r) r) do
          bad := bad.push s!"{where_}: the lower bound is not Ω^{r}_U2 of the recorded u2-table"
  for k in named do
    unless seen.contains k do bad := bad.push s!"docs/HISTORY.md: no row at depth {k} for Ω^{k}"
  return bad

/-- The best certificate of the default build: the one with the smallest gap. -/
def bestCert (certs : List Cert) : MetaM Cert := do
  let better (c b : Cert) := (c.hi - c.lo) * 2 ^ b.r < (b.hi - b.lo) * 2 ^ c.r
  let some c := (certs.filter (·.built)).foldl
      (fun b c => some (match b with | some b => if better c b then c else b | none => c)) none
    | throwError "no certificate"
  return c

/-- Fails unless the docs state every expected string. -/
def check : MetaM Unit := do
  let readme := flat (← readRel "README.md")
  let resultsMd ← readRel "docs/RESULTS.md"
  let results := flat resultsMd
  let certs := (← builtCerts) ++ (← deepCerts)
  let mut missing ← checkTables resultsMd certs
  missing := missing ++ (← checkHistory (← readRel "docs/HISTORY.md"))
  for thm in ← certificateTheorems fun n => succeeds (bitsOf n) do
    let s := "`" ++ (← bitsOf thm) ++ "`"
    unless has results s do missing := missing.push s!"{thm}: {s}"
  let best ← bestCert certs
  let (r, lo, hi) := (best.r, best.lo, best.hi)
  let t := s!"`{best.name}` has precision {Cli.precision r lo hi} and fixes \
    {Cli.sharedBits r lo hi} bits ({Cli.significantBits r lo hi} significant)"
  unless has readme t do missing := missing.push s!"README.md: {t}"
  unless (lo : Rat) / 2 ^ r < binValue paperLower.toList ∧
      (hi : Rat) / 2 ^ r ≤ binValue paperUpper.toList do
    missing := missing.push s!"{best.name}: not lo < paperLower and hi ≤ paperUpper"
  for r in ← runDepths do
    missing ← checkRun r readme results missing
  missing ← checkTable results missing
  unless missing.isEmpty do
    throwError "the docs do not state:\n{"\n".intercalate missing.toList}"

#eval check

end Chaitin.U2.ReadmeTests
