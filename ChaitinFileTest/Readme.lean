import Certificates
import Chaitin.Cli
import Chaitin.U2.Cli
import Chaitin.U2.FixedBits
import ChaitinFileTest.DocText

/-!
# The docs state the certified bounds and the recorded runs

Reads `README.md`, `docs/RESULTS.md`, `docs/HISTORY.md` and the recorded runs in `docs/runs/` (at
the repository root, `Chaitin.Cli.repoRoot`) while this module is built, and checks the numbers
the docs state against the theorems and the recorded runs. No number of the docs is written here:
each is derived from a theorem's statement (read from its type, not recomputed), from a recorded
run, or from the source text of a theorem outside the default build. So when a certificate or a
recorded run changes, updating the docs is enough.

* The tables of `docs/RESULTS.md` with bounds: each row names its theorem (a column
  `certificate`) or its recorded run (a column `record`), and its cells are the depth, bounds,
  gap, precision and fixed bits of that theorem or run. The check `none` or `dead` of the plain
  explorer is the theorem its proof applies, and the plain certificates are checked by the
  kernel alone, the others by `native_decide`. A certificate of the default build is read from
  its type, with `bitString_binPrefix_Ω_U2` applied to it so that the fixed bits are bits of
  `Ω_U2`; one of `ChaitinDeep` (outside the default build) from its source text. The table of
  exact counts is the recorded `u2-table` above the range of `halts_counts_61`.
* The certificates, prefix theorems and recorded runs are found, not listed: every theorem of
  `Certificates` with bounds, every `binPrefix Ω_U2` theorem, every `docs/runs/u2-run-<R>.txt`.
  `docs/RESULTS.md` names each certificate, states the bits of each prefix theorem and links each
  run; a docstring of a certificate that states its fixed bits states the right ones.
* Each recorded `u2-run R` is the output of its `# Command:` line: its gap and precision lines are
  those of its bounds, its call of `u2JobsFrom` that of the command's arguments with the defaults
  of `omega`'s command table, and it has no timing. A theorem that its `# Theorem:` line names in
  a file (`Ω_U2_bounds_run_40` in `Certificates/Run40.lean`) states its bounds on that call, read
  from the source.
* The recorded `u2-table N` has no undecided length, Table 2's counts up to the bound of
  `halts_counts_61`, and the lengths 1 to `N`.
* The paragraphs of `README.md` and `docs/RESULTS.md` that state results: each is found by what
  it names (a theorem, a recorded run, a bit string), and the numbers of its prose (`numbersIn`:
  not its code spans) are, in order, the ones derived for it. So a paragraph may be reworded
  freely as long as it keeps its numbers in their order.
* Every code span of `README.md` and `docs/RESULTS.md` that states bounds
  `lo/2^r ≤ Ω_U2 ≤ hi/2^r` states those of a certificate or a recorded run, and every bit string
  (`0.0001…`, or eight bits or more) is the bits of a prefix theorem, the paper's claimed bits,
  or the fixed bits of a certificate or run.
* The tables of `docs/HISTORY.md`, whose bounds are at archive tags: the gap, precision and fixed
  bits of each row, against the recorded run at its depth for a row without an upper bound, and
  the lower bound that the text calls `Ω^k_{U2}` against the recorded `u2-table`.

The versions of Lean and Mathlib that the docs name are checked in `Versions.lean`, and their
command lines of `omega` in `CommandLines.lean`.

Line breaks and indentation of the docs are ignored. The check reads the recorded files and does
not run `omega`. A changed certificate or recorded run without a docs update fails `lake test`,
and so does a docs edit that breaks a row or a stated number (the library `ChaitinReadme` depends
on `README.md`, `docs/` and `Certificates/Deep/`, and imports `Certificates`).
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

/-- The bound `n` of the first hypothesis `_ ≤ n` of the theorem `thm`, such as `61` of
`halts_counts_61 : ∀ {L}, L ≤ 61 → …`. -/
def leBound (thm : Name) : MetaM Nat := do
  forallTelescope (← getConstInfo thm).type fun xs _ => do
    for x in xs do
      if let (``LE.le, #[_, _, _, n]) := (← inferType x).getAppFnArgs then return ← litOf n
    throwError "{thm}: no hypothesis _ ≤ n"

/-- `n` of a theorem `List.map f (List.range n) = l`, such as `halts_table2_counts`. -/
def rangeOf (thm : Name) : MetaM Nat := do
  let (``Eq, #[_, lhs, _]) := (← getConstInfo thm).type.getAppFnArgs
    | throwError "{thm}: not an equation"
  let (``List.map, #[_, _, _, l]) := lhs.getAppFnArgs | throwError "{thm}: not a map"
  let (``List.range, #[n]) := l.getAppFnArgs | throwError "{thm}: not over a range"
  litOf n

/-! ### Theorems in source text -/

/-- A theorem of a Lean source text. -/
structure SrcThm where
  /-- Its name. -/
  name : String
  /-- Its statement, after the colon. -/
  st : String
  /-- Its proof, up to the next blank line. -/
  pf : String
  /-- Its docstring, or `""`. -/
  doc : String
deriving BEq, Repr

/-- The theorems of a Lean source text. -/
def sourceTheorems (src : String) : List SrcThm :=
  let parts := src.splitOn "\ntheorem "
  (parts.zip (parts.drop 1)).filterMap fun (before, p) => do
    let name ← (words p).head?
    let rest := (p.drop name.length).toString
    let st ← (rest.splitOn ":=").head?
    let pf ← (((rest.splitOn ":=").drop 1 |> ":=".intercalate).splitOn "\n\n").head?
    let b := before.trimAscii.toString
    let doc := if b.endsWith "-/" then
        (((b.splitOn "/--").getLast?.getD "").dropEnd 2).toString.trimAscii.toString
      else ""
    return { name, st := (st.trimAscii.toString.drop 1).toString.trimAscii.toString, pf, doc }

#guard sourceTheorems "x\n/-- d -/\ntheorem a :\n    s :=\n  p q\n\nend" ==
  [{ name := "a", st := "s", pf := "\n  p q", doc := "d" }]

/-- The theorem `name` of the source text of the file `file`. -/
def sourceTheorem (file name : String) : MetaM SrcThm := do
  let some t := (sourceTheorems (← readRel file)).find? (·.name == name)
    | throwError "{file}: no theorem {name}"
  return t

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

#guard (boundsText ":\n  (1 : ℝ≥0∞) / 2 ^ 4 ≤ Ω_U2 ∧ Ω_U2 ≤ 3 / 2 ^ 4").isNone
#guard boundsText "(1 : ℝ≥0∞) / 2 ^ 4 ≤ Ω_U2 ∧ Ω_U2 ≤ 3 / 2 ^ 4" == some (4, 1, 3)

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
  /-- Its docstring. -/
  doc : String
  /-- In the default build, not read from the source of `ChaitinDeep`. -/
  built : Bool

/-- The fixed bits of a certificate, as `omega` prints them. -/
def Cert.k (c : Cert) : Nat := Chaitin.sharedBits c.r c.lo c.hi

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

/-- The module of the theorem `thm`, if it is imported. -/
def moduleOf (thm : Name) : MetaM (Option Name) := do
  let env ← getEnv
  return (env.getModuleIdxFor? thm).bind fun i => env.header.moduleNames[i.toNat]?

/-- The theorems of the modules of `Certificates` that `p` accepts, sorted by name. -/
def certificateTheorems (p : Name → MetaM Bool) : MetaM (List Name) := do
  let mut out := #[]
  for (n, ci) in (← getEnv).constants.map₁.toList do
    if ci matches .thmInfo _ then
      if (← moduleOf n).any (`Certificates).isPrefixOf then
        if ← p n then out := out.push n
  return out.toList.mergeSort (·.toString ≤ ·.toString)

/-- Whether `x` succeeds. -/
def succeeds {α : Type} (x : MetaM α) : MetaM Bool := do
  try discard x; return true catch _ => return false

/-- The theorem `thm` of the default build in the source text of its module (a module imported
here, so that a change to the source rebuilds this module). -/
def builtSource (thm : Name) : MetaM SrcThm := do
  let some m ← moduleOf thm | throwError "{thm}: no module"
  sourceTheorem (("/".intercalate (m.components.map (·.toString))) ++ ".lean")
    thm.lastComponentAsString

/-- The certificates in the default build, after checking that `bitString_binPrefix_Ω_U2`
applies to each, so that its fixed bits are the first bits of `Ω_U2`. -/
def builtCerts : MetaM (List Cert) := do
  let thms ← certificateTheorems fun n => succeeds (boundsOf n)
  thms.mapM fun thm => do
    let (r, lo, hi) ← boundsOf thm
    let pf ← mkAppM ``bitString_binPrefix_Ω_U2 #[mkConst thm]
    let want ← mkEq (← mkAppM ``Chaitin.bitString #[← mkAppM ``binPrefix #[mkConst ``Ω_U2,
      ← mkAppM ``Chaitin.sharedBits #[toExpr r, toExpr lo, toExpr hi]]])
      (← mkAppM ``Chaitin.fixedBits #[toExpr r, toExpr lo, toExpr hi])
    unless ← isDefEq (← inferType pf) want do
      throwError "{thm}: bitString_binPrefix_Ω_U2 gives {← inferType pf}"
    let t ← builtSource thm
    return { name := thm.lastComponentAsString, r, lo, hi, built := true, doc := t.doc,
             kernel := !has t.pf "native_decide", proof := (words t.pf).headD "" }

/-- The certificates of `ChaitinDeep`, read from the source text of `Certificates/Deep/`. -/
def deepCerts : MetaM (List Cert) := do
  let mut out := #[]
  for f in ← filesIn "Certificates/Deep" do
    unless f.endsWith ".lean" do continue
    for t in sourceTheorems (← readRel ("Certificates/Deep" / f)) do
      let some (r, lo, hi) := boundsText t.st
        | throwError "Certificates/Deep/{f}: {t.name} is not a bounds theorem: {t.st}"
      out := out.push { name := t.name, r, lo, hi, built := false, doc := t.doc,
                        kernel := !has t.pf "native_decide", proof := (words t.pf).headD "" }
  return out.toList

/-- The one of `cs` that `better` prefers to every other. -/
def bestOf (what : String) (cs : List Cert) (better : Cert → Cert → Bool) : MetaM Cert := do
  let some c := cs.foldl (fun b c => some (match b with
      | some b => if better c b then c else b
      | none => c)) none
    | throwError "no certificate: {what}"
  return c

/-- Whether `c` has the smaller gap. -/
def narrower (c b : Cert) : Bool := (c.hi - c.lo) * 2 ^ b.r < (b.hi - b.lo) * 2 ^ c.r

/-- The cells of bounds, by column, with the precision and fixed bits as `omega` prints them
(`Chaitin.Cli.precision`, `Chaitin.sharedBits`). -/
def boundsCells (r lo hi : Nat) : List (String × String) :=
  [("depth", toString r), ("lower bound", s!"`{lo}/2^{r}`"), ("upper bound", s!"`{hi}/2^{r}`"),
   ("gap", toString (hi - lo)), ("precision", Cli.precision r lo hi),
   ("fixed bits", toString (Chaitin.sharedBits r lo hi))]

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

/-- A recorded `u2-run`. -/
structure RunRec where
  /-- The depth. -/
  r : Nat
  /-- The lower bound, times `2 ^ r`. -/
  lo : Nat
  /-- The upper bound, times `2 ^ r`. -/
  hi : Nat
  /-- The fuel, as the command gives it or by default. -/
  fuel : String
  /-- Run with the default settings of `omega`'s command table. -/
  dflt : Bool
  /-- CI reruns it (a header line `# CI …`). -/
  ci : Bool

/-- The fixed bits of a run. -/
def RunRec.k (x : RunRec) : Nat := Chaitin.sharedBits x.r x.lo x.hi

/-- The depths `R` of the recorded runs `docs/runs/u2-run-<R>.txt`. -/
def runDepths : MetaM (List Nat) := do
  return (← filesIn "docs/runs").filterMap fun f =>
    (strip f "u2-run-" ".txt").bind String.toNat?

/-- The theorem `X` and the file `F` of a phrase `X in F.lean` of the `# Theorem:` line of a
recorded run, if it has one. -/
def runTheorem (s : String) : Option (String × String) := do
  let l ← (s.splitOn "\n").find? (·.startsWith "# Theorem:")
  let ws := words l
  let i ← (List.range ws.length).find? fun i =>
    ws[i + 1]? == some "in" && (ws[i + 2]?.getD "").endsWith ".lean"
  return (← ws[i]?, ← ws[i + 2]?)

/-- Reads the recorded `u2-run r` and checks it against its command and the theorem it names.
Its settings come from the arguments of its `# Command:` line with the defaults of the command
table (`Chaitin.U2.Cli.commands`), which give the call of `u2JobsFrom` it prints. -/
def readRun (r : Nat) (bad : Array String) : MetaM (RunRec × Array String) := do
  let file := s!"docs/runs/u2-run-{r}.txt"
  let s ← readRel file
  let (r', lo, hi) ← runBounds file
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
  unless r' == r && R == toString r do throwError "{file}: depth {r'}, command depth {R}"
  let share := if slices == "0" then toString Chaitin.U2.Run.autoShare else slices
  let call := s!"u2JobsFrom {fuel} (u2Thresh {R} {t}) (u2Thresh {R} {td}) {R} \
    (u2ChunkSplits {fuel} {R} {t} {td} {share}) 0"
  let mut bad := bad
  for t in [s!"\n  gap {hi - lo} / 2^{r}: ", "\n" ++ Cli.sharedLine r lo hi ++ "\n",
      s!"\n  by Ω_U2_bounds_jobs (in Chaitin.U2) on {call}, with Lean "] do
    unless has s t do bad := bad.push s!"{file} lacks: {t}"
  if has s " ms)" then bad := bad.push s!"{file} has a timing"
  if let some (thm, src) := runTheorem s then
    let t ← sourceTheorem src thm
    unless boundsText t.st == some (r, lo, hi) do
      bad := bad.push s!"{src}: {thm} does not state the bounds of {file}"
    unless has (flat t.pf) s!"(t := {call})" do
      bad := bad.push s!"{src}: {thm} is not on the call of {file}: {call}"
  let dflt := match Chaitin.Cli.parseArgs c [R] with
    | .ok d => d.vals.toList.take 5 == a.vals.toList.take 5
    | .error _ => false
  let ci := (s.splitOn "\n").any (·.startsWith "# CI ")
  let x : RunRec := { r, lo, hi, fuel, dflt, ci }
  return (x, bad)

/-! ### The recorded `u2-table` -/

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

/-! ### The tables of `docs/RESULTS.md` -/

/-- The problems of the tables of `docs/RESULTS.md` with bounds, and the certificates and runs
of their rows. -/
def checkTables (results : String) (certs : List Cert) (runs : List RunRec) :
    MetaM (Array String × List Cert × List RunRec) := do
  let mut bad := #[]
  let mut inCerts := #[]
  let mut inRuns := #[]
  for (h, rows) in tables results do
    unless h.contains "lower bound" do continue
    for row in rows do
      let where_ := s!"docs/RESULTS.md: | {" | ".intercalate row} |"
      if let some c := cell h row "certificate" then
        let name := ((strip c "`" "`").getD c)
        let some t := certs.find? (·.name == name)
          | bad := bad.push s!"{where_}: no certificate {name}"; continue
        inCerts := inCerts.push t
        for e in badCells h row (boundsCells t.r t.lo t.hi) do bad := bad.push s!"{where_}: {e}"
        -- The plain explorer's table has a column `check`; its certificates are checked by the
        -- kernel, the others by `native_decide`.
        let check := cell h row "check"
        if let some ch := check then
          let want := if t.proof == "Ω_U2_bounds_plain_dead" then "dead"
            else if t.proof == "Ω_U2_bounds_plain" then "none" else s!"({t.proof})"
          unless ch == want do bad := bad.push s!"{where_}: check {ch}, but {name} is {want}"
        unless t.kernel == check.isSome do
          bad := bad.push s!"{where_}: {name} is{if t.kernel then "" else " not"} \
            checked by the kernel alone"
      else if let some c := cell h row "record" then
        let some p := (c.splitOn "](").getLast?.bind (strip · "" ")")
          | bad := bad.push s!"{where_}: no link in {c}"; continue
        let some x := runs.find? fun x => p == s!"runs/u2-run-{x.r}.txt"
          | bad := bad.push s!"{where_}: no recorded run {p}"; continue
        inRuns := inRuns.push x
        for e in badCells h row (boundsCells x.r x.lo x.hi) do bad := bad.push s!"{where_}: {e}"
        unless binValue paperLower.toList ≤ (x.lo : Rat) / 2 ^ x.r do
          bad := bad.push s!"{where_}: the lower bound is below the paper's (paperLower)"
      else bad := bad.push s!"{where_}: no certificate or record"
  let flatResults := flat results
  for t in certs do
    unless has flatResults s!"`{t.name}`" do bad := bad.push s!"docs/RESULTS.md: no `{t.name}`"
  for x in runs do
    unless has flatResults s!"(runs/u2-run-{x.r}.txt)" do
      bad := bad.push s!"docs/RESULTS.md: no link to runs/u2-run-{x.r}.txt"
  return (bad, inCerts.toList, inRuns.toList)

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

/-- The problems of the tables of `docs/HISTORY.md`, and the depths `k` of its `Ω^k_{U2}`. -/
def checkHistory (history : String) (sums : List (Nat × String)) :
    MetaM (Array String × List Nat) := do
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
        unless sums.lookup r == some ("0." ++ Chaitin.binString lo (2 ^ r) r) do
          bad := bad.push s!"{where_}: the lower bound is not Ω^{r}_U2 of the recorded u2-table"
  for k in named do
    unless seen.contains k do bad := bad.push s!"docs/HISTORY.md: no row at depth {k} for Ω^{k}"
  return (bad, named)

/-! ### Code spans -/

/-- The problems of the code spans of `blocks` that state bounds or bits: bounds must be among
`known`, bits among `bits`. -/
def checkSpans (file : String) (blocks : List String) (known : List (Nat × Nat × Nat))
    (bits : List String) : List String :=
  blocks.flatMap fun b => (codeSpans b).filterMap fun sp =>
    let t := sp.replace " " ""
    match t.splitOn "≤Ω_U2≤" with
    | [a, c] =>
      match fracCell s!"`{a}`", fracCell s!"`{c}`" with
      | some (lo, r), some (hi, r') =>
        if r == r' && known.contains (r, lo, hi) then none
        else some s!"{file}: `{sp}` is not the bounds of a certificate or recorded run"
      | _, _ => none
    | _ =>
      let d := ((t.dropPrefix? "0.").map (·.toString)).getD t
      let isBits := d.all (fun c => c == '0' || c == '1') &&
        (d.length ≥ 8 || (t.startsWith "0." && d.length ≥ 1))
      if isBits && !bits.contains d then
        some s!"{file}: `{sp}` is not the bits of a prefix theorem, the paper or bounds"
      else none

/-! ### The paragraphs that state results -/

/-- The problem of the paragraph of `blocks` with all of `anchors`, if its numbers are not
`want`. -/
def claim (file : String) (blocks : List String) (anchors : List String) (want : List String) :
    Option String :=
  match blockWith file blocks anchors with
  | .error e => some e
  | .ok b =>
    let got := numbersIn b
    if got == want then none else
      let which := if anchors.isEmpty then "before the table" else s!"with {anchors}"
      some s!"{file}: the paragraph {which} states {got}, not {want}: {b}"

/-- The length of the common prefix of `a` and `b`. -/
def commonPrefix (a b : List Char) : Nat :=
  ((a.zip b).takeWhile fun (x, y) => x == y).length

/-- Fails unless the docs state every number that the theorems and recorded runs give. -/
def check : MetaM Unit := do
  let readmeMd ← readRel "README.md"
  let resultsMd ← readRel "docs/RESULTS.md"
  let historyMd ← readRel "docs/HISTORY.md"
  let readme := textBlocks readmeMd
  let results := textBlocks resultsMd
  let mut bad : Array String := #[]
  -- The recorded runs and `u2-table`.
  let mut found : Array RunRec := #[]
  for r in ← runDepths do
    let (x, b) ← readRun r bad
    found := found.push x
    bad := b
  let runs := found.toList
  let n ← tableDepth
  let tableFile := s!"docs/runs/u2-table-{n}.txt"
  let tableS ← readRel tableFile
  let rows ← tableRows tableFile tableS
  let paper61 ← leBound ``halts_counts_61
  unless has tableS s!"# Command: lake exe omega u2-table {n} " do
    bad := bad.push s!"{tableFile}: not the output of u2-table {n}"
  unless rows.map (·.1) == (List.range n).map (· + 1) do
    bad := bad.push s!"{tableFile}: not the lengths 1 to {n}"
  unless has tableS s!"\nevery count below {n + 1} bits is exact\n" do
    bad := bad.push s!"{tableFile}: not every count is exact"
  for (len, c, t, u, _) in rows do
    unless u == "0" do bad := bad.push s!"{tableFile}: undecided at {len}"
    if len ≤ paper61 && c != t then bad := bad.push s!"{tableFile}: {len} bits differ from Table 2"
  let eqsPfx := "most `=` executions in a halting run: "
  let some eqsLine := (outputLines tableS).find? (·.startsWith eqsPfx)
    | throwError "{tableFile}: no `=` count"
  let eqsRest := (eqsLine.drop eqsPfx.length).toString
  let eqs := (eqsRest.takeWhile (· != ' ')).toString
  let eqsProg := (((eqsRest.splitOn "(").getD 1 "").takeWhile (· != '%')).toString ++ "%"
  -- The certificates and prefix theorems.
  let certs := (← builtCerts) ++ (← deepCerts)
  let (b, tableCerts, tableRuns) ← checkTables resultsMd certs runs
  bad := bad ++ b
  let (b, omegas) ← checkHistory historyMd (rows.map fun (len, _, _, _, sum) => (len, sum))
  bad := bad ++ b
  let prefixes ← (← certificateTheorems fun n => succeeds (bitsOf n)).mapM fun p => do
    return (p, ← bitsOf p)
  for (p, s) in prefixes do
    unless has (flat resultsMd) s!"`{s}`" do bad := bad.push s!"docs/RESULTS.md: {p}: `{s}`"
  for c in certs do
    if has c.doc "`0." then
      let want := [c.r, c.k, Chaitin.significantBits c.r c.lo c.hi].map toString
      unless numbersIn c.doc == want && has c.doc s!"`0.{Chaitin.fixedBits c.r c.lo c.hi}`" do
        bad := bad.push s!"the docstring of {c.name} does not state its depth and fixed bits \
          {want}, `0.{Chaitin.fixedBits c.r c.lo c.hi}`: {c.doc}"
  let bitsOfPre (p : Name) : MetaM String := do
    let some (_, s) := prefixes.find? (·.1 == p) | throwError "no prefix theorem {p}"
    return s
  let pre27 ← bitsOfPre ``Ω_U2_pre_27
  let pre40 ← bitsOfPre ``Ω_U2_pre_40
  let pre44 ← bitsOfPre ``Ω_U2_pre_44
  -- The paper's claimed bits are those its two bounds share.
  let paperK := commonPrefix paperUpper.toList paperLower.toList
  let paperBits := String.ofList (paperUpper.toList.take paperK)
  unless pre40 == paperBits do bad := bad.push s!"Ω_U2_pre_40 is not the paper's {paperK} bits"
  let built := certs.filter (·.built)
  let best ← bestOf "built" built narrower
  let kernel ← bestOf "kernel" (certs.filter (·.kernel)) fun c b =>
    c.k > b.k || (c.k == b.k && narrower c b)
  let first40 ← bestOf "fixing the paper's bits" (tableCerts.filter (·.k ≥ paperK)) fun c b =>
    c.r < b.r
  unless has (← builtSource ``Ω_U2_pre_40).pf first40.name do
    bad := bad.push s!"Ω_U2_pre_40 is not from {first40.name}"
  for c in certs do
    unless (c.lo : Rat) / 2 ^ c.r < binValue paperLower.toList do
      bad := bad.push s!"{c.name} proves the paper's lower bound, which the docs say none does"
  unless (best.hi : Rat) / 2 ^ best.r ≤ binValue paperUpper.toList do
    bad := bad.push s!"{best.name}: not hi ≤ paperUpper"
  let some head := runs.foldl (fun (b : Option RunRec) (x : RunRec) => some (match b with
      | some b => if x.r > b.r then x else b
      | none => x)) none | throwError "no recorded run"
  let some ci := runs.find? (·.ci) | throwError "no recorded run that CI reruns"
  let tableRunDepths := tableRuns.map (·.r)
  let minRun := tableRunDepths.foldl min head.r
  for x in tableRuns do
    unless x.dflt do
      bad := bad.push s!"runs/u2-run-{x.r}.txt: not the default settings of the table"
  let headBits := Chaitin.fixedBits head.r head.lo head.hi
  unless (Chaitin.fixedBits ci.r ci.lo ci.hi).isPrefixOf paperBits do
    bad := bad.push s!"the bits of the run CI reruns are not the paper's"
  unless paperBits.isPrefixOf headBits do
    bad := bad.push s!"the bits of the deepest run do not begin with the paper's"
  let sig (r lo hi : Nat) := toString (Chaitin.significantBits r lo hi)
  let s (x : Nat) : String := toString x
  let zeros := (pre27.toList.takeWhile (· == '0')).length
  let counts ← rangeOf ``halts_table2_counts
  -- The count table: the exact counts above Table 2's, by `d` more than its lower bounds up to
  -- `last` bits, then by more.
  let above := rows.filter (·.1 > paper61)
  match (tables resultsMd).find? fun (h, _) => h.contains "exact" with
  | some (_, trows) =>
    unless trows == above.map fun (len, c, t, _) => [s len, s c, s t] do
      bad := bad.push s!"docs/RESULTS.md: the table of exact counts is not that of {tableFile} \
        above {paper61} bits"
  | none => bad := bad.push "docs/RESULTS.md: no table of exact counts"
  let diffs : List (Nat × Int) := above.map fun (len, c, t, _) => (len, (c : Int) - t)
  let d : Int := (diffs.head?.map (·.2)).getD 0
  let last := ((diffs.takeWhile (·.2 == d)).getLast?.map (·.1)).getD paper61
  unless (diffs.dropWhile (·.2 == d)).all (·.2 > d) do
    bad := bad.push s!"{tableFile}: a count beyond {last} bits exceeds Table 2 by at most {d}"
  let sums61 ← leBound ``paper_partial_sums
  let table2 := (← certificateTheorems fun n => pure (n.lastComponentAsString.startsWith
    "halts_table2_")).filterMap fun n =>
      ((n.lastComponentAsString.drop "halts_table2_".length).toString.toNat?)
  let claims : List (String × List String × List String × List String) := [
    ("README.md", readme,
      [s!"`{head.lo}/2^{head.r} ≤ Ω_U2 ≤ {head.hi}/2^{head.r}`", s!"`omega u2-run {head.r}`",
        s!"(docs/runs/u2-run-{head.r}.txt)", s!"`0.{headBits}`", "`bitString_binPrefix_Ω_U2_jobs`"],
      [Cli.precision head.r head.lo head.hi, s head.k, sig head.r head.lo head.hi, s paperK]),
    ("README.md", readme,
      [s!"`{best.name}`", "`Ω_U2_pre_44`", "`Ω_U2_pre_40`", s!"`{first40.name}`",
        s!"`{kernel.name}`"],
      [s (built.foldl (fun m c => max m c.r) 0), Cli.precision best.r best.lo best.hi, s best.k,
        sig best.r best.lo best.hi, s pre44.length, s pre40.length, s paperK,
        s ((certs.filter (·.kernel)).foldl (fun m c => max m c.r) 0), s kernel.k]),
    ("README.md", readme,
      ["`halts_counts_61`", s!"`omega u2-table {n}`", s!"(docs/runs/u2-table-{n}.txt)"],
      [s paper61, s n]),
    ("README.md", readme,
      ["`paper_upper_bound`", s!"`u2-table {paper61}`", s!"`u2-run {ci.r}`",
        s!"(docs/runs/u2-run-{ci.r}.txt)"],
      [s paper61, s pre40.length, s paperUpper.length, s paperLower.length, s ci.k]),
    ("docs/RESULTS.md", results, ["*Fixed bits*", "`Ω_U2_pre_27`"],
      [s zeros, s (u2!"%").length, s zeros]),
    ("docs/RESULTS.md", results, ["`haltsAt_iff`", "`halts_table2_counts`"],
      s (counts - 1) :: table2.map s),
    ("docs/RESULTS.md", results, ["`halts_counts_61`", "`u2Paper`"], ["1", s paper61]),
    ("docs/RESULTS.md", results, ["`paper_partial_sums`", "`countU2_halts`", "`Ω^k_{U2}`"],
      ["0", s sums61]),
    ("docs/RESULTS.md", results,
      ["`countU2_maxEqs`", s!"`omega u2-table {n}`", s!"(runs/u2-table-{n}.txt)", s!"`{eqsProg}`"],
      [s n, eqs, s longEqs, eqs]),
    ("docs/RESULTS.md", [(blockBefore resultsMd (·.contains "exact")).getD ""], [],
      [s n, s (paper61 + 1), toString d, s (paper61 + 1), s last, s (last + 1)]),
    ("docs/RESULTS.md", results, [s!"`{first40.name}`", "`Ω_U2_pre_40`"], [s pre40.length]),
    ("docs/RESULTS.md", results,
      [s!"`{paperBits}`", s!"`omega u2-run {head.r}`", s!"(runs/u2-run-{head.r}.txt)"],
      [s paperK, s paperUpper.length, s paperLower.length, s pre40.length, s head.k]),
    ("docs/RESULTS.md", results,
      ["`paperLower`", s!"`Ω^{paperUpper.length}_U2(ub)`", s!"`Ω^{paperLower.length}_U2(lb)`",
        s!"`{best.name}`", s!"`omega u2-run {minRun}`"], []),
    ("docs/RESULTS.md", [(blockBefore resultsMd (·.contains "record")).getD ""], [],
      [s minRun, s head.r, head.fuel, s head.r])] ++
    omegas.map fun k => ("docs/HISTORY.md", textBlocks historyMd,
      [s!"`Ω^{k}_\{U2}`", s!"(runs/u2-table-{n}.txt)", "`paper_partial_sums`"], [s k, s k])
  for (file, blocks, anchors, want) in claims do
    if let some e := claim file blocks anchors want then bad := bad.push e
  for k in omegas do
    unless k ≤ sums61 do bad := bad.push s!"docs/HISTORY.md: Ω^{k} is not a line of the paper"
  -- The code spans with bounds or bits.
  let known : List (Nat × Nat × Nat) :=
    certs.map (fun (c : Cert) => (c.r, c.lo, c.hi)) ++
      runs.map fun (x : RunRec) => (x.r, x.lo, x.hi)
  let bits : List String := paperBits :: prefixes.map (fun (_, b) => b) ++
    known.map fun (r, lo, hi) => Chaitin.fixedBits r lo hi
  bad := bad ++ (checkSpans "README.md" readme known bits).toArray ++
    (checkSpans "docs/RESULTS.md" results known bits).toArray
  unless bad.isEmpty do
    throwError "the docs do not state what the theorems and runs give:\n\
      {"\n".intercalate bad.toList}"

#eval check

/-! The paragraphs are read as `numbersIn` reads them. -/

#guard numbersIn "fixes the first 53 bits (50 significant): `0.0001`, by `u2-run 72`" ==
  ["53", "50"]
#guard numbersIn "precision 54.66**: plus 9 at each of 62–67 bits, see [`a`](runs/u2-run-72.txt)" ==
  ["54.66", "9", "62", "67"]
#guard numbersIn "Table 2 of the paper's §6 and Theorem 3, on U2 and Table 2's counts" == []

end Chaitin.U2.ReadmeTests
