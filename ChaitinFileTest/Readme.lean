import Certificates
import Chaitin.Cli
import Chaitin.U2.FixedBits
import ChaitinFileTest.DocText

/-!
# The docs state the certified bounds and the recorded runs

Reads `README.md`, `docs/RESULTS.md`, `docs/HISTORY.md` and the recorded runs in `docs/runs/` (at
the repository root, `Chaitin.Cli.repoRoot`) while this module is built, and checks the numbers
the docs state:

* each certificate below as it is: the cells `| lo/2^r | hi/2^r | gap | precision | fixed bits |`
  of its row in `docs/RESULTS.md`, every number derived from the theorem's statement (read from
  its type, not recomputed), with `bitString_binPrefix_Ω_U2` applied to it so that the fixed bits
  are bits of `Ω_U2`, and the bits of the `binPrefix Ω_U2` theorems;
* that the lower bound of `Ω_U2_bounds_56` is below the paper's final lower bound `paperLower`
  and its upper bound below the paper's `paperUpper`, as `docs/RESULTS.md` says;
* each recorded `u2-run R`: that the file is the run's output (its precision line is the one the
  bounds give, with the default settings and no timing), that its lower bound is at least
  `paperLower`, that `docs/RESULTS.md` has its row, and
  for depth 72 that `README.md` states its bounds, precision and fixed bits (`Cli.fixedBits`, the
  first bits of `Ω_U2` by `bitString_binPrefix_Ω_U2_jobs`), and that those bits begin with those
  of `Ω_U2_pre_40`;
* the recorded `u2-table 75`: no undecided length, Table 2 up to 61 bits, the rows of the exact
  counts from 62 bits, and the most `=` executions;
* the recorded `u2-run 40`, which CI reruns and compares: its command and bounds, with no timing.

The versions of Lean and Mathlib that the docs name are checked in `Versions.lean`, and their
command lines of `omega` in `CommandLines.lean`.

Line breaks and indentation of the docs are ignored. The check reads the recorded files and does
not run `omega`. A changed certificate or recorded run without a docs update fails `lake test`,
and so does a docs edit that breaks a row (the library `ChaitinReadme` depends on `README.md` and
`docs/`). The certificates of `ChaitinDeep` are not checked: they are outside the default build.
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

/-- The cells `| lo/2^r | hi/2^r | gap | precision | fixed bits |` of bounds, with the precision
and fixed bits as `omega` prints them (`Chaitin.Cli.precision`, `Chaitin.Cli.sharedBits`). -/
def cells (r lo hi : Nat) : String :=
  s!"| `{lo}/2^{r}` | `{hi}/2^{r}` | {hi - lo} | {Cli.precision r lo hi} | \
    {Cli.sharedBits r lo hi} |"

/-- The cells of a certificate's table row, after checking that `bitString_binPrefix_Ω_U2`
applies to the certificate, so that its fixed bits are the first bits of `Ω_U2`. -/
def row (thm : Name) : MetaM String := do
  let (r, lo, hi) ← boundsOf thm
  let pf ← mkAppM ``bitString_binPrefix_Ω_U2 #[mkConst thm]
  let want ← mkEq (← mkAppM ``Cli.bitString #[← mkAppM ``binPrefix #[mkConst ``Ω_U2,
    ← mkAppM ``Cli.sharedBits #[toExpr r, toExpr lo, toExpr hi]]])
    (← mkAppM ``Cli.fixedBits #[toExpr r, toExpr lo, toExpr hi])
  unless ← isDefEq (← inferType pf) want do
    throwError "{thm}: bitString_binPrefix_Ω_U2 gives {← inferType pf}"
  return cells r lo hi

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

/-- The bits of a prefix theorem, as the docs write them. -/
def preBits (thm : Name) : MetaM String := return "`" ++ (← bitsOf thm) ++ "`"

def certificates : List Name :=
  [``Ω_U2_bounds_plain_20, ``Ω_U2_bounds_plain_28, ``Ω_U2_bounds_plain_36,
   ``Ω_U2_bounds_plain_28_dead, ``Ω_U2_bounds_28, ``Ω_U2_bounds_36, ``Ω_U2_bounds_44,
   ``Ω_U2_bounds_48, ``Ω_U2_bounds_52, ``Ω_U2_bounds_56]

def prefixes : List Name := [``Ω_U2_pre_20, ``Ω_U2_pre_40, ``Ω_U2_pre_44]

/-- The depths of the recorded runs `docs/runs/u2-run-<R>.txt`. -/
def runDepths : List Nat := [60, 64, 68, 72]

/-- The lines of a recorded run after its header (the lines starting with `#`). -/
def outputLines (s : String) : List String :=
  (s.splitOn "\n").filter fun l => !l.startsWith "#"

/-- Checks a recorded `u2-run r` against the docs, adding what is missing to `missing`. -/
def checkRun (r : Nat) (readme results : String) (missing : Array String) :
    MetaM (Array String) := do
  let file := s!"docs/runs/u2-run-{r}.txt"
  let s ← readRel file
  let some l := (outputLines s).find? (has · " ≤ Ω_U2 ≤ ") | throwError "{file}: no bounds"
  let (lo, hi) ← match words l with
    | [lo, "/", p, "≤", "Ω_U2", "≤", hi, "/", p'] =>
      unless p == s!"2^{r}" && p' == p do throwError "{file}: not depth {r}: {l}"
      match lo.toNat?, hi.toNat? with
      | some lo, some hi => pure (lo, hi)
      | _, _ => throwError "{file}: not numbers: {l}"
    | _ => throwError "{file}: not a bounds line: {l}"
  let mut missing := missing
  let k := Cli.sharedBits r lo hi
  let bits := Cli.fixedBits r lo hi
  let inFile := [s!"# Command: lake exe omega u2-run {r} --cache none ",
    s!"\n  gap {hi - lo} / 2^{r}: ", "\n" ++ Cli.sharedLine r lo hi ++ "\n",
    s!"\n  by Ω_U2_bounds_jobs (in Chaitin.U2) on u2JobsFrom 1000 (u2Thresh {r} {r}) \
      (u2Thresh {r} 0) {r} (u2ChunkSplits 1000 {r} {r} 0 32) 0, with Lean "]
  for t in inFile do
    unless has s t do missing := missing.push s!"{file} lacks: {t}"
  if has s " ms)" then missing := missing.push s!"{file} has a timing"
  unless binValue paperLower.toList ≤ (lo : Rat) / 2 ^ r do
    missing := missing.push s!"{file}: the lower bound is below the paper's (paperLower)"
  let rowS := s!"| {r} " ++ cells r lo hi
  unless has results rowS do missing := missing.push s!"docs/RESULTS.md: {rowS}"
  if r == 72 then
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

/-- Checks the recorded `u2-table 75` against the docs. -/
def checkTable (results history : String) (missing : Array String) : MetaM (Array String) := do
  let file := "docs/runs/u2-table-75.txt"
  let s ← readRel file
  let mut missing := missing
  unless has s "# Command: lake exe omega u2-table 75 " do
    missing := missing.push s!"{file}: not the output of u2-table 75"
  let mut lengths := 0
  for l in outputLines s do
    match words l with
    | [len, c, t, u, sum] =>
      let some len := len.toNat? | continue
      let (some c, some t) := (c.toNat?, t.toNat?) | throwError "{file}: {l}"
      lengths := lengths + 1
      unless u == "0" do missing := missing.push s!"{file}: undecided at {len}"
      if len ≤ 61 then
        unless c == t do missing := missing.push s!"{file}: {len} bits differ from Table 2"
      else
        let rowS := s!"| {len} | {c} | {t} |"
        unless has results rowS do missing := missing.push s!"docs/RESULTS.md: {rowS}"
        unless (if len ≤ 67 then c == t + 9 else c > t) do
          missing := missing.push s!"{file}: {len} bits are not as docs/RESULTS.md says"
      if len == 56 then
        let lo := 4521910968356973
        unless sum == "0." ++ Cli.binString lo (2 ^ 56) 56 && has history s!"`{lo}/2^56`" do
          missing := missing.push s!"docs/HISTORY.md: the depth-56 lower bound is not Ω^56"
    | _ => pure ()
  unless lengths == 75 do missing := missing.push s!"{file}: {lengths} lengths, not 75"
  unless has s "\nevery count below 76 bits is exact\n" do
    missing := missing.push s!"{file}: not every count is exact"
  unless has results "Every count up to 75 bits is exact" do
    missing := missing.push "docs/RESULTS.md: Every count up to 75 bits is exact"
  let pfx := "most `=` executions in a halting run: "
  let some l := (outputLines s).find? (·.startsWith pfx) | throwError "{file}: no `=` count"
  let n := ((l.drop pfx.length).takeWhile (· != ' ')).toString
  for t in [s!"executes `=` more than {n} times", s!"which executes `=` {n} times"] do
    unless has results t do missing := missing.push s!"docs/RESULTS.md: {t}"
  return missing

/-- Fails unless the docs state every expected string. -/
def check : MetaM Unit := do
  let readme := flat (← readRel "README.md")
  let results := flat (← readRel "docs/RESULTS.md")
  let history := flat (← readRel "docs/HISTORY.md")
  let mut missing := #[]
  for thm in certificates do
    let s ← row thm
    unless has results s do missing := missing.push s!"{thm}: {s}"
  for thm in prefixes do
    let s ← preBits thm
    unless has results s do missing := missing.push s!"{thm}: {s}"
  let (r, lo, hi) ← boundsOf ``Ω_U2_bounds_56
  let t := s!"`Ω_U2_bounds_56` has precision {Cli.precision r lo hi} and fixes \
    {Cli.sharedBits r lo hi} bits ({Cli.significantBits r lo hi} significant)"
  unless has readme t do missing := missing.push s!"README.md: {t}"
  unless (lo : Rat) / 2 ^ r < binValue paperLower.toList ∧
      (hi : Rat) / 2 ^ r ≤ binValue paperUpper.toList do
    missing := missing.push "Ω_U2_bounds_56: not lo < paperLower and hi ≤ paperUpper"
  for r in runDepths do
    missing ← checkRun r readme results missing
  missing ← checkTable results history missing
  unless missing.isEmpty do
    throwError "the docs do not state:\n{"\n".intercalate missing.toList}"

/-- info: "| `4521910968408782/2^56` | `4521910968410092/2^56` | 1310 | 45.64 | 45 |" -/
#guard_msgs in
#eval row ``Ω_U2_bounds_56

#eval check

/-! ### The recorded `u2-run 40`, which CI reruns -/

/-- The record of `u2-run 40` is the output of the command, without a timing, and with its
bounds. CI reruns the command and compares its output with the record. -/
def checkRun40 : MetaM Unit := do
  let file := "docs/runs/u2-run-40.txt"
  let s ← readRel file
  for t in ["# Command: lake exe omega u2-run 40 --cache none ",
      "\n68998885623 / 2^40 ≤ Ω_U2 ≤ 68998885642 / 2^40\n",
      "\n  by Ω_U2_bounds_jobs (in Chaitin.U2) on u2JobsFrom 1000 (u2Thresh 40 40) \
        (u2Thresh 40 0) 40 (u2ChunkSplits 1000 40 40 0 32) 0, with Lean "] do
    unless has s t do throwError "{file} lacks: {t}"
  if has s " ms)" then throwError "{file} has a timing"

#eval checkRun40

end Chaitin.U2.ReadmeTests
