import Certificates
import Chaitin.Cli
import Chaitin.U2.FixedBits
import Main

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
* the recorded `u2-run 40`, which CI reruns and compares: its command and bounds, with no timing;
* that the docs name no other Lean or Mathlib version than `lean-toolchain` and `lakefile.toml`;
* that every command line of `omega` in the docs and in the comments of `Chaitin/` fits the
  command table of `Main.lean`.

Line breaks and indentation of the docs are ignored. The check reads the recorded files and does
not run `omega`. A changed certificate or recorded run without a docs update fails `lake test`,
and so does a docs edit that breaks a row (the library `ChaitinReadme` depends on `README.md` and
`docs/`). The certificates of `ChaitinDeep` are not checked: they are outside the default build.
-/

namespace Chaitin.U2.ReadmeTests

open Lean Meta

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

/-- The words of `s`, split at spaces and line breaks. -/
def words (s : String) : List String :=
  ((s.splitOn "\n").flatMap (·.splitOn " ")).filter (· ≠ "")

/-- `s` with its line breaks and runs of spaces replaced by single spaces. -/
def flat (s : String) : String := " ".intercalate (words s)

def has (s t : String) : Bool := (s.splitOn t).length > 1

/-- The file at `rel` from the repository root. -/
def readRel (rel : System.FilePath) : MetaM String := do
  IO.FS.readFile ((← Cli.repoRoot (← getFileName)) / rel)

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

/-! ### The versions of Lean and Mathlib

The docs name no other Lean or Mathlib version than those of `lean-toolchain` and of the `rev` of
Mathlib in `lakefile.toml`, which `lake update` bumps. The recorded runs in `docs/runs/` keep the
versions they were run with, and `docs/HISTORY.md` those of its tags, so they are not read here. -/

/-- The Lean version of `lean-toolchain` (`4.36.0` of `leanprover/lean4:v4.36.0`). -/
def toolchainVersion : MetaM String := do
  let s := (← readRel "lean-toolchain").trimAscii.toString
  let some v := (s.splitOn ":v")[1]? | throwError "lean-toolchain: {s}"
  return v

/-- The `rev` of the requirement `mathlib` in `lakefile.toml`. -/
def mathlibRev : MetaM String := do
  let toml ← readRel "lakefile.toml"
  let some req := (toml.splitOn "[[require]]").find? (has · "name = \"mathlib\"")
    | throwError "lakefile.toml: no mathlib"
  let some rest := (req.splitOn "rev = \"")[1]? | throwError "lakefile.toml: no rev for mathlib"
  return ((rest.splitOn "\"").headD "")

/-- `w` without the punctuation that may follow it in prose. -/
def trimWord (w : String) : String :=
  (w.toList.reverse.dropWhile (",.;:)`'\"".contains ·)).reverse |> String.ofList

/-- Whether `w` is a version number such as `4.36` or `4.36.0`. -/
def isVersion (w : String) : Bool :=
  w.length ≥ 3 && w.front.isDigit && w.contains '.' && w.all fun c => c.isDigit || c == '.'

/-- The versions that `s` gives Lean (`Lean 4.36`) and Mathlib (`Mathlib v4.36.0`). -/
def versionsIn (s : String) : List (String × String) :=
  let ws := words s
  (ws.zip (ws.drop 1)).filterMap fun (a, b) =>
    let b := trimWord b
    if a == "Lean" && isVersion b then some ("Lean", b)
    else if a == "Mathlib" && b.startsWith "v" && isVersion (b.drop 1).toString then
      some ("Mathlib", b)
    else none

/-- Fails if a doc names a Lean or Mathlib version other than the ones the build uses. -/
def checkVersions : MetaM Unit := do
  let lean ← toolchainVersion
  unless Lean.versionString == lean do
    throwError "lean-toolchain gives {lean}, but this is Lean {Lean.versionString}"
  let mathlib ← mathlibRev
  let short := ".".intercalate ((lean.splitOn ".").take 2)
  let mut bad := #[]
  for f in ["README.md", "docs/RESULTS.md", "docs/TRUST.md"] do
    for (what, v) in versionsIn (← readRel f) do
      let ok := if what == "Lean" then v == lean || v == short else v == mathlib
      unless ok do bad := bad.push s!"{f}: {what} {v}"
  unless bad.isEmpty do
    throwError "versions other than Lean {lean} and Mathlib {mathlib}:\n\
      {"\n".intercalate bad.toList}"

#eval checkVersions

#guard versionsIn "with Lean 4.35, and Mathlib v4.35.0." ==
  [("Lean", "4.35"), ("Mathlib", "v4.35.0")]
#guard versionsIn "the Lean 4 compiler" == []

/-! ### The command lines in the docs

Each command line of `omega` in `README.md`, `docs/` (but `docs/HISTORY.md`, whose commands are
those of its tags), the `# Command:` lines of the recorded runs and the comments and docstrings
of `Chaitin/` must fit the command table `omegaCommands` of `Main.lean`, from which `omega help`
prints the usage. A command line is a code span (or a line of a code block, without its `#`
comment) that starts with a command name, or has one after `omega`. Its arguments must be, in
order, those of the table: the parameter's name (bracketed, as `[t]` or `[t=R]`, only when it is
optional), a placeholder `<…>` or `{…}`, or a value (a number for a numeric parameter); an option
`--name value`, `--name=value` or `[--name …]` must be one of the command's. A `…` ends the
arguments checked. After `omega`, a command line with arguments gives every required one. -/

/-- The words of a command line, with each bracketed group `[--cache DIR]` as one word. -/
def argWords (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur : Option String := none
  for w in words s do
    match cur with
    | some c =>
      if w.endsWith "]" then
        out := out.push (c ++ " " ++ w)
        cur := none
      else cur := some (c ++ " " ++ w)
    | none =>
      if w.startsWith "[" && !w.endsWith "]" then cur := some w else out := out.push w
  if let some c := cur then out := out.push c
  return out.toList

/-- Whether `w` looks like a command name of `omega`: `u2-` and letters and dashes. -/
def isCommandWord (w : String) : Bool :=
  w.startsWith "u2-" && w.length > 3 && (w.drop 3).all fun c => c.isLower || c == '-'

/-- The problems of the command line `line`, or `none` when it is not a command line. -/
def checkLine (cmds : List Chaitin.Cli.Command) (line : String) : Option String := do
  let ws := argWords line
  let (name, args, full) ← match ws.findIdx? (fun w => w == "omega" || w.endsWith "/omega") with
    | some i => match ws.drop (i + 1) with
      | n :: as => if n == "help" then none else some (n, as, true)
      | [] => none
    | none => match ws with
      | n :: as =>
        if isCommandWord n || cmds.any (·.names.contains n) then some (n, as, false) else none
      | [] => none
  let some c := cmds.find? (·.names.contains name) | return s!"unknown command {name}"
  let bad (msg : String) := some s!"{msg} (usage: {c.synopsis})"
  let mut pos := 0
  let mut open_ := false
  let mut flagValue := false
  for a in args do
    if flagValue then
      flagValue := false
      continue
    if a == "…" || a == "..." then
      open_ := true
      break
    let bracketed := a.startsWith "[" && a.endsWith "]"
    let inner := if bracketed then ((a.drop 1).dropEnd 1).toString else a
    if inner.startsWith "--" then
      let key := ((inner.drop 2).takeWhile fun ch => ch != '=' && ch != ' ').toString
      unless c.flags.any (·.name == key) do return (bad s!"no option --{key}").get!
      -- `--name value`: the next word is the value.
      flagValue := !bracketed && !inner.contains '='
      continue
    let some p := c.params[pos]? | return (bad s!"too many arguments at {a}").get!
    pos := pos + 1
    if bracketed then
      let (nm, d) := match inner.splitOn "=" with
        | [nm] => (nm, none)
        | nm :: d => (nm, some ("=".intercalate d))
        | [] => ("", none)
      unless nm == p.name && p.dflt.isSome && (d.isNone || d == p.dflt) do
        return (bad s!"{a} is not the optional argument {p.show}").get!
    else
      let ok := inner == p.name || inner.startsWith "<" || inner.startsWith "{" ||
        match p.kind with
        | .nat => inner.toNat?.isSome
        | .str => true
      unless ok do return (bad s!"{a} is not a value of {p.name}").get!
  -- A command line after `omega` gives every required argument; a mention such as
  -- `u2-chunks-best R t td` may name only the ones that matter.
  if full && !open_ && !args.isEmpty then
    if let some p := (c.params.drop pos).find? (·.dflt.isNone) then
      return (bad s!"no argument {p.name}").get!
  none

/-- The code spans of a Markdown text, and the lines of its code blocks without `#` comments. -/
def mdSpans (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut prose : Array String := #[]
  let mut inBlock := false
  for l in s.splitOn "\n" do
    if l.trimAscii.toString.startsWith "```" then
      inBlock := !inBlock
      prose := prose.push ""
    else if inBlock then
      out := out.push ((l.splitOn "#").headD "")
    else prose := prose.push l
  let parts := ("\n".intercalate prose.toList).splitOn "`"
  for i in [0:parts.length] do
    if i % 2 == 1 then out := out.push parts[i]!
  return out.toList

/-- The texts of the comments of a Lean file, `/- … -/` and `-- …`. Approximate: it does not skip
strings, which is enough for the sources here. -/
def leanComments (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  let blocks := s.splitOn "/-"
  for b in blocks.drop 1 do
    out := out.push ((b.splitOn "-/").headD "")
  for l in s.splitOn "\n" do
    if let some c := (l.splitOn "-- ")[1]? then out := out.push c
  return out.toList

/-- The code spans of the comments of a Lean file. -/
def leanSpans (s : String) : List String :=
  (leanComments s).flatMap fun c =>
    let parts := c.splitOn "`"
    (List.range parts.length).filterMap fun i => if i % 2 == 1 then parts[i]? else none

/-- The `.lean` files under `dir` (relative to the repository root). -/
partial def leanFiles (root dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for e in ← (root / dir).readDir do
    let rel := dir / e.fileName
    if ← e.path.isDir then out := out ++ (← leanFiles root rel)
    else if e.fileName.endsWith ".lean" then out := out.push rel
  return out

/-- Fails unless every command line of the docs fits the command table. -/
def checkCommandLines : MetaM Unit := do
  let root ← Cli.repoRoot (← getFileName)
  let cmds := omegaCommands
  let mut srcs : Array (String × List String) := #[]
  for f in ["README.md", "docs/RESULTS.md", "docs/TRUST.md"] do
    srcs := srcs.push (f, mdSpans (← readRel f))
  for e in ← (root / "docs" / "runs").readDir do
    let s ← IO.FS.readFile e.path
    let ls := (s.splitOn "\n").filterMap fun l =>
      (l.dropPrefix? "# Command: ").map fun r => ((r.toString.splitOn "  (").headD "")
    srcs := srcs.push (s!"docs/runs/{e.fileName}", ls)
  for f in (← leanFiles root "Chaitin").qsort (·.toString < ·.toString) do
    srcs := srcs.push (f.toString, leanSpans (← IO.FS.readFile (root / f)))
  let mut bad := #[]
  let mut nLines : Nat := 0
  for (f, spans) in srcs do
    for sp in spans do
      if let some e := checkLine cmds sp then bad := bad.push s!"{f}: `{flat sp}`: {e}"
      if (checkLine cmds sp).isNone && (argWords sp).length > 1 then nLines := nLines + 1
  unless bad.isEmpty do
    throwError "command lines that do not fit the table of omega:\n{"\n".intercalate bad.toList}"
  unless nLines > 20 do throwError "only {nLines} command lines found"

#eval checkCommandLines

-- The check rejects lines that do not fit the table.
#guard (checkLine omegaCommands "u2-study-time R [target]").isSome
#guard (checkLine omegaCommands "omega u2-run 40 --threads 4").isSome
#guard (checkLine omegaCommands "lake exe omega u2-table N").isSome
#guard (checkLine omegaCommands "omega u2-chunks-best 72 72").isSome
#guard (checkLine omegaCommands "omega u2-nothing 4").isSome
#guard (checkLine omegaCommands "u2-run R [t] [td] [fuel] [slices] [--cache DIR] [--seconds S]")
  |>.isNone
#guard (checkLine omegaCommands "lake exe omega u2-chunks-best 72 72 0 .").isNone
#guard (checkLine omegaCommands "the explorer").isNone

end Chaitin.U2.ReadmeTests
