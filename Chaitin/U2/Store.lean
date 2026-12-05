module

public import Chaitin.U2.Run
meta import Lean.Elab.Command
meta import Chaitin.Cli

/-!
The fact store: an untrusted directory of facts about U2, shared by processes and kept across
depths and across changes to the deciders.

A fact (`Fact`) says that the halting mass of the programs of one part of a fixed partition of the
program space (a cell, named by an opaque key, or the top part, `topKey`) lies in `[lo, hi] / 2^exp`,
with its provenance: the settings that produced it (depth `R`, thresholds `t` and `td`, fuel), the
code key of the producing binary (`code`), and the host, process and wall time. Such a statement is
about U2 alone, so it stays true whichever decider, depth or version produced it, as long as the
producer was sound. Nothing read from the store is trusted: a proved run recomputes what it uses.

**The directory.** The store is the directory `<root>/<semanticsKey>` (by default under
`defaultStore`). Its name depends only on what the facts mean: the sources of `Chaitin/U2/Syntax.lean`
and `Chaitin/U2/Machine.lean` (the parser, the machine and `Halts`) and the Lean version
(`semanticsKeyOf`), hashed when this module is built. The deciders, the explorers and the run are not
in it, so a change to them keeps every fact. `Ω_U2 = tailOf Halts []` and `tailOf` are not in it
either: they are one-line definitions over Mathlib (`Chaitin/U2/Omega.lean`,
`Chaitin/Computability/Kraft.lean`) that the `omega` executable does not link, and the comparator
pins their statement; hashing their whole modules would also drop the store on every edit to a
proof there. What a cell key means is fixed by the partition's own text (see below).

**The partition.** The file `partition` (written once, through a temporary file and a rename, by the
process that creates the store, under the claim `partition.claim`; the others wait for it) holds the
cell keys and the settings that the partition was built with (`Partition`), and its identity
`Partition.id` is a hash of that text. Opening a store with another partition is an error that names
both (`openStore`).

**The logs.** Each process appends to a log of its own, `facts-<host>-<pid>-<start>.log`, whose first
line names the semantics key and the partition, and then one fact per line, each ending with a check
of the rest of the line (`Fact.line`); `Log.append` writes a batch and flushes it. While its log is
open, a process keeps the file `.live` beside it fresh (a claim with a beat, `Run.startBeat`).
Loading (`Store.load`) reads every log and skips a line that does not check, with a warning, and a
last line without its newline (a write cut short), and returns for each key the best bound
(`Bound`): the intersection of its facts, rescaled exactly to a common exponent (the largest lower
end, the smallest upper end). A key whose facts do not intersect means that a producer was unsound:
it is reported as an error and left out of the bounds.

**Claims.** Processes split the cells with the claim files of `Chaitin.U2.Run` (an exclusive create,
a beat, `Run.withClaim`) under `claims/`, one per batch of cells, named by a hash of the batch's
key. A claim, a `.live` file or the partition's claim is stale when its file was not written for
`Claims.staleMs`, by the file system's clock (`fsNowMs`); a stale claim may be taken over.

**Compaction and purges.** `Store.compact` rewrites the logs whose writers are gone (no `.live` file,
or a stale one) into one log that keeps, for each key and each code, the facts that give the best
bound of that key by that code (one line, or two when its best lower and upper ends come from
different facts), so that a purge of one code keeps the best facts of the others, a fact of the
key's largest depth `R` (so that the depth a key reached survives), and every fact of an
inconsistent key; it then removes the logs it read. A load at the same time may miss the facts
of the logs being rewritten, and then sees looser bounds, never wrong ones. The logs of running
processes are left alone, so compaction is safe while they append, and two compactions are kept
apart by the claim `compact.claim`. `Store.purge` drops the facts of one code key (a producer later
found unsound): it records the code in a file `purged-<hash>.txt`, which loading and compaction
obey, so that the facts that live processes still append from that code are ignored too, and then
compacts.

**Splits.** The partition can be refined after it is written: each file `splits-<host>-<pid>-<start>.txt`
(written once, through a temporary file and a rename, so never seen half written) names the
partition and lists keys of cells to split (`Store.addSplits`); `Store.readSplits` reads the keys
of every such file, in name order, each once. So processes add splits without locks, and the
partition file and its identity stay as they were: a store with no splits files is read as before.
What a split means, and which new keys the refined cells have, is up to the reader of the
partition's keys (`Chaitin.U2.Deepen`), which adds those keys to the open store
(`Store.addKnown`), so that facts of them are appended and loaded. Compaction leaves the splits
files alone.
-/

@[expose] public section

namespace Chaitin.U2.Store

open Chaitin.U2.Run

/-! ### The semantics key -/

/-- The name of the store directory of the semantics whose sources are `srcs` (each module's name
and text): the format of the store, the Lean version and a hash of the sources. -/
meta def semanticsKeyOf (srcs : List (String × String)) : String :=
  s!"sem-v1-lean-{Lean.versionString}-{String.ofList (Nat.toDigits 16 (hash srcs).toNat)}"

/- The semantics key is computed while this module is built, from the sources of the modules that
define what a fact means; Lake rebuilds this module when one of them changes, since it imports
them. It fails if one of them is not imported, which Lake would not track. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let root ← Chaitin.Cli.repoRoot (← getFileName)
  let mods := ["Chaitin.U2.Machine", "Chaitin.U2.Syntax"]
  for m in mods do
    unless env.header.moduleNames.contains m.toName do
      throwError "{env.mainModule} does not import {m}, whose source the semantics key hashes"
  let srcs ← mods.mapM fun m => do
    let p := (root / System.mkFilePath (m.splitOn ".")).addExtension "lean"
    return (m, ← IO.FS.readFile p)
  elabCommand (← `(
    /-- The modules whose sources `semanticsKey` hashes: those that define what a fact means. -/
    def $(mkIdent `semanticsModules) : List String := $(quote mods)))
  elabCommand (← `(
    /-- The name of the store's directory: `semanticsKeyOf` of the sources of `semanticsModules`,
    computed when this module is built. -/
    def $(mkIdent `semanticsKey) : String := $(quote (semanticsKeyOf srcs))))

/-- The default root of the store, under `.lake` (ignored by git). -/
def defaultStore : String := ".lake/omega-store"

/-! ### Facts -/

/-- Whether `s` can be a field of a line of the store: not empty, and without blanks. -/
def wordOk (s : String) : Bool :=
  !s.isEmpty && s.all fun c => c != ' ' && c != '\n' && c != '\r' && c != '\t'

/-- The check of the text `s`: its hash, in hexadecimal. -/
def checkOf (s : String) : String := hexOf (hash s).toNat

/-- The key of the top part of the partition: the programs that the frontier settles above its
cells. No cell key starts with `@`. -/
def topKey : String := "@top"

/-- A fact: the halting mass of the programs of the part `key` lies in `[lo, hi] / 2^exp`, as the
code `code` found at the settings `R`, `t`, `td`, `fuel`, on the host `host` in the process `pid`
at the wall time `time` (seconds since 1970). -/
structure Fact where
  /-- The part: a cell's key, or `topKey`. -/
  key : String
  /-- The depth. -/
  R : Nat
  /-- The threshold `t`. -/
  t : Nat
  /-- The threshold `td`. -/
  td : Nat
  /-- The fuel. -/
  fuel : Nat
  /-- The numerator of the lower end. -/
  lo : Nat
  /-- The numerator of the upper end. -/
  hi : Nat
  /-- The exponent of the denominator `2^exp`. -/
  exp : Nat
  /-- The code key of the producer (`Run.codeKey`, or another module's). -/
  code : String
  /-- The host; set by `Log.append`. -/
  host : String := "unknown"
  /-- The process; set by `Log.append`. -/
  pid : Nat := 0
  /-- The wall time, in seconds; set by `Log.append`. -/
  time : Nat := 0
  deriving Repr, BEq, Inhabited

/-- The fields of the line of the fact `f`, before its check. -/
def Fact.body (f : Fact) : String :=
  s!"fact {f.key} R {f.R} t {f.t} td {f.td} fuel {f.fuel} exp {f.exp} lo {f.lo} hi {f.hi} code {f.code} host {f.host} pid {f.pid} time {f.time}"

/-- The line of the fact `f` in a log (without its newline): its fields and their check. -/
def Fact.line (f : Fact) : String := s!"{f.body} check {checkOf f.body}"

/-- The fact of the line `l` that `Fact.line` wrote, if its check holds. -/
def parseFact (l : String) : Option Fact := do
  let ws := l.splitOn " "
  let ["fact", key, "R", R, "t", t, "td", td, "fuel", fuel, "exp", exp, "lo", lo, "hi", hi,
      "code", code, "host", host, "pid", pid, "time", time, "check", ck] := ws | none
  guard (ck == checkOf (" ".intercalate (ws.take 24)))
  let [R, t, td, fuel, exp, lo, hi, pid, time] ←
      [R, t, td, fuel, exp, lo, hi, pid, time].mapM String.toNat? | none
  return { key, R, t, td, fuel, exp, lo, hi, code, host, pid, time }

/-- Whether `a / 2^ea < b / 2^eb`, exactly. -/
def ltScaled (a ea b eb : Nat) : Bool :=
  a * 2 ^ (max ea eb - ea) < b * 2 ^ (max ea eb - eb)

/-- The best bound of a part: the facts that give its largest lower end and its smallest upper
end. -/
structure Bound where
  /-- The fact of the lower end. -/
  loFact : Fact
  /-- The fact of the upper end. -/
  hiFact : Fact
  deriving Repr, BEq, Inhabited

/-- The bound of one fact. -/
def Bound.ofFact (f : Fact) : Bound := ⟨f, f⟩

/-- The exponent at which `Bound.lo` and `Bound.hi` are stated: the larger of their facts'. -/
def Bound.exp (b : Bound) : Nat := max b.loFact.exp b.hiFact.exp

/-- The numerator of the lower end, at `Bound.exp`. -/
def Bound.lo (b : Bound) : Nat := b.loFact.lo * 2 ^ (b.exp - b.loFact.exp)

/-- The numerator of the upper end, at `Bound.exp`. -/
def Bound.hi (b : Bound) : Nat := b.hiFact.hi * 2 ^ (b.exp - b.hiFact.exp)

/-- Whether the bound is an interval: its facts intersect. -/
def Bound.consistent (b : Bound) : Bool := b.lo ≤ b.hi

/-- The bound `b` intersected with the fact `f`; on a tie the earlier fact stays. -/
def Bound.add (b : Bound) (f : Fact) : Bound where
  loFact := if ltScaled b.loFact.lo b.loFact.exp f.lo f.exp then f else b.loFact
  hiFact := if ltScaled f.hi f.exp b.hiFact.hi b.hiFact.exp then f else b.hiFact

/-- The facts that give the bound: one, if one of them gives both ends, or else both. -/
def Bound.facts (b : Bound) : List Fact :=
  let at_ (n ex : Nat) := n * 2 ^ (b.exp - ex)
  if at_ b.loFact.hi b.loFact.exp == at_ b.hiFact.hi b.hiFact.exp then [b.loFact]
  else if at_ b.hiFact.lo b.hiFact.exp == at_ b.loFact.lo b.loFact.exp then [b.hiFact]
  else [b.loFact, b.hiFact]

/-- The sum of the bounds `bs`: the numerators of its ends at the largest of their exponents, and
that exponent. -/
def sumBounds (bs : List Bound) : Nat × Nat × Nat :=
  let e := bs.foldl (fun m b => max m b.exp) 0
  (bs.foldl (fun s b => s + b.lo * 2 ^ (e - b.exp)) 0,
    bs.foldl (fun s b => s + b.hi * 2 ^ (e - b.exp)) 0, e)

/-! ### The partition -/

/-- The settings that a partition was built with. -/
structure Settings where
  /-- The depth. -/
  R : Nat
  /-- The threshold `t`. -/
  t : Nat
  /-- The threshold `td`. -/
  td : Nat
  /-- The fuel. -/
  fuel : Nat
  deriving Repr, BEq, Inhabited

/-- The fixed partition of a store: its cells' keys (opaque, without blanks, not starting with `@`,
distinct) besides the top part, the settings it was built with, and a note (one line, opaque). -/
structure Partition where
  /-- The settings. -/
  settings : Settings
  /-- A note: one line, opaque to the store. -/
  note : String := ""
  /-- The keys of the cells. -/
  cells : Array String
  deriving Repr, BEq, Inhabited

/-- The key line of the partition file. -/
def partitionKey : String := "u2 store partition"

/-- The text of the partition `p` after its key line. -/
def Partition.body (p : Partition) : String :=
  let s := p.settings
  s!"settings R {s.R} t {s.t} td {s.td} fuel {s.fuel}\nnote {p.note}\ncells {p.cells.size}\n" ++
    String.join (p.cells.toList.map fun k => s!"cell {k}\n")

/-- The identity of the partition `p`: a hash of its text. -/
def Partition.id (p : Partition) : String := checkOf p.body

/-- The partition `p` in an error message: its identity, size and settings. -/
def Partition.describe (p : Partition) : String :=
  let s := p.settings
  s!"{p.id} ({p.cells.size} cells, built at R {s.R} t {s.t} td {s.td} fuel {s.fuel}{if p.note.isEmpty then "" else ", " ++ p.note})"

/-- Why the partition `p` cannot be stored, if it cannot. -/
def Partition.problem (p : Partition) : Option String := Id.run do
  if p.note.any (· == '\n') then return some "its note has a newline"
  let mut seen : Std.HashSet String := {}
  for k in p.cells do
    unless wordOk k && !k.startsWith "@" do return some s!"the cell key {repr k} is empty, has a blank or starts with @"
    if seen.contains k then return some s!"the cell key {k} is repeated"
    seen := seen.insert k
  return none

/-- The partition of the text `s` that `Partition.body` wrote, if it states its number of cells. -/
def parsePartition (s : String) : Option Partition := do
  let ls := (s.splitOn "\n").dropLast
  let settingsLine :: noteLine :: cellsLine :: rest := ls | none
  let ["settings", "R", R, "t", t, "td", td, "fuel", fuel] := settingsLine.splitOn " " | none
  let note ← (noteLine.dropPrefix? "note ").map (·.toString)
  let ["cells", n] := cellsLine.splitOn " " | none
  let cells ← rest.mapM fun l => (l.dropPrefix? "cell ").map (·.toString)
  guard (cells.length == (← n.toNat?))
  let [R, t, td, fuel] ← [R, t, td, fuel].mapM String.toNat? | none
  return { settings := { R, t, td, fuel }, note, cells := cells.toArray }

/-! ### Files and clocks -/

/-- The milliseconds of the time `t`. -/
def SystemTime.ms (t : IO.FS.SystemTime) : Nat := t.sec.toNat * 1000 + t.nsec.toNat / 1000000

/-- The file system's clock in the directory `dir`, in milliseconds: the modification time of a
file written there now. Comparing it with other files' modification times needs no common clock
between hosts that share the directory. -/
def fsNowMs (dir : System.FilePath) : IO Nat := do
  let probe := dir / s!"probe-{← IO.Process.getPID}-{← IO.monoNanosNow}.tmp"
  IO.FS.writeFile probe ""
  let t ← probe.metadata
  try IO.FS.removeFile probe catch _ => pure ()
  return SystemTime.ms t.modified

/-- Whether the file `p` exists and was written less than `staleMs` before `now` (file system
milliseconds). -/
def isFresh (p : System.FilePath) (now staleMs : Nat) : IO Bool := do
  try return now < SystemTime.ms (← p.metadata).modified + staleMs catch _ => return false

/-- This host's name, with every character other than letters, digits, `.`, `_` and `-` replaced
by `_`. -/
def hostName : IO String := do
  let h := (← IO.getEnv "HOSTNAME").getD ((← IO.getEnv "HOST").getD "unknown")
  let h := h.map fun c => if c.isAlphanum || c == '.' || c == '_' || c == '-' then c else '_'
  return if h.isEmpty then "unknown" else h

/-! ### The store -/

/-- An open store. -/
structure Store where
  /-- Its directory, `<root>/<semantics key>`. -/
  dir : System.FilePath
  /-- Its semantics key. -/
  sem : String
  /-- Its partition. -/
  part : Partition
  /-- The keys of its partition's cells. -/
  keys : Std.HashSet String
  /-- The keys of facts of it beyond its partition's cells: those of the cells that its splits
  refine (`Store.addKnown`). -/
  known : IO.Ref (Std.HashSet String)
  /-- The timing of its claims. -/
  cl : Claims

/-- The partition file of the directory `dir`. -/
def partitionPath (dir : System.FilePath) : System.FilePath := dir / "partition"

/-- The partition stored in the directory `dir`, if there is one; one that does not check is an
error, since it is written through a rename and so is never seen half written. -/
def readPartition (dir : System.FilePath) : IO (Option Partition) := do
  let p := partitionPath dir
  unless ← p.pathExists do return none
  let some s ← readKeyed p partitionKey false
    | throw (IO.userError s!"the partition file {p} is damaged (its check line does not match)")
  let some q := parsePartition s
    | throw (IO.userError s!"the partition file {p} does not state its cells")
  return some q

/-- The store with the partition `part` (or, with `none`, the one it has) under the root `root`,
for the semantics `sem`. The first process writes the partition, under a claim; the others wait
for it, every `cl.pollMs`, and take a stale claim over. A store whose partition is another one is
an error that names both. -/
def openStore (root : System.FilePath := defaultStore) (part : Option Partition)
    (cl : Claims := {}) (sem : String := semanticsKey) : IO Store := do
  if let some p := part then
    if let some why := p.problem then throw (IO.userError s!"the partition cannot be stored: {why}")
  let dir := root / sem
  IO.FS.createDirAll (dir / "claims")
  let mk (q : Partition) : IO Store := do
    if let some p := part then
      unless p.id == q.id do
        throw (IO.userError s!"the store {dir} has the partition {q.describe}, not {p.describe}; a store keeps one partition: use another root")
    return { dir, sem, part := q, keys := Std.HashSet.ofList q.cells.toList, known := ← IO.mkRef {},
             cl }
  let claim := claimPath (partitionPath dir)
  let mut told := false
  repeat
    if let some q ← readPartition dir then return ← mk q
    match part with
    | some p =>
      if ← tryClaim claim then
        return ← withClaim claim cl do
          -- Read again: another process may have written it and released its claim meanwhile.
          if let some q ← readPartition dir then return ← mk q
          writeKeyed (partitionPath dir) partitionKey p.body
          let some q ← readPartition dir | throw (IO.userError s!"the partition of {dir} was not written")
          mk q
    | none =>
      unless ← claim.pathExists do throw (IO.userError s!"the store {dir} has no partition")
    if !(← isFresh claim (← fsNowMs dir) cl.staleMs) && (← claim.pathExists) then
      IO.eprintln s!"warning: the claim {claim} was not written for {cl.staleMs / 1000} s; taking it over"
      release claim
      continue
    unless told do
      IO.eprintln s!"waiting for the partition that another process is writing (its claim {claim})"
      told := true
    IO.sleep cl.pollMs.toUInt32
  throw (IO.userError s!"the store {dir} has no partition")

/-! ### Logs -/

/-- The first line of a log of the store `s` by the host `host`, the process `pid`, started at
`start` (file system milliseconds). -/
def Store.header (s : Store) (host : String) (pid start : Nat) : String :=
  let b := s!"u2 store log semantics {s.sem} partition {s.part.id} host {host} pid {pid} start {start}"
  s!"{b} check {checkOf b}"

/-- The semantics key and the partition that the header line `l` names, if its check holds. -/
def parseHeader (l : String) : Option (String × String) := do
  let ws := l.splitOn " "
  let ["u2", "store", "log", "semantics", sem, "partition", part, "host", _, "pid", _, "start", _,
      "check", ck] := ws | none
  guard (ck == checkOf (" ".intercalate (ws.take 13)))
  return (sem, part)

/-- What reading a log gave. -/
structure LogRead where
  /-- Its facts, in order. -/
  facts : Array Fact := #[]
  /-- Its lines that do not check, skipped. -/
  damaged : Nat := 0
  /-- Whether its last line has no newline and does not check: a write cut short, skipped. -/
  torn : Bool := false

/-- Reads the log `p` of the store `s` after its first `skip` lines of facts, and the number of
lines read so far: for a reader that follows a log as its process appends (`skip` the number
returned last time). A log of another semantics or partition is an error; one without a whole
first line (its process stopped right after creating it) has no facts. A line that does not check
is skipped and counted, and reported when `warn`; a last line that does not check is left to read
again, since its process may still be writing it. -/
def Store.readLogFrom (s : Store) (p : System.FilePath) (skip : Nat) (warn : Bool := true) :
    IO (LogRead × Nat) := do
  let text ← try IO.FS.readFile p catch _ => return ({}, skip)
  let ls := text.splitOn "\n"
  let some h := ls.head? | return ({}, skip)
  if ls.length == 1 then return ({}, skip)
  let body := ls.tail
  match parseHeader h with
  | none =>
    if warn && skip == 0 then
      IO.eprintln s!"warning: the log {p} has a damaged first line; skipping it"
    return ({ damaged := body.length - min skip body.length }, max skip body.length)
  | some (sem, part) =>
    unless sem == s.sem && part == s.part.id do
      throw (IO.userError s!"the log {p} is of the semantics {sem} and the partition {part}, but the store {s.dir} has the partition {s.part.describe}")
  let last := body.length - 1
  let mut out : LogRead := {}
  let mut read := skip
  for (l, i) in body.zipIdx do
    if i < skip then continue
    if l.isEmpty && i == last then continue
    match parseFact l with
    | some f =>
      out := { out with facts := out.facts.push f }
      read := i + 1
    | none =>
      if i == last then out := { out with torn := true }
      else
        if warn then IO.eprintln s!"warning: line {i + 2} of the log {p} does not check; skipping it"
        out := { out with damaged := out.damaged + 1 }
        read := i + 1
  return (out, read)

/-- Reads the log `p` of the store `s` (`Store.readLogFrom` from its start). -/
def Store.readLog (s : Store) (p : System.FilePath) (warn : Bool := true) : IO LogRead :=
  return (← s.readLogFrom p 0 warn).1

/-- The logs of the store, by name. -/
def Store.logs (s : Store) : IO (Array System.FilePath) := do
  let es ← s.dir.readDir
  let ls := es.filter fun e => e.fileName.startsWith "facts-" && e.fileName.endsWith ".log"
  return (ls.map (·.path)).qsort (·.toString < ·.toString)

/-- The live file of the log `p`, kept fresh while its process writes it. -/
def livePath (p : System.FilePath) : System.FilePath := p.withExtension "live"

/-- The file that records that the facts of the code `code` are purged. -/
def Store.purgePath (s : Store) (code : String) : System.FilePath :=
  s.dir / s!"purged-{checkOf code}.txt"

/-- The key line of a purge file. -/
def purgeKey : String := "u2 store purged"

/-- The purged codes of the store. -/
def Store.purgedCodes (s : Store) : IO (Std.HashSet String) := do
  let mut out : Std.HashSet String := {}
  for e in ← s.dir.readDir do
    unless e.fileName.startsWith "purged-" && e.fileName.endsWith ".txt" do continue
    let some b ← readKeyed e.path purgeKey | continue
    if let some c := (b.dropPrefix? "code ").map (·.toString) then
      out := out.insert (c.dropSuffix "\n").toString
  return out

/-- Whether facts of the key `k` are of the store `s`, whose keys beyond its partition's cells are
`known` (`Store.known`): the top part's, a cell's of the partition, or one of `known`. -/
def Store.knows (s : Store) (known : Std.HashSet String) (k : String) : Bool :=
  k == topKey || s.keys.contains k || known.contains k

/-- Adds the keys `ks` to the keys of facts of the store beyond its partition's cells. -/
def Store.addKnown (s : Store) (ks : List String) : IO Unit :=
  s.known.modify fun h => ks.foldl (·.insert ·) h

/-! ### Splits -/

/-- The key line of a splits file. -/
def splitsKey : String := "u2 store splits"

/-- The text of a splits file of the store `s` after its key line: its partition, then the keys
`keys`, one per line. -/
def Store.splitsText (s : Store) (keys : List String) : String :=
  s!"partition {s.part.id}\n" ++ String.join (keys.map fun k => s!"split {k}\n")

/-- The keys of the text `body` that `Store.splitsText` wrote for the partition `id`, if it is
of that partition and each key can be a cell's (`wordOk`, not starting with `@`). -/
def parseSplits (id body : String) : Option (List String) := do
  let p :: ls := (body.splitOn "\n").dropLast | none
  guard (p == s!"partition {id}")
  ls.mapM fun l => do
    let k ← (l.dropPrefix? "split ").map (·.toString)
    guard (wordOk k && !k.startsWith "@")
    return k

/-- The splits files of the store, by name. -/
def Store.splitFiles (s : Store) : IO (Array System.FilePath) := do
  let es ← s.dir.readDir
  let ls := es.filter fun e => e.fileName.startsWith "splits-" && e.fileName.endsWith ".txt"
  return (ls.map (·.path)).qsort (·.toString < ·.toString)

/-- The split keys of the store: those of its splits files in name order, each once. A file that
does not check, or of another partition, is an error, since it is written through a rename. -/
def Store.readSplits (s : Store) : IO (Array String) := do
  let mut out := #[]
  let mut seen : Std.HashSet String := {}
  for p in ← s.splitFiles do
    let some b ← readKeyed p splitsKey false
      | throw (IO.userError s!"the splits file {p} is damaged (its check line does not match)")
    let some ks := parseSplits s.part.id b
      | throw (IO.userError s!"the splits file {p} is not of the partition {s.part.describe}")
    for k in ks do
      unless seen.contains k do
        seen := seen.insert k
        out := out.push k
  return out

/-- Adds the split keys `keys` to the store: a new splits file of this process, written through a
temporary file and a rename. A key with a blank or starting with `@` is an error, and then
nothing is written. -/
def Store.addSplits (s : Store) (keys : List String) : IO System.FilePath := do
  for k in keys do
    unless wordOk k && !k.startsWith "@" do
      throw (IO.userError s!"the split key {repr k} is empty, has a blank or starts with @")
  let p := s.dir / s!"splits-{← hostName}-{(← IO.Process.getPID).toNat}-{← IO.monoNanosNow}.txt"
  writeKeyed p splitsKey (s.splitsText keys)
  return p

/-- A log open for appending, with its live file's beat. -/
structure Log where
  /-- The store. -/
  store : Store
  /-- The log file. -/
  path : System.FilePath
  /-- The handle it is written through. -/
  handle : IO.FS.Handle
  /-- The beat of its live file. -/
  beat : Beat
  /-- The host. -/
  host : String
  /-- The process. -/
  pid : Nat
  /-- The file system's clock when it was opened, in milliseconds. -/
  wall0 : Nat
  /-- The monotonic clock then, in milliseconds. -/
  mono0 : Nat

/-- Opens a new log of this process: creates its live file (exclusively) and starts its beat,
then creates the log and writes its first line. -/
def Store.openLog (s : Store) : IO Log := do
  let host ← hostName
  let pid := (← IO.Process.getPID).toNat
  for _ in [0:100] do
    let path := s.dir / s!"facts-{host}-{pid}-{← IO.monoNanosNow}.log"
    let live := livePath path
    unless ← Run.tryClaim live do continue
    let beat ← startBeat live s.cl
    try
      let wall0 ← fsNowMs s.dir
      let mono0 ← IO.monoMsNow
      let handle ← IO.FS.Handle.mk path .writeNew
      handle.putStr (s.header host pid wall0 ++ "\n")
      handle.flush
      return { store := s, path, handle, beat, host, pid, wall0, mono0 }
    catch e =>
      beat.finish
      Run.release live
      throw e
  throw (IO.userError s!"cannot create a log in {s.dir}")

/-- Appends the facts `fs` to the log, stamped with its host, process and the wall time, and
flushes it. A fact of a key outside the partition, with a blank in its code, or with `lo > hi` is
an error, and then nothing is written. -/
def Log.append (l : Log) (fs : List Fact) : IO Unit := do
  let time := (l.wall0 + ((← IO.monoMsNow) - l.mono0)) / 1000
  let known ← l.store.known.get
  let mut text := ""
  for f in fs do
    unless l.store.knows known f.key do
      throw (IO.userError s!"the fact {f.body} is of a key outside the partition")
    unless wordOk f.code do throw (IO.userError s!"the fact {f.body} has a bad code key")
    if ltScaled f.hi f.exp f.lo f.exp then
      throw (IO.userError s!"the fact {f.body} has lo > hi: its producer is unsound")
    text := text ++ { f with host := l.host, pid := l.pid, time }.line ++ "\n"
  l.handle.putStr text
  l.handle.flush

/-- Closes the log: flushes it, stops the beat and removes its live file. -/
def Log.close (l : Log) : IO Unit := do
  l.handle.flush
  l.beat.finish
  Run.release (livePath l.path)

/-- Runs `act` with a new log of this process, and closes it. -/
def Store.withLog {α : Type} (s : Store) (act : Log → IO α) : IO α := do
  let l ← s.openLog
  try act l finally l.close

/-! ### Loading -/

/-- What loading the store gave. -/
structure Loaded where
  /-- The best bound of each key whose facts intersect. -/
  best : Std.HashMap String Bound := {}
  /-- The bounds of the keys whose facts do not intersect: a producer was unsound. -/
  inconsistent : Array (String × Bound) := #[]
  /-- The facts used. -/
  facts : Nat := 0
  /-- The lines that do not check, skipped. -/
  damaged : Nat := 0
  /-- The logs whose last line was cut short. -/
  torn : Nat := 0
  /-- The facts of keys outside the partition, ignored. -/
  unknown : Nat := 0
  /-- The facts of purged codes, ignored. -/
  purged : Nat := 0

/-- The facts `fs` by key, each the one of the largest depth `R` (the first one, on a tie), after
`m`. -/
def deepestAll (m : Std.HashMap String Fact) (fs : Array Fact) : Std.HashMap String Fact :=
  fs.foldl (fun m f => match m[f.key]? with
    | some g => if g.R < f.R then m.insert f.key f else m
    | none => m.insert f.key f) m

/-- The facts `fs` intersected by key, after `bs`. -/
def intersectAll (bs : Std.HashMap String Bound) (fs : Array Fact) : Std.HashMap String Bound :=
  fs.foldl (fun bs f => bs.insert f.key (match bs[f.key]? with
    | some b => b.add f
    | none => .ofFact f)) bs

/-- The facts of the store's logs `logs`, with the counts of `Loaded` (but not its bounds). -/
def Store.readLogs (s : Store) (logs : Array System.FilePath) (warn : Bool) :
    IO (Array Fact × Loaded) := do
  let purged ← s.purgedCodes
  let mut out : Loaded := {}
  let mut facts : Array Fact := #[]
  for p in logs do
    let r ← s.readLog p warn
    out := { out with damaged := out.damaged + r.damaged, torn := out.torn + (if r.torn then 1 else 0) }
    for f in r.facts do
      if purged.contains f.code then out := { out with purged := out.purged + 1 }
      else facts := facts.push f
  return (facts, out)

/-- Loads the store: the best bound of each key of the partition, from every log. A key whose
facts do not intersect is reported as an error (unless `quiet`) and left out of `best`; damaged
lines are reported when `warn`. -/
def Store.load (s : Store) (warn : Bool := true) (quiet : Bool := false) : IO Loaded := do
  let (facts, out) ← s.readLogs (← s.logs) warn
  let ks ← s.known.get
  let known := facts.filter fun f => s.knows ks f.key
  let mut out := { out with unknown := facts.size - known.size, facts := known.size }
  if warn && out.unknown > 0 then
    IO.eprintln s!"warning: {out.unknown} facts of {s.dir} are of keys outside its partition; ignoring them"
  for (k, b) in intersectAll {} known do
    if b.consistent then out := { out with best := out.best.insert k b }
    else
      out := { out with inconsistent := out.inconsistent.push (k, b) }
      unless quiet do
        IO.eprintln s!"error: the facts of {k} in {s.dir} do not intersect, so a producer is unsound: {b.loFact.body} and {b.hiFact.body}"
  return out

/-- The keys of the partition, top first, that have no bound. -/
def Loaded.missing (l : Loaded) (s : Store) : List String :=
  (topKey :: s.part.cells.toList).filter fun k => !l.best.contains k

/-- The bounds of the whole program space, `sumBounds` of the top part's and every cell's, if each
has one. -/
def Loaded.bounds (l : Loaded) (s : Store) : Option (Nat × Nat × Nat) := do
  let bs ← (topKey :: s.part.cells.toList).mapM (l.best[·]?)
  return sumBounds bs

/-! ### Claims of cells -/

/-- The claim file of the batch of cells with the key `batch`. -/
def Store.claimFile (s : Store) (batch : String) : System.FilePath :=
  s.dir / "claims" / s!"{checkOf batch}.claim"

/-- Claims the batch `batch`, unless it is claimed: whether this process holds it now. -/
def Store.tryClaim (s : Store) (batch : String) : IO Bool := Run.tryClaim (s.claimFile batch)

/-- Releases the claim of the batch `batch`. -/
def Store.release (s : Store) (batch : String) : IO Unit := Run.release (s.claimFile batch)

/-- The state of a batch's claim. -/
inductive ClaimState where
  /-- Not claimed. -/
  | free
  /-- Claimed, and written within `Claims.staleMs`. -/
  | held
  /-- Claimed, but not written for `Claims.staleMs`: its process is gone. -/
  | stale
  deriving Repr, BEq, DecidableEq

/-- The state of the claim of the batch `batch`. -/
def Store.claimState (s : Store) (batch : String) : IO ClaimState := do
  let q := s.claimFile batch
  unless ← q.pathExists do return .free
  if ← isFresh q (← fsNowMs s.dir) s.cl.staleMs then return .held
  return if ← q.pathExists then .stale else .free

/-- Claims the batch `batch` if it is free or its claim is stale (removing that claim): whether
this process holds it now. Two processes that take over one claim may both get it, which costs
only work: their facts agree. -/
def Store.claimOrTakeOver (s : Store) (batch : String) : IO Bool := do
  if (← s.claimState batch) == .stale then
    IO.eprintln s!"warning: the claim {s.claimFile batch} was not written for {s.cl.staleMs / 1000} s; taking it over"
    s.release batch
  s.tryClaim batch

/-- Claims the batch `batch` (`Store.claimOrTakeOver`) and runs `act` holding the claim, with its
beat, then releases it; `none`, without running `act`, if another process holds it. -/
def Store.withClaim {α : Type} (s : Store) (batch : String) (act : IO α) : IO (Option α) := do
  unless ← s.claimOrTakeOver batch do return none
  some <$> Run.withClaim (s.claimFile batch) s.cl act

/-! ### Compaction and purges -/

/-- What a compaction did. -/
structure Compacted where
  /-- The logs rewritten and removed. -/
  logs : Nat := 0
  /-- The logs left alone, since their processes are running. -/
  live : Nat := 0
  /-- The facts written to the new log. -/
  kept : Nat := 0
  /-- The facts dropped: superseded, purged or damaged. -/
  dropped : Nat := 0
  /-- The new log, if one was written. -/
  file : Option System.FilePath := none
  deriving Repr

/-- The facts of `fs` that a compacted log keeps: by key (sorted) and then by code (sorted), the
facts of the best bound of that key by that code, so that purging one code keeps the best facts of
the others, and the first fact of the key's largest depth `R` unless one of those has it; and every
fact of a key whose facts do not intersect. -/
def compactFacts (fs : Array Fact) : Array Fact := Id.run do
  let bs := intersectAll {} fs
  let keys := (bs.toArray.map (·.1)).qsort (· < ·)
  let mut out := #[]
  for k in keys do
    let some b := bs[k]? | continue
    let mine := fs.filter (·.key == k)
    if !b.consistent then
      out := out ++ mine
      continue
    let codes := (Std.HashSet.ofArray (mine.map (·.code))).toArray.qsort (· < ·)
    let mut kept := #[]
    for c in codes do
      let some f := mine.find? (·.code == c) | continue
      let b := (mine.filter (·.code == c)).foldl Bound.add (.ofFact f)
      kept := kept ++ b.facts.toArray
    -- Keep the key's depth: a fact of its largest `R`, if none of those kept has it.
    let deep := mine.foldl (fun m f => max m f.R) 0
    unless kept.any (·.R == deep) do
      if let some f := mine.find? (·.R == deep) then kept := kept.push f
    out := out ++ kept
  return out

/-- Compacts the logs of the store whose processes are gone (no live file, or one not written for
`Claims.staleMs`) into one new log, written through a temporary file and a rename, and removes
them. The facts of purged codes and damaged lines are dropped. Another compaction running is an
error; a stale compaction claim is taken over. -/
def Store.compact (s : Store) (warn : Bool := true) : IO Compacted := do
  let claim := s.dir / "compact.claim"
  unless ← Run.tryClaim claim do
    if ← isFresh claim (← fsNowMs s.dir) s.cl.staleMs then
      throw (IO.userError s!"another process is compacting {s.dir} (its claim {claim})")
    Run.release claim
    unless ← Run.tryClaim claim do
      throw (IO.userError s!"another process is compacting {s.dir} (its claim {claim})")
  Run.withClaim claim s.cl do
    let now ← fsNowMs s.dir
    let mut gone := #[]
    let mut live := 0
    for p in ← s.logs do
      if ← isFresh (livePath p) now s.cl.staleMs then live := live + 1
      else gone := gone.push p
    if gone.isEmpty then return { live }
    let (facts, r) ← s.readLogs gone warn
    let kept := compactFacts facts
    let host ← hostName
    let pid := (← IO.Process.getPID).toNat
    let path := s.dir / s!"facts-{host}-{pid}-{← IO.monoNanosNow}.log"
    let tmp := path.withExtension "log.tmp"
    let text := s.header host pid now ++ "\n" ++
      String.join (kept.toList.map fun f => f.line ++ "\n")
    IO.FS.writeFile tmp text
    IO.FS.rename tmp path
    for p in gone do
      try IO.FS.removeFile p catch _ => pure ()
      Run.release (livePath p)
    let dropped := facts.size - kept.size + r.purged + r.damaged
    return { logs := gone.size, live := live, kept := kept.size, dropped, file := some path }

/-- Purges the facts of the code `code`: records it, so that loading and compaction drop its facts
from now on, also those that running processes still append, and compacts the store. -/
def Store.purge (s : Store) (code : String) (warn : Bool := true) : IO Compacted := do
  unless wordOk code do throw (IO.userError s!"bad code key {repr code}")
  writeKeyed (s.purgePath code) purgeKey s!"code {code}\n"
  s.compact warn

end Chaitin.U2.Store
