module

public import Chaitin.U2.Frontier
public import Chaitin.U2.ChunkGen
meta import Lean.Elab.Command
meta import Chaitin.Cli

/-!
The plan and the slice cache that `omega u2-run` and `omega u2-chunks-best` share, and the run.

A plan is the frontier `u2ChunkSplits fuel R t td share` and its cut into slices of similar cost
(`cutSlices` of each job's share of the `proxyCost` of its measured ancestor, `Measured`). With a
number of slices given, the plan is a function of the settings. With `--slices 0`, `planSlices`
takes the frontier for the share `autoShare`, still a function of the settings, and picks only the
number of slices from a timed prediction. The cache keeps the plan, so that a rerun has the same
plan without measuring the frontier again or cutting it differently.

The cache is a directory of small text files: the plan, and one file per finished slice holding
its `Tally` under a key line that names everything the value depends on: the fuel, the thresholds
`E` and `Ed`, the depth, the frontier (its length and hash), the number of jobs, the slice's range,
and the code (the subdirectory `codeKey`, a hash of the sources of this module and of every module it
imports, taken when it is built). Each file ends with a check line, a hash of the rest
(`checkLine`), and the plan also states its frontier's length and hash and its number of jobs: a
file that fails these checks, cut short or changed, is treated as missing, with a warning, and
computed again. Each file is written through a temporary file of its own process, so that runs on
the same cache do not collide, and runs on the same cache split the plan and the slices between
them with claim files (`Claims`). Untrusted: what is read from the cache is what a file says, and
`u2-run` says so when it uses any.

The run (`runSlices`) computes `u2RunSliced` (`Chaitin.U2.ParRun`) on the call `RunCall` of the
settings and the plan, with the slices read from the cache as its cached values: the missing
slices' `u2SliceValueOf`, `inFlight` at a time and each stored as soon as it is done, summed by
`u2RunSlicedOf`, which is `u2RunSliced` by `u2RunSlicedOf_eq`.
-/

@[expose] public section

namespace Chaitin.U2.Run

open Chaitin.Cli Chaitin.U2.ChunkGen

/-- The hardware threads, at least 1. -/
def hwThreads : IO Nat :=
  return max 1 (System.Platform.Internal.getHardwareConcurrency ()).toNat

/-- `n` in hexadecimal. -/
def hexOf (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-! ### The plan -/

/-- A frontier and its cut into slices. -/
structure Plan where
  /-- The share of `u2ChunkSplits`: the frontier is `u2ChunkSplits fuel R t td share`. -/
  share : Nat
  /-- The frontier. -/
  splits : List (List Nat)
  /-- Each job's share of the cost (`Measured.costs`). -/
  costs : Array Nat
  /-- The slices `(start, count)`. -/
  cuts : Array (Nat × Nat)

/-- The seconds of one core that `u2-chunks-best` aims at per slice, by its prediction. -/
def sliceSecs : Float := 60

/-- A measured frontier: the splits `u2ChunkSplits fuel R t td share`, computed once with the jobs
that their `refineFrontier` measured last and the milliseconds it took, and each final job's share
of the cost of its measured ancestor. -/
structure Measured where
  /-- The jobs measured last. -/
  coarse : Array Job
  /-- Their costs. -/
  cost : Array Nat
  /-- The wall milliseconds of the whole `u2ChunkFrontier`, on every hardware thread. -/
  ms : Nat
  /-- The final frontier. -/
  splits : List (List Nat)
  /-- Its jobs' shares of the cost. -/
  costs : Array Nat

/-- The frontier `u2ChunkSplits fuel R t td share` of the settings `m`: its splits are
`u2ChunkSplitsOf R (u2ChunkFrontier fuel R t td share)`, which is `u2ChunkSplits` unfolded, computed
once, and the costs come from the same `u2ChunkFrontier`. -/
def measuredFrontier (m : ChunkCert) (share : Nat) : IO (Option Measured) := do
  let (fr, ms) ← timed Option.isSome fun _ => u2ChunkFrontier m.fuel m.R m.t m.td share
  let some (_, coarse, cpx) := fr | return none
  let splits := u2ChunkSplitsOf m.R fr
  let jobs := (u2Jobs splits m.R).toArray
  let idx : Std.HashMap (List Nat) Nat := Std.HashMap.ofList (coarse.toList.map (·.path) |>.zipIdx)
  let owner (j : Job) : Nat := Id.run do
    for k in (List.range (j.path.length + 1)).reverse do
      if let some i := idx[j.path.take k]? then return i
    return 0
  let owners := jobs.map owner
  let counts := owners.foldl (fun c i => c.modify i (· + 1)) (coarse.map fun _ => 0)
  let costs := owners.map fun i => cpx[i]!.1 / max 1 counts[i]!
  return some { coarse, cost := cpx.map (·.1), ms, splits, costs }

/-- The plan of `share` with `k` slices. -/
def planOf (m : ChunkCert) (share k : Nat) : IO (Option Plan) := do
  let some f ← measuredFrontier m share | return none
  return some { share, splits := f.splits, costs := f.costs, cuts := cutSlices f.costs k }

/-- The share of the frontier of `u2-chunks-best` and `u2-run` with `--slices 0`, whatever the
number of slices: so that the frontier is a function of the settings. -/
def autoShare : Nat := 32

/-- The plan of `u2-chunks-best`: `m.slices` slices for the share `m.slices`, or with
`m.slices = 0` the frontier for the share `autoShare` cut into enough slices that each one's
predicted time on one core is about `sliceSecs`. Only that number of slices depends on the
machine. The prediction (untrusted) is the CPU time of the frontier's measurement (its wall time
on every hardware thread, an overestimate since it measured the split jobs too) times the growth
of the cost of the jobs measured last from `2 · chunkShift R` to `chunkShift R` bits short. -/
def planSlices (m : ChunkCert) (verbose : Bool := true) : IO (Option Plan) := do
  if m.slices != 0 then return ← planOf m m.slices m.slices
  let shift := chunkShift m.R
  let hw ← hwThreads
  let some f ← measuredFrontier m autoShare | return none
  let c1 := f.cost.foldl (· + ·) 0
  let far := proxyCost m.fuel (u2Thresh m.R m.t) (u2Thresh m.R m.td) (2 * shift)
  let c2 := (parMap far f.coarse.toList).foldl (· + ·) 0
  let g := c1.toFloat / (max 1 c2).toFloat
  let cpu := f.ms.toFloat * hw.toFloat * g / 1000
  let k := max 1 (cpu / sliceSecs).ceil.toUInt64.toNat
  if verbose then
    IO.println s!"predicted CPU time {fmtF cpu 1} s (the frontier's {f.ms} ms on {hw} threads, at {m.R - shift} bits, times the growth {fmtF g 2} of its last jobs from {m.R - 2 * shift} bits; untrusted, `u2-estimate-best` measures it): {k} slices of about {fmtF (cpu / k.toFloat) 1} s"
  return some { share := autoShare, splits := f.splits, costs := f.costs, cuts := cutSlices f.costs k }

/-! ### The cache -/

/-- A cache directory, for one build of the code. -/
structure Cache where
  /-- The directory of this code's files. -/
  dir : System.FilePath

/-- The name of the cache subdirectory of the code whose sources are `srcs` (each module's name and
text): the Lean version, then a hash of the toolchain's commit and the sources. -/
meta def codeKeyOf (srcs : List (String × String)) : String :=
  s!"lean-{Lean.versionString}-{String.ofList (Nat.toDigits 16 (hash (Lean.githash, srcs)).toNat)}"

/- The code that the cached values depend on is this module and the modules it imports: the
frontier, the plan, the slice values and the run. This command reads their sources while this
module is built and defines `codeModules` and `codeKey` from them. Lake rebuilds this module
whenever one of them changes, so the key follows every edit to them, and to the toolchain; other
modules (the command tables, `Study`, `Compare`, `Gap`) do not change it. It fails if a module of
another package is imported, which the key would not cover. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let root ← Chaitin.Cli.repoRoot (← getFileName)
  let names := env.header.moduleNames.toList
  let others := names.filter fun m => ![`Init, `Std, `Lean, `Chaitin].contains m.getRoot
  unless others.isEmpty do
    throwError "{env.mainModule} imports {others.take 5}, which the cache key does not cover"
  let mods := ((names.filter (·.getRoot == `Chaitin)) ++ [env.mainModule]).map toString
  let mods := mods.toArray.qsort (· < ·) |>.toList
  let srcs ← mods.mapM fun m => do
    let p := (root / System.mkFilePath (m.splitOn ".")).addExtension "lean"
    return (m, ← IO.FS.readFile p)
  elabCommand (← `(
    /-- The modules whose sources `codeKey` hashes: `Chaitin.U2.Run` and what it imports. -/
    def $(mkIdent `codeModules) : List String := $(quote mods)))
  elabCommand (← `(
    /-- The name of this code's cache subdirectory: the Lean version and a hash of the toolchain's
    commit and of the sources of `codeModules` (`codeKeyOf`), computed when this module is
    built. -/
    def $(mkIdent `codeKey) : String := $(quote (codeKeyOf srcs))))

/-- The default cache directory, under `.lake` (ignored by git). -/
def defaultCache : String := ".lake/omega-cache"

/-- The cache of `spec` (a directory, or `none` for no cache) for the code `code` (by default
`codeKey`, this code's). -/
def openCache (spec : String) (code : String := codeKey) : IO (Option Cache) := do
  if spec == "none" then return none
  let dir := (⟨spec⟩ : System.FilePath) / code
  IO.FS.createDirAll dir
  return some { dir }

/-- The last line of a cache file whose other lines are `s`: a hash of them. -/
def checkLine (s : String) : String := s!"check {hexOf (hash s).toNat}"

/-- The text of a cache file: the line `key`, the lines `body` (each ending with a newline), and
the check line of both. -/
def keyedText (key body : String) : String :=
  let s := s!"{key}\n{body}"
  s ++ checkLine s ++ "\n"

/-- How the text of a cache file reads for the key `key`. -/
inductive Keyed where
  /-- A whole file of this key: its lines after the key line, before the check line. -/
  | ok (body : String)
  /-- A whole file of another key. -/
  | other
  /-- A file whose last line is not the check line of the others: cut short or changed. -/
  | damaged

/-- How the text `s` reads for the key `key` (`keyedText` inverted). -/
def parseKeyed (key s : String) : Keyed := Id.run do
  let ls := s.splitOn "\n"
  unless ls.getLast? == some "" do return .damaged
  let ls := ls.dropLast
  let some c := ls.getLast? | return .damaged
  let ls := ls.dropLast
  unless c == checkLine (String.join (ls.map (· ++ "\n"))) do return .damaged
  match ls with
  | k :: body => return if k == key then .ok (String.join (body.map (· ++ "\n"))) else .other
  | [] => return .damaged

/-- Prints that the cache file `p` is not used. -/
def warnCache (p : System.FilePath) (why : String) : IO Unit := do
  IO.eprintln s!"warning: the cache file {p} {why}; computing it again"

/-- The lines of the file at `p` after the line `key`, if it is a whole file of that key; a damaged
or unreadable file is treated as missing, and reported (`warnCache`) when `warn`. -/
def readKeyed (p : System.FilePath) (key : String) (warn : Bool := true) : IO (Option String) := do
  unless ← p.pathExists do return none
  let s ← try IO.FS.readFile p
    catch e =>
      if warn then warnCache p s!"cannot be read ({e})"
      return none
  match parseKeyed key s with
  | .ok body => return some body
  | .other => return none
  | .damaged =>
    if warn then warnCache p "is cut short or changed (its check line does not match)"
    return none

/-- Writes the cache file of the key `key` and the lines `body` to `p`, through a temporary file
named after this process and the time, so that an interrupted write leaves no partial file and
concurrent runs on the same cache do not collide. A failed rename is not an error when `p` is
already a whole file of this key, which another run wrote. -/
def writeKeyed (p : System.FilePath) (key body : String) : IO Unit := do
  let tmp : System.FilePath := ⟨s!"{p}.{← IO.Process.getPID}-{← IO.monoNanosNow}.tmp"⟩
  IO.FS.writeFile tmp (keyedText key body)
  try IO.FS.rename tmp p
  catch e =>
    try IO.FS.removeFile tmp catch _ => pure ()
    let whole ← try pure (parseKeyed key (← IO.FS.readFile p) matches .ok _) catch _ => pure false
    unless whole do throw e

/-! ### Claims

Runs that share a cache split its work with claim files: before it measures a plan or computes a
slice, a run creates the file's `.claim` beside it, which fails if the file exists (an exclusive
create), and it removes the claim once the result is stored. A run skips what another run claimed,
and once it has nothing else to do it looks every `pollMs` for the result. The run that holds a
claim rewrites it every `beatMs`; a claim that a waiting run sees unchanged for `staleMs` of its
own clock, which a crashed run's claim is, is taken over: removed and claimed again. Two runs that
take over the same claim both compute the result, which is harmless: they store the same file. -/

/-- The timing of the claims, in milliseconds. -/
structure Claims where
  /-- How often a run that waits for a result claimed by another run looks for it. -/
  pollMs : Nat := 2000
  /-- How often a run rewrites the claims it holds. -/
  beatMs : Nat := 60000
  /-- How long a claim must stay unchanged, to a run waiting for it, to be taken over. -/
  staleMs : Nat := 600000

/-- The claim file of the cache file `p`. -/
def claimPath (p : System.FilePath) : System.FilePath := p.withExtension "claim"

/-- The text of a claim of this run, at its beat `beat`: the process, the host and the beat. -/
def claimText (beat : Nat) : IO String := do
  let host := (← IO.getEnv "HOSTNAME").getD ((← IO.getEnv "HOST").getD "unknown")
  return s!"pid {← IO.Process.getPID} host {host} beat {beat}\n"

/-- Creates the claim `q`, unless it exists: whether this run holds it now. -/
def tryClaim (q : System.FilePath) : IO Bool := do
  try
    let h ← IO.FS.Handle.mk q .writeNew
    h.putStr (← claimText 0)
    h.flush
    return true
  catch e =>
    match e with
    | .alreadyExists .. => return false
    | e => throw e

/-- Removes the claim `q`, if it is still there. -/
def release (q : System.FilePath) : IO Unit :=
  try IO.FS.removeFile q catch _ => pure ()

/-- The text of the claim `q`, or `none` if there is none. -/
def claimOf (q : System.FilePath) : IO (Option String) :=
  try return some (← IO.FS.readFile q) catch _ => return none

/-- The claims that a waiting run has seen, by slice: for each, its text and when (monotonic ms)
the run first saw that text. -/
abbrev Seen := Std.HashMap Nat (String × Nat)

/-- `seen` after seeing the claim `i` with the text `s` at `now`, and whether it is stale: its
text unchanged for `staleMs`. -/
def Seen.see (seen : Seen) (i : Nat) (s : String) (now staleMs : Nat) : Seen × Bool :=
  match seen[i]? with
  | some (s', t) => if s' == s then (seen, now - t ≥ staleMs) else (seen.insert i (s, now), staleMs == 0)
  | none => (seen.insert i (s, now), staleMs == 0)

/-- A task that rewrites a claim every `beatMs` until it is stopped. -/
structure Beat where
  /-- Set to stop the task. -/
  stop : IO.Ref Bool
  /-- The task. -/
  task : Task (Except IO.Error Unit)

/-- Starts the beat of the claim `q`. -/
def startBeat (q : System.FilePath) (cl : Claims) : IO Beat := do
  let stop ← IO.mkRef false
  let task ← IO.asTask (prio := .dedicated) do
    let mut n := 0
    let mut last ← IO.monoMsNow
    repeat
      if ← stop.get then break
      IO.sleep 50
      if (← IO.monoMsNow) - last ≥ cl.beatMs then
        n := n + 1
        last ← IO.monoMsNow
        try IO.FS.writeFile q (← claimText n) catch _ => pure ()
  return { stop, task }

/-- Stops the beat and waits for its task, so that it no longer writes the claim. -/
def Beat.finish (b : Beat) : IO Unit := do
  b.stop.set true
  discard <| IO.wait b.task

/-- Runs `act` while holding the claim `q`, with its beat, and then releases the claim. -/
def withClaim {α : Type} (q : System.FilePath) (cl : Claims) (act : IO α) : IO α := do
  let b ← startBeat q cl
  try act finally
    b.finish
    release q

/-- A task that ends after `ms` milliseconds, or soon after it is cancelled. -/
def timer (ms : Nat) : IO (Task (Except IO.Error Unit)) :=
  IO.asTask (prio := .dedicated) do
    let start ← IO.monoMsNow
    repeat
      if (← IO.checkCanceled) || (← IO.monoMsNow) - start ≥ ms then break
      IO.sleep 20

/-- The key line of the plan of the settings `m`. -/
def planKey (m : ChunkCert) : String :=
  s!"u2 plan R {m.R} t {m.t} td {m.td} fuel {m.fuel} slices {m.slices}"

/-- The file of the plan of the settings `m`. -/
def planPath (c : Cache) (m : ChunkCert) : System.FilePath :=
  c.dir / s!"plan-R{m.R}T{m.t}D{m.td}F{m.fuel}S{m.slices}.txt"

/-- The length and hash of the frontier `splits`, as the plan and the slice keys state them. -/
def splitsId (splits : List (List Nat)) : String := s!"{splits.length} {hexOf (hash splits).toNat}"

/-- The text of the plan `p` in its cache file, after the key line: also the length and hash of
its frontier and its number of jobs, which `parsePlan` and `checkPlan` check. -/
def planText (p : Plan) : String :=
  let nums (l : List Nat) := " ".intercalate (l.map toString)
  s!"share {p.share}\nsplits {splitsId p.splits}\njobs {p.costs.size}\ncuts {nums (p.cuts.toList.flatMap fun (a, n) => [a, n])}\ncosts {nums p.costs.toList}\n" ++
    String.join (p.splits.map fun q => s!"split {nums q}\n")

/-- The numbers of `s`, separated by single spaces, if that is all it holds. -/
def natsOf (s : String) : Option (List Nat) :=
  if s.isEmpty then some [] else (s.splitOn " ").mapM String.toNat?

/-- The numbers `a₀ n₀ a₁ n₁ …` as pairs `(a₀, n₀), (a₁, n₁), …`. -/
def pairsOf : List Nat → List (Nat × Nat)
  | a :: n :: r => (a, n) :: pairsOf r
  | _ => []

/-- The plan of the text `s` that `planText` wrote, if its frontier has the length and hash that
it states, and its costs the number of jobs. -/
def parsePlan (s : String) : Option Plan := do
  let ls := s.splitOn "\n"
  let line (k : String) : Option String :=
    ls.findSome? fun l => (l.dropPrefix? (k ++ " ")).map (·.toString)
  let field (k : String) : Option (List Nat) := (line k).bind natsOf
  let [share] ← field "share" | none
  let [njobs] ← field "jobs" | none
  let cs ← field "cuts"
  let costs ← field "costs"
  let splits ← (ls.filter fun l => l == "split" || l.startsWith "split ").mapM fun l =>
    if l == "split" then some [] else (l.dropPrefix? "split ").bind fun r => natsOf r.toString
  guard (line "splits" == some (splitsId splits) && costs.length == njobs && cs.length % 2 == 0)
  return { share, splits, costs := costs.toArray, cuts := (pairsOf cs).toArray }

/-- Whether the plan `p` fits the settings `m`: one cost per job of its frontier, and a cut of
those jobs (`Tiles`). -/
def checkPlan (m : ChunkCert) (p : Plan) : Bool :=
  let njobs := (u2Jobs p.splits m.R).length
  p.costs.size == njobs && Tiles p.cuts.toList 0 njobs

/-- The plan of `m` that the cache keeps, if it holds a whole one that fits `m`; a bad one is
reported when `warn`. -/
def readPlan (c : Cache) (m : ChunkCert) (warn verbose : Bool) : IO (Option Plan) := do
  let some s ← readKeyed (planPath c m) (planKey m) warn | return none
  match parsePlan s with
  | some p =>
    if checkPlan m p then
      if verbose then
        IO.println s!"the plan from the cache: the frontier for the share {p.share}, {p.cuts.size} slices"
      return some p
    if warn then
      warnCache (planPath c m) "has costs or a cut that do not match the jobs of its frontier"
  | none => if warn then warnCache (planPath c m) "does not state its frontier's length, hash and jobs"
  return none

/-- The plan of `m`: the one the cache keeps, or else `planSlices`, then kept in the cache, so
that a rerun neither measures the frontier again nor cuts it differently. Also whether the cache
gave it. A plan from the cache is untrusted like a slice value: `u2-run` says so. With a cache, the
run that measures the plan claims it, and the others wait for it (`Claims`), so that runs started
together on one cache share one plan even when its number of slices comes from a timing. -/
def obtainPlan (m : ChunkCert) (cache : Option Cache) (verbose : Bool := true)
    (cl : Claims := {}) : IO (Option Plan × Bool) := do
  let some c := cache | return (← planSlices m verbose, false)
  let q := claimPath (planPath c m)
  let mut seen : Seen := {}
  let mut told := false
  repeat
    if let some p ← readPlan c m false verbose then return (some p, true)
    if ← tryClaim q then
      return ← withClaim q cl do
        -- Read again: another run may have stored the plan and released its claim meanwhile.
        if let some p ← readPlan c m true verbose then return (some p, true)
        let p ← planSlices m verbose
        if let some p := p then
          writeKeyed (planPath c m) (planKey m) (planText p)
        return (p, false)
    let some s ← claimOf q | continue
    let (seen', stale) := seen.see 0 s (← IO.monoMsNow) cl.staleMs
    seen := seen'
    if stale then
      IO.eprintln s!"warning: the claim {q} has not changed for {cl.staleMs / 1000} s; taking it over"
      release q
      seen := {}
      continue
    unless told do
      IO.eprintln s!"waiting for the plan that another run is measuring (its claim {q})"
      told := true
    IO.sleep cl.pollMs.toUInt32
  return (← planSlices m verbose, false)

/-- The key line of the slice `(a, n)` of the jobs of `splits` with the settings `m`. -/
def sliceKey (m : ChunkCert) (splits : List (List Nat)) (njobs a n : Nat) : String :=
  s!"u2 slice fuel {m.fuel} E {u2Thresh m.R m.t} Ed {u2Thresh m.R m.td} R {m.R} splits {splitsId splits} jobs {njobs} range {a} {n}"

/-- The file of the slice with the key `key`. -/
def slicePath (c : Cache) (R : Nat) (key : String) : System.FilePath :=
  c.dir / s!"slice-R{R}-{hexOf (hash key).toNat}.txt"

/-- The tally of the slice with the key `key` in the cache, if it holds one; a bad file is reported
when `warn`. -/
def readSlice (c : Cache) (R : Nat) (key : String) (warn : Bool := true) : IO (Option Tally) := do
  let p := slicePath c R key
  let some s ← readKeyed p key warn | return none
  match natsOf (s.dropSuffix "\n").toString with
  | some [h, u, x, l, d, tn, dn] => return some ⟨h, u, x, l, d, tn, dn⟩
  | _ =>
    if warn then warnCache p "does not hold a tally"
    return none

/-- Stores the tally `x` of the slice with the key `key`. -/
def writeSlice (c : Cache) (R : Nat) (key : String) (x : Tally) : IO Unit :=
  writeKeyed (slicePath c R key) key
    s!"{x.halt} {x.undec} {x.text} {x.dlo} {x.dhi} {x.tnodes} {x.dnodes}\n"

/-- The tallies of the slices of the cut `cuts` of the `njobs` jobs of `splits` that the cache
holds. -/
def cachedSlices (m : ChunkCert) (c : Cache) (splits : List (List Nat)) (njobs : Nat)
    (cuts : Array (Nat × Nat)) : IO (Array (Option Tally)) :=
  cuts.mapM fun (a, n) => readSlice c m.R (sliceKey m splits njobs a n)

/-- What a look at the slices that other runs claimed found. -/
structure Polled where
  /-- The slices stored meanwhile, with their tallies. -/
  done : List (Nat × Tally) := []
  /-- The slices whose claim is gone, or was stale and is removed: to claim and compute. -/
  free : List Nat := []
  /-- The slices still claimed. -/
  wait : List Nat := []
  /-- The claims seen. -/
  seen : Seen

/-- Looks at the slices `awaited`, claimed by other runs: slice `i` has the key `key i`. -/
def pollClaims (c : Cache) (R : Nat) (key : Nat → String) (awaited : List Nat) (seen : Seen)
    (cl : Claims) : IO Polled := do
  let mut out : Polled := { seen }
  for i in awaited do
    if let some x ← readSlice c R (key i) false then
      out := { out with done := out.done ++ [(i, x)], seen := out.seen.erase i }
      continue
    let q := claimPath (slicePath c R (key i))
    match ← claimOf q with
    | none => out := { out with free := out.free ++ [i], seen := out.seen.erase i }
    | some s =>
      let (seen, stale) := out.seen.see i s (← IO.monoMsNow) cl.staleMs
      if stale then
        IO.eprintln s!"warning: the claim {q} has not changed for {cl.staleMs / 1000} s; taking the slice over"
        release q
        out := { out with free := out.free ++ [i], seen := seen.erase i }
      else out := { out with wait := out.wait ++ [i], seen }
  return out

/-! ### The run -/

/-- A run: the call `u2RunSliced fuel (u2Thresh R t) (u2Thresh R td) R splits cuts` of the
settings and a plan. `runSlices` computes with these fields and `RunCall.text` prints them, so the
printed call is the one computed. -/
structure RunCall extends ChunkCert where
  /-- The share of the plan's frontier: `splits` is `u2ChunkSplits fuel R t td share` when the
  plan was computed here (`measuredFrontier`). -/
  share : Nat
  /-- The frontier. -/
  splits : List (List Nat)
  /-- The slices `(start, count)`. -/
  cuts : List (Nat × Nat)

/-- The run of the settings `m` on the plan `p`. -/
def RunCall.of (m : ChunkCert) (p : Plan) : RunCall :=
  { m with share := p.share, splits := p.splits, cuts := p.cuts.toList }

/-- The call of `u2JobsFrom` whose bounds `Ω_U2_bounds_jobs` gives, with the weights of the run's
`u2RunSliced` (`u2RunSliced_eq`), as `omega u2-run` prints it. -/
def RunCall.text (k : RunCall) : String :=
  s!"u2JobsFrom {k.fuel} (u2Thresh {k.R} {k.t}) (u2Thresh {k.R} {k.td}) {k.R} (u2ChunkSplits {k.fuel} {k.R} {k.t} {k.td} {k.share}) 0"

/-- How a run of `runSlices` ended. -/
inductive RunEnd where
  /-- Every slice is done: the value of `u2RunSliced` on the run's call. -/
  | done (x : Tally)
  /-- The time budget ran out with slices missing; those done are in the cache. -/
  | stopped (done total : Nat)

/-- The slices that `runSlices` computes at a time: while the last jobs of one slice run, the
jobs of the next ones keep the other threads busy. -/
def inFlight : Nat := 3

/-- The value of the run `k`, and how many slices the cache gave and how many were computed here.
The IO only schedules and caches; the value is pure. Slice `i`, the cut `k.cuts[i]`, has the value
`vals[i]`: the one read from the cache, or else `u2SliceValueOf` of its range, computed in a task
of its own, `inFlight` at a time, whose jobs share the thread pool, and stored in the cache as soon
as it is done. The value is `u2RunSlicedOf` of the jobs, the cut and `vals`: by `u2RunSlicedOf_eq`
that is `u2RunSliced` with the cache's values as its cached ones, and with no cache, by
`u2RunSlicedOf_computed`, `u2RunSliced … (fun _ _ => none)` of `Ω_U2_bounds_sliced`.

With `deadline` (monotonic ms), it starts no slice after it, except one when it has started none,
so that each run makes progress; the slices still running then, at most `inFlight`, are finished
and stored, and it stops (`RunEnd.stopped`) without summing. If storing a slice fails, it starts no
more slices, finishes and stores the ones running, and then throws the first error. `progress`
prints the slices done.

With a cache, it claims each slice before computing it (`Claims`): a slice that another run
claimed is skipped, and looked for every `cl.pollMs` until that run stores it, which counts as
read from the cache, or its claim goes away or is stale, and then it is claimed and computed here.
With the deadline past, it waits for no claimed slice. -/
def runSlices (k : RunCall) (cache : Option Cache) (progress : Bool)
    (deadline : Option Nat := none) (cl : Claims := {}) : IO (RunEnd × Nat × Nat) := do
  let E := u2Thresh k.R k.t
  let Ed := u2Thresh k.R k.td
  let jobs := u2Jobs k.splits k.R
  let njobs := jobs.length
  let cuts := k.cuts.toArray
  unless Tiles k.cuts 0 njobs do throw (IO.userError "the slices do not cut the jobs")
  let key (i : Nat) := sliceKey k.toChunkCert k.splits njobs cuts[i]!.1 cuts[i]!.2
  let read ← match cache with
    | some c => cachedSlices k.toChunkCert c k.splits njobs cuts
    | none => pure (cuts.map fun _ => none)
  let mut cached := (read.filter (·.isSome)).size
  let total := cuts.size
  if progress && cached > 0 then
    IO.println s!"{cached} of {total} slices from the cache"
    (← IO.getStdout).flush
  let mut vals := read
  let mut todo := (List.range total).filter fun i => read[i]!.isNone
  let mut running : List (Nat × Task Tally) := []
  let mut started := 0
  let mut err : Option IO.Error := none
  let mut awaited : List Nat := []
  let mut seen : Seen := {}
  let mut told := false
  let mut tick : Option (Task (Except IO.Error Unit)) := none
  let beats ← IO.mkRef ([] : List (Nat × Beat))
  try
    repeat
      while running.length < inFlight && err.isNone do
        let i :: rest := todo | break
        if let some d := deadline then
          if started > 0 && (← IO.monoMsNow) ≥ d then break
        todo := rest
        if let some c := cache then
          let q := claimPath (slicePath c k.R (key i))
          unless ← tryClaim q do
            awaited := awaited ++ [i]
            continue
          -- Read again: another run may have stored the slice and released its claim meanwhile.
          if let some x ← readSlice c k.R (key i) false then
            release q
            vals := vals.set! i (some x)
            cached := cached + 1
            continue
          let b ← startBeat q cl
          beats.modify ((i, b) :: ·)
        let (a, n) := cuts[i]!
        let t := Task.spawn (prio := .dedicated) fun _ => u2SliceValueOf k.fuel E Ed jobs a n
        running := running ++ [(i, t)]
        started := started + 1
      let some c := cache | do
        -- No cache: wait for the next slice.
        let r :: rs := running | break
        let (i, x) ← IO.waitAny ((r :: rs).map fun (i, t) => t.map (sync := true) fun x => (i, x))
          (by simp)
        running := running.filter (·.1 != i)
        vals := vals.set! i (some x)
        if progress then
          IO.println s!"  slice {i} done: {(vals.filter (·.isSome)).size} of {total}"
          (← IO.getStdout).flush
      let now ← IO.monoMsNow
      let past := deadline.any (now ≥ ·)
      if running.isEmpty && (awaited.isEmpty || err.isSome || past) then break
      if progress && !told && running.isEmpty then
        IO.println s!"  waiting for {awaited.length} slices that other runs claimed"
        (← IO.getStdout).flush
        told := true
      -- The next slice done here, or `none` when it is time to look at the claimed slices.
      let t ← match tick with
        | some t => if ← IO.hasFinished t then timer cl.pollMs else pure t
        | none => timer cl.pollMs
      tick := some t
      let wake := t.map (sync := true) fun _ => (none : Option (Nat × Tally))
      let next ← IO.waitAny
        (running.map (fun (i, t) => t.map (sync := true) fun x => some (i, x)) ++ [wake])
        (by simp)
      match next with
      | some (i, x) =>
        running := running.filter (·.1 != i)
        vals := vals.set! i (some x)
        let q := claimPath (slicePath c k.R (key i))
        for (j, b) in ← beats.get do
          if j == i then b.finish
        beats.modify (·.filter (·.1 != i))
        try writeSlice c k.R (key i) x
        catch e =>
          IO.eprintln s!"error: slice {i} is done but not stored in the cache: {e}"
          if err.isNone then err := some e
        release q
        if progress then
          IO.println s!"  slice {i} done: {(vals.filter (·.isSome)).size} of {total}"
          (← IO.getStdout).flush
      | none =>
        tick := none
        let p ← pollClaims c k.R key awaited seen cl
        seen := p.seen
        awaited := p.wait
        todo := p.free ++ todo
        for (i, x) in p.done do
          vals := vals.set! i (some x)
          cached := cached + 1
          if progress then
            IO.println s!"  slice {i} stored by another run: {(vals.filter (·.isSome)).size} of {total}"
            (← IO.getStdout).flush
  finally
    if let some t := tick then IO.cancel t
    for (i, b) in ← beats.get do
      b.finish
      if let some c := cache then release (claimPath (slicePath c k.R (key i)))
  if let some e := err then throw e
  let some vs := vals.mapM id | return (.stopped (vals.filter (·.isSome)).size total, cached, started)
  let some x := u2RunSlicedOf jobs k.cuts vs.toList
    | throw (IO.userError "the slices do not cut the jobs")
  return (.done x, cached, started)

end Chaitin.U2.Run
