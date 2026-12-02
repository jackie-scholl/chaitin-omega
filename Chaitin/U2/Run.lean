module

public import Chaitin.U2.Frontier
public import Chaitin.U2.ChunkGen

/-!
The plan and the slice cache that `omega u2-run` and `omega u2-chunks-best` share, and the run.

A plan is the frontier `u2ChunkSplits fuel R t td share` and its cut into slices of similar cost
(`cutSlices` of each job's share of the `proxyCost` of its measured ancestor, `Measured`). With a
number of slices given, the plan is a function of the settings. With `slices = 0`, `planSlices`
takes the frontier for the share `autoShare`, still a function of the settings, and picks only the
number of slices from a timed prediction. The cache keeps the plan, so that a rerun has the same
plan without measuring the frontier again or cutting it differently.

The cache is a directory of small text files: the plan, and one file per finished slice holding
its `Tally` under a key line that names everything the value depends on: the fuel, the thresholds
`E` and `Ed`, the depth, the frontier (its length and hash), the number of jobs, the slice's range,
and the code (the subdirectory `codeId`). Each file ends with a check line, a hash of the rest
(`checkLine`), and the plan also states its frontier's length and hash and its number of jobs: a
file that fails these checks, cut short or changed, is treated as missing, with a warning, and
computed again. Each file is written through a temporary file of its own process, so that runs on
the same cache do not collide. Untrusted: what is read from the cache is what a file says, and
`u2-run` says so when it uses any.

The run (`runSlices`) computes `u2RunSliced` (`Chaitin.U2.ParRun`) on the plan, with the slices
read from the cache as its cached values: the thunks of `u2SliceThunks`, forced `inFlight` at a
time and each stored as soon as it is done, summed by `u2RunSlicedOf`.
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

/-- The share of the frontier of `u2-chunks-best` and `u2-run` with `slices = 0`, whatever the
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

/-- The identity of the code that computes the values: the Lean version and a hash of the running
executable. `omega` is linked statically (the Lean runtime and the native code of every module),
so a change to any code or to the toolchain changes its bytes, while the git revision misses
uncommitted edits and is not known to the binary. -/
def codeId : IO String := do
  let bytes ← IO.FS.readBinFile (← IO.appPath)
  return s!"lean-{Lean.versionString}-{hexOf (hash bytes).toNat}"

/-- The default cache directory, under `.lake` (ignored by git). -/
def defaultCache : String := ".lake/omega-cache"

/-- The cache of `spec` (a directory, or `none` for no cache) for the code `code` (by default
`codeId`). -/
def openCache (spec : String) (code : Option String := none) : IO (Option Cache) := do
  if spec == "none" then return none
  let code ← match code with
    | some c => pure c
    | none => codeId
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
file is reported (`warnCache`) and treated as missing. -/
def readKeyed (p : System.FilePath) (key : String) : IO (Option String) := do
  unless ← p.pathExists do return none
  match parseKeyed key (← IO.FS.readFile p) with
  | .ok body => return some body
  | .other => return none
  | .damaged => warnCache p "is cut short or changed (its check line does not match)"; return none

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

/-- The plan of `m`: the one the cache keeps, or else `planSlices`, then kept in the cache, so
that a rerun neither measures the frontier again nor cuts it differently. Also whether the cache
gave it. A plan from the cache is untrusted like a slice value: `u2-run` says so. -/
def obtainPlan (m : ChunkCert) (cache : Option Cache) (verbose : Bool := true) :
    IO (Option Plan × Bool) := do
  let some c := cache | return (← planSlices m verbose, false)
  if let some s ← readKeyed (planPath c m) (planKey m) then
    match parsePlan s with
    | some p =>
      if checkPlan m p then
        if verbose then
          IO.println s!"the plan from the cache: the frontier for the share {p.share}, {p.cuts.size} slices"
        return (some p, true)
      warnCache (planPath c m) "has costs or a cut that do not match the jobs of its frontier"
    | none => warnCache (planPath c m) "does not state its frontier's length, hash and jobs"
  let p ← planSlices m verbose
  if let some p := p then
    writeKeyed (planPath c m) (planKey m) (planText p)
  return (p, false)

/-- The key line of the slice `(a, n)` of the jobs of `splits` with the settings `m`. -/
def sliceKey (m : ChunkCert) (splits : List (List Nat)) (njobs a n : Nat) : String :=
  s!"u2 slice fuel {m.fuel} E {u2Thresh m.R m.t} Ed {u2Thresh m.R m.td} R {m.R} splits {splitsId splits} jobs {njobs} range {a} {n}"

/-- The file of the slice with the key `key`. -/
def slicePath (c : Cache) (R : Nat) (key : String) : System.FilePath :=
  c.dir / s!"slice-R{R}-{hexOf (hash key).toNat}.txt"

/-- The tally of the slice with the key `key` in the cache, if it holds one. -/
def readSlice (c : Cache) (R : Nat) (key : String) : IO (Option Tally) := do
  let p := slicePath c R key
  let some s ← readKeyed p key | return none
  match natsOf (s.dropSuffix "\n").toString with
  | some [h, u, x, l, d, tn, dn] => return some ⟨h, u, x, l, d, tn, dn⟩
  | _ => warnCache p "does not hold a tally"; return none

/-- Stores the tally `x` of the slice with the key `key`. -/
def writeSlice (c : Cache) (R : Nat) (key : String) (x : Tally) : IO Unit :=
  writeKeyed (slicePath c R key) key
    s!"{x.halt} {x.undec} {x.text} {x.dlo} {x.dhi} {x.tnodes} {x.dnodes}\n"

/-- The tallies of the slices of the cut `cuts` of the `njobs` jobs of `splits` that the cache
holds. -/
def cachedSlices (m : ChunkCert) (c : Cache) (splits : List (List Nat)) (njobs : Nat)
    (cuts : Array (Nat × Nat)) : IO (Array (Option Tally)) :=
  cuts.mapM fun (a, n) => readSlice c m.R (sliceKey m splits njobs a n)

/-! ### The run -/

/-- How a run of `runSlices` ended. -/
inductive RunEnd where
  /-- Every slice is done: the value of `u2RunSliced` on the plan. -/
  | done (x : Tally)
  /-- The time budget ran out with slices missing; those done are in the cache. -/
  | stopped (done total : Nat)

/-- The slices that `runSlices` computes at a time: while the last jobs of one slice run, the
jobs of the next ones keep the other threads busy. -/
def inFlight : Nat := 3

/-- The value of the plan `p`: `u2RunSliced` on its splits and cut, with the slices of the cache
as its cached values (`u2RunSliced_eq`), and how many of them the cache gave, and how many were
computed here. It lists the jobs once, and forces the thunks of `u2SliceThunks` in the order of the
cut, each on a thread of its own and `inFlight` at a time, whose jobs share the thread pool; each
slice is stored in the cache as soon as it is done, and then the same thunks are summed by
`u2RunSlicedOf`: that is `u2RunSliced` unfolded. With `deadline` (monotonic ms), it starts no slice
after it, except the first one missing, so that each run makes progress; it then waits for the
slices it started and stops (`RunEnd.stopped`) without summing. `progress` prints the slices
done. -/
def runSlices (m : ChunkCert) (cache : Option Cache) (p : Plan) (progress : Bool)
    (deadline : Option Nat := none) : IO (RunEnd × Nat × Nat) := do
  let cuts := p.cuts.toList
  let jobs := u2Jobs p.splits m.R
  let njobs := jobs.length
  unless Tiles cuts 0 njobs do throw (IO.userError "the slices do not cut the jobs")
  let read ← match cache with
    | some c => cachedSlices m c p.splits njobs p.cuts
    | none => pure (p.cuts.map fun _ => none)
  let tab : Std.HashMap (Nat × Nat) Tally :=
    (p.cuts.zip read).foldl (fun t (c, v) => match v with | some x => t.insert c x | none => t) {}
  let ts := u2SliceThunks m.fuel (u2Thresh m.R m.t) (u2Thresh m.R m.td) jobs cuts
    fun a n => tab[(a, n)]?
  let tsA := ts.toArray
  let cached := (read.filter (·.isSome)).size
  let total := p.cuts.size
  if progress && cached > 0 then
    IO.println s!"{cached} of {total} slices from the cache"
    (← IO.getStdout).flush
  let mut todo := (List.range total).filter fun i => read[i]!.isNone
  let mut running : List (Nat × Task (Except IO.Error Tally)) := []
  let mut started := 0
  let mut done := cached
  repeat
    while running.length < inFlight do
      let i :: rest := todo | break
      if let some d := deadline then
        if started > 0 && (← IO.monoMsNow) ≥ d then break
      let t ← IO.asTask (prio := .dedicated) do
        let (x, _) ← timed (·.halt == 0) fun _ => tsA[i]!.get
        return x
      running := running ++ [(i, t)]
      todo := rest
      started := started + 1
    let e :: es := running | break
    let (i, r) ← IO.waitAny ((e :: es).map fun (i, t) => t.map (sync := true) fun r => (i, r))
      (by simp)
    let x ← IO.ofExcept r
    running := running.filter (·.1 != i)
    let (a, n) := p.cuts[i]!
    if let some c := cache then writeSlice c m.R (sliceKey m p.splits njobs a n) x
    done := done + 1
    if progress then
      IO.println s!"  slice {i} done: {done} of {total}"
      (← IO.getStdout).flush
  unless todo.isEmpty do return (.stopped done total, cached, done - cached)
  let some x := u2RunSlicedOf jobs cuts ts
    | throw (IO.userError "the slices do not cut the jobs")
  return (.done x, cached, done - cached)

end Chaitin.U2.Run
