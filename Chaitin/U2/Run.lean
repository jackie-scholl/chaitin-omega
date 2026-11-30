module

public import Chaitin.U2.ParRun
public import Chaitin.U2.ChunkGen

/-!
The plan and the slice cache that `omega u2-run` and `omega u2-chunks-best` share.

A plan is the frontier `u2ChunkSplits fuel R t td share` and its cut into slices of similar cost
(`cutSlices` of each job's share of the `proxyCost` of its measured ancestor, `Measured`). With a
number of slices given, the plan is a function of the settings; with `slices = 0`, `planSlices` picks the share and the number of slices from a
timed prediction, and the cache keeps that choice, so that a rerun has the same plan.

The cache is a directory of small text files, one per finished slice, holding its `Tally` under
a key line that names everything the value depends on: the fuel, the thresholds `E` and `Ed`,
the depth, the frontier (its length and hash), the number of jobs, the slice's range, and the code
(the subdirectory `codeId`). Untrusted: a value read from the cache is what a file says, and
`u2-run` says so when it uses one.
-/

@[expose] public section

namespace Chaitin.U2.Cli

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

/-- A measured frontier: the jobs that `refineFrontier` measured, with their `proxyCost` and
nanoseconds, and the frontier after `refineUniform`, each job with the cost and nanoseconds of its
measured ancestor shared out evenly among that ancestor's jobs. -/
structure Measured where
  /-- The measured jobs. -/
  coarse : Array Job
  /-- Their costs and nanoseconds. -/
  cpx : Array (Nat × Nat)
  /-- The final frontier. -/
  splits : List (List Nat)
  /-- Its jobs' shares of the cost. -/
  costs : Array Nat

/-- The frontier `u2ChunkSplits fuel R t td share` of the settings `m`, measured on every hardware
thread (`pool`). `verbose` prints every round. -/
def measuredFrontier (m : ChunkCert) (share : Nat) (verbose : Bool) : IO (Option Measured) := do
  let hw ← hwThreads
  let shift := chunkShift m.R
  let cost := proxyCost m.fuel (u2Thresh m.R m.t) (u2Thresh m.R m.td) shift
  let far := (← IO.monoMsNow) + 1000000000000
  let measure (todo : Array Job) : IO (Option (Array (Nat × Nat))) := do
    let (out, _) ← pool hw todo cost (· == 0) far far
    return out.mapM fun o => o.map fun (ns, c) => (c, ns)
  let report (n total big : Nat) : IO Unit := do
    if verbose then
      IO.println s!"{n} jobs, cost {total} at {m.R - shift} bits; splitting {big}"
      (← IO.getStdout).flush
  let some (sp, coarse, cpx) ← refineFrontier m.R share measure (fun _ => pure true) report
    | return none
  let splits := refineUniform m.R chunkFine sp
  let jobs := (u2Jobs splits m.R).toArray
  let idx : Std.HashMap (List Nat) Nat := Std.HashMap.ofList (coarse.toList.map (·.path) |>.zipIdx)
  let owner (j : Job) : Nat := Id.run do
    for k in (List.range (j.path.length + 1)).reverse do
      if let some i := idx[j.path.take k]? then return i
    return 0
  let owners := jobs.map owner
  let counts := owners.foldl (fun c i => c.modify i (· + 1)) (coarse.map fun _ => 0)
  let costs := owners.map fun i => cpx[i]!.1 / max 1 counts[i]!
  return some { coarse, cpx, splits, costs }

/-- The plan of `share` with `k` slices. -/
def planOf (m : ChunkCert) (share k : Nat) (verbose : Bool) : IO (Option Plan) := do
  let some f ← measuredFrontier m share verbose | return none
  return some { share, splits := f.splits, costs := f.costs, cuts := cutSlices f.costs k }

/-- The plan of `u2-chunks-best`: `m.slices` slices for the share `m.slices`, or with
`m.slices = 0` enough that each slice's predicted time on one core is about `sliceSecs`, for the
share 32 or, with more than 32 slices, for the share of the first prediction. The prediction
(untrusted) is the time of the jobs `chunkShift R` bits short times the growth of their cost from
twice as many bits short. -/
def planSlices (m : ChunkCert) (verbose : Bool := true) : IO (Option Plan) := do
  if m.slices != 0 then return ← planOf m m.slices m.slices verbose
  let shift := chunkShift m.R
  let predict (f : Measured) : IO Nat := do
    let (jobs, px) := (f.coarse, f.cpx)
    let c1 := px.foldl (· + ·.1) 0
    let far := proxyCost m.fuel (u2Thresh m.R m.t) (u2Thresh m.R m.td) (2 * shift)
    let c2 := (parMap far jobs.toList).foldl (· + ·) 0
    let g := c1.toFloat / (max 1 c2).toFloat
    let ns := px.map (·.2)
    let cpu := (ns.foldl (· + ·) 0).toFloat * g / 1e9
    let k := max 1 (cpu / sliceSecs).ceil.toUInt64.toNat
    let big := (ns.foldl max 0).toFloat * g / 1e9
    if verbose then
      IO.println s!"predicted CPU time {fmtF cpu 1} s (the jobs at {m.R - shift} bits times their growth {fmtF g 2} from {m.R - 2 * shift} bits; untrusted, `u2-estimate-best` measures it): {k} slices of about {fmtF (cpu / k.toFloat) 1} s; the largest measured job about {fmtF big 1} s"
    return k
  let some f ← measuredFrontier m 32 verbose | return none
  let k ← predict f
  let (share, f) ← if k ≤ 32 then pure (32, f) else do
    let some f ← measuredFrontier m k verbose | return none
    pure (k, f)
  let k ← if share == 32 then pure k else predict f
  return some { share, splits := f.splits, costs := f.costs, cuts := cutSlices f.costs k }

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

/-- Writes `s` to `p` through a temporary file, so that an interrupted write leaves no partial
file. -/
def writeAtomic (p : System.FilePath) (s : String) : IO Unit := do
  let tmp : System.FilePath := ⟨p.toString ++ ".tmp"⟩
  IO.FS.writeFile tmp s
  IO.FS.rename tmp p

/-- The text of the file at `p` after the line `key`, if it exists and starts with that line. -/
def readKeyed (p : System.FilePath) (key : String) : IO (Option String) := do
  unless ← p.pathExists do return none
  match (← IO.FS.readFile p).splitOn "\n" with
  | k :: rest => return if k == key then some ("\n".intercalate rest) else none
  | [] => return none

/-- The key line of the plan of the settings `m` (with `m.slices = 0`). -/
def planKey (m : ChunkCert) : String :=
  s!"u2 plan R {m.R} t {m.t} td {m.td} fuel {m.fuel} slices {m.slices}"

/-- The file of the plan of the settings `m`. -/
def planPath (c : Cache) (m : ChunkCert) : System.FilePath :=
  c.dir / s!"plan-R{m.R}T{m.t}D{m.td}F{m.fuel}S{m.slices}.txt"

/-- The plan of `m`: with `m.slices = 0` and a cache, the share and the number of slices that the
cache keeps (or `planSlices`, then kept), else `planSlices`. Also whether the cache gave it. -/
def obtainPlan (m : ChunkCert) (cache : Option Cache) (verbose : Bool := true) :
    IO (Option Plan × Bool) := do
  let some c := cache | return (← planSlices m verbose, false)
  if m.slices != 0 then return (← planSlices m verbose, false)
  if let some s ← readKeyed (planPath c m) (planKey m) then
    if let [share, k] := numsOf s then
      if verbose then
        IO.println s!"the plan from the cache: the frontier for the share {share}, {k} slices"
      return (← planOf m share k verbose, true)
  let p ← planSlices m verbose
  if let some p := p then
    writeAtomic (planPath c m) s!"{planKey m}\n{p.share} {p.cuts.size}\n"
  return (p, false)

/-- The key line of the slice `(a, n)` of the jobs of `splits` with the settings `m`. -/
def sliceKey (m : ChunkCert) (splits : List (List Nat)) (njobs a n : Nat) : String :=
  s!"u2 slice fuel {m.fuel} E {u2Thresh m.R m.t} Ed {u2Thresh m.R m.td} R {m.R} splits {splits.length} {hexOf (hash splits).toNat} jobs {njobs} range {a} {n}"

/-- The file of the slice with the key `key`. -/
def slicePath (c : Cache) (R : Nat) (key : String) : System.FilePath :=
  c.dir / s!"slice-R{R}-{hexOf (hash key).toNat}.txt"

/-- The tally of the slice with the key `key` in the cache, if it holds one. -/
def readSlice (c : Cache) (R : Nat) (key : String) : IO (Option Tally) := do
  let some s ← readKeyed (slicePath c R key) key | return none
  match numsOf s with
  | [h, u, x, l, d, tn, dn] => return some ⟨h, u, x, l, d, tn, dn⟩
  | _ => return none

/-- Stores the tally `x` of the slice with the key `key`. -/
def writeSlice (c : Cache) (R : Nat) (key : String) (x : Tally) : IO Unit :=
  writeAtomic (slicePath c R key)
    s!"{key}\n{x.halt} {x.undec} {x.text} {x.dlo} {x.dhi} {x.tnodes} {x.dnodes}\n"

/-- The tallies of the slices of the cut `cuts` of the `njobs` jobs of `splits` that the cache
holds. -/
def cachedSlices (m : ChunkCert) (c : Cache) (splits : List (List Nat)) (njobs : Nat)
    (cuts : Array (Nat × Nat)) : IO (Array (Option Tally)) :=
  cuts.mapM fun (a, n) => readSlice c m.R (sliceKey m splits njobs a n)

/-! ### The run -/

/-- The value of every slice of the plan `p`, in the order of the cut, summed, and how many of
them the cache gave. Each missing slice, in turn, is `u2SliceValue`: its jobs valued in parallel
heaviest first and summed (its weights are its `u2ChunkSum`, `u2SliceValue_eq`), stored in the
cache as soon as it is done. The cut tiles the jobs (`Tiles`), so the weights of the sum are
`u2JobsFrom … 0` (`u2JobsFrom_tiles`) when no slice came from the cache. `progress` prints the
slices done. -/
def runSlices (m : ChunkCert) (cache : Option Cache) (p : Plan) (progress : Bool) :
    IO (Tally × Nat) := do
  let njobs := p.costs.size
  unless Tiles p.cuts.toList 0 njobs do throw (IO.userError "the slices do not cut the jobs")
  let mut vals ← match cache with
    | some c => cachedSlices m c p.splits njobs p.cuts
    | none => pure (p.cuts.map fun _ => none)
  let cached := (vals.filter (·.isSome)).size
  let total := p.cuts.size
  if progress && cached > 0 then
    IO.println s!"{cached} of {total} slices from the cache"
    (← IO.getStdout).flush
  let mut done := cached
  for i in [0:total] do
    if vals[i]!.isSome then continue
    let (a, n) := p.cuts[i]!
    let (x, _) ← timed (·.halt == 0) fun _ =>
      u2SliceValue m.fuel (u2Thresh m.R m.t) (u2Thresh m.R m.td) m.R p.splits a n
    if let some c := cache then writeSlice c m.R (sliceKey m p.splits njobs a n) x
    vals := vals.set! i (some x)
    done := done + 1
    if progress then
      IO.println s!"  slice {i} done: {done} of {total}"
      (← IO.getStdout).flush
  return (vals.foldl (fun s v => s + v.getD 0) 0, cached)

end Chaitin.U2.Cli
