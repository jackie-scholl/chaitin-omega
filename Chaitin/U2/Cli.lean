module

public import Chaitin.U2.Count
public import Chaitin.U2.Paper
public import Chaitin.U2.Run
public import Chaitin.U2.ChunkGen

/-!
The commands of `omega` that print the halting counts, run the proved bounds and write the chunked
certificates: the table `commands`, which `Chaitin.U2.Commands` joins with those of the other
command modules into the table of `omega` (`Main.lean`). `omega help` lists them all with their
arguments.

* `u2-table [maxBits] [fuel]` prints the exact halting counts of U2
  (`Chaitin.U2.countU2`, proved by `countU2_halts` and `countU2_exactBelow`) next to Table 2 of
  Calude & Dinneen (2007) (`Chaitin.U2.u2Paper`), and the binary digits of the partial sums `Ω^k_{U2}`.
* `u2-best R [t] [td] [fuel]` prints the bounds of the combined
  explorer (`Chaitin.U2.u2Tally`, `Ω_U2_bounds`) with depth at most `R`: a text prefix
  stops when its open mass is below `2^{-t}`, a data prefix when it is below `2^{-td}`.
* `u2-run R [t] [td] [fuel] [--slices k] [--cache DIR] [--seconds S]` runs the proved bounds function
  `u2RunSliced` on the frontier and slices of `u2-chunks-best`, with its jobs evaluated in parallel
  (`Ω_U2_bounds_jobs` and `u2RunSliced_eq` in `Chaitin.U2.ParRun`), keeping the plan and each
  finished slice in a cache (`Chaitin.U2.Run`), and with a budget stops early to resume later.
* `u2-chunks-best R [t] [td] [fuel] [--slices k] [--root DIR] [--module M]` writes a chunked
  certificate for the job value `u2JobVal` (`Chaitin.U2.ChunkGen`) without computing it, for
  `lake build` to compute once (`Chaitin.U2.SliceCmd`); `u2-estimate-best R [t] [td] [fuel]
  [--samples n]` (`Chaitin.U2.Estimate`) estimates its cost and result from sampled runs
  (untrusted).
* `u2-cache-gc [--cache DIR] [--delete yes]` lists, and with `--delete yes` removes, what no run
  of this code needs in the cache (`gcCache`).

The diagnostic commands (untrusted) are in their own modules: `u2-hfrac` in `Chaitin.U2.HaltFrac`,
`u2-gap` in `Chaitin.U2.Gap`, `u2-compare` in `Chaitin.U2.Compare`, `u2-study` and
`u2-study-time` in `Chaitin.U2.Study`, and `u2-sample` in `Chaitin.U2.Sample`. The assembler
`u2-asm` is in `Chaitin.U2.AsmCmd`, and the debugger `u2-dbg` in `Chaitin.U2.DbgCmd`.
-/

@[expose] public section

namespace Chaitin.U2.Cli

open Chaitin.Cli Chaitin.U2.ChunkGen Chaitin.U2.Run

/-! ### `u2-table` -/

/-- Prints the halting counts of U2 per length up to `maxLen` bits next to Table 2, and the
partial sums `Ω^k_U2` in binary. -/
def u2Table (maxLen fuel : Nat) : IO Unit := do
  let r := countU2 maxLen fuel
  IO.println s!"bits  halting  Table2  unknown(fuel {fuel})  Ω^k_U2"
  let mut total := 1
  for k in [1:maxLen + 1] do
    total := 2 * total + r.halts[k]!
    let p := u2Paper.getD k 0
    let mark := if k ≤ 61 && p != r.halts[k]! then "  MISMATCH" else ""
    IO.println s!"{k}  {r.halts[k]!}  {p}  {r.unknown[k]!}  0.{(Nat.toDigits 2 total).drop 1 |> String.ofList}{mark}"
  IO.println s!"every count below {r.exactBelow} bits is exact"
  IO.println s!"most `=` executions in a halting run: {r.maxEqs} ({r.maxEqsWord})"
  unless r.long.isEmpty do
    IO.println s!"halting words with more than {longEqs} `=` executions: {r.long}"
  unless r.samples.isEmpty do
    IO.println s!"undecided samples: {r.samples}"

/-! ### `u2-best` and `u2-run` -/

/-- The bounds of a combined tally in units of `2^{-R}`, its gap, nodes and precision. -/
def printTally (R fuel : Nat) (x : Tally) (ms : Nat) : IO Unit := do
  let lo := x.lo potD
  let hi := x.hi potD
  IO.println s!"{lo} / 2^{R} ≤ Ω_U2 ≤ {hi} / 2^{R}   ({ms} ms)"
  let up (n : Nat) := (n + potD - 1) / potD
  IO.println s!"  gap {hi - lo} / 2^{R}: open text and data leaves {up x.chargeWidth} (open text above {up x.text}), undecided after {fuel} steps {x.undec}"
  IO.println s!"  nodes: text {x.tnodes}, data {x.dnodes}"
  IO.println (sharedLine R lo hi)

/-- Prints the bounds of the combined explorer `u2Tally` at depth `R`. -/
def u2BestCmd (R t td fuel : Nat) : IO Unit := do
  let (x, ms) ← timed (·.halt == 0) fun _ => u2Tally fuel R (u2Thresh R t) (u2Thresh R td)
  printTally R fuel x ms

/-- The proved program, run: `u2RunSliced` on the frontier `u2ChunkSplits fuel R t td share` and
the cut into slices of `u2-chunks-best R t td` with `--slices slices` (`obtainPlan`), each slice
valued by `u2SliceValue` with its jobs in parallel (`runSlices`). `u2RunSliced_eq` proves its
weights those of `u2JobsFrom … 0`, so that `Ω_U2_bounds_jobs` (or `Ω_U2_bounds_sliced`) proves that its `lo` and
`hi` bound `Ω_U2` when the plan and every slice are computed here. With the cache `cache` (a
directory, or `none`) it keeps the plan and each finished slice and reads the ones kept before, so
that an interrupted run resumes; what it reads is untrusted, and the output says so. With a budget
`seconds` (or `none`), it starts no slice after that many seconds (but one, if it has started
none), finishes the slices still running then, at most `inFlight` (3), and exits with
`exitStopped` (3): a rerun resumes. The bounds and the call it prints are those of the same
`RunCall`. -/
def u2RunCmd (R t td fuel slices : Nat) (cache seconds : String) : IO UInt32 := do
  let m : ChunkCert := ⟨"", fuel, R, t, td, slices⟩
  let t0 ← IO.monoMsNow
  let budget ← if seconds == "none" then pure none else
    match seconds.toNat? with
    | some s => pure (some (t0 + 1000 * s))
    | none => throw (IO.userError s!"--seconds takes a number of seconds or `none`, not {seconds}")
  let c ← openCache cache
  if budget.isSome && c.isNone then throw (IO.userError "--seconds needs a cache to resume from")
  let (some p, planCached) ← obtainPlan m c false | throw (IO.userError "no frontier")
  let k := RunCall.of m p
  let dir := (c.map (·.dir.toString)).getD ""
  IO.println s!"{p.costs.size} jobs in {k.cuts.length} slices{if planCached then s!" (the plan from the cache {dir})" else ""}"
  (← IO.getStdout).flush
  let (e, cached, _) ← runSlices k c true budget
  let x ← match e with
    | .done x => pure x
    | .stopped done total =>
      IO.println s!"stopped after the budget of {seconds} s: {done} of {total} slices done and in the cache {dir}; rerun to resume"
      return exitStopped
  printTally k.R k.fuel x ((← IO.monoMsNow) - t0)
  if cached == 0 && !planCached then
    IO.println s!"  by Ω_U2_bounds_jobs (in Chaitin.U2) on {k.text}, with Lean {Lean.versionString}"
  else
    let what := if planCached then s!"the plan (frontier and cut) and {cached} of {k.cuts.length} slices" else s!"{cached} of {k.cuts.length} slices"
    IO.println s!"  {what} from the cache {dir} (untrusted: values read from disk){if cached < k.cuts.length then ", the rest computed here" else ""}"
    IO.println s!"  these are the bounds of Ω_U2_bounds_jobs (in Chaitin.U2) on {k.text}, with Lean {Lean.versionString}, if the cached values are right"
  return 0

/-! ### `u2-chunks-best` -/

/-- Write the chunked certificate `m.full` (root module `m.rootModule`) under `root`: the frontier
and its cut into slices of similar cost of `obtainPlan` (`planSlices`, or the plan kept in the
cache `cache`, a directory or `none`). It computes no slice value: building the certificate
computes each slice once (`u2_slice%`), Lake builds the slices in parallel and keeps the finished
ones in their `.olean`s. Running it again with the same arguments keeps the frontier and the cuts
and rewrites no unchanged file, so the next build computes only the slices that are missing. When
the cache holds every slice (from `u2-run` with the same settings), it prints the bounds that the
build will give (untrusted). -/
def chunksWith (m : ChunkCert) (root : System.FilePath) (cache : String) : IO UInt32 := do
  let dir := root / m.dir
  let jobsPath := dir / "Jobs.lean"
  IO.FS.createDirAll dir
  let c ← openCache cache
  let plan ← if ← jobsPath.pathExists then pure (parseJobs m (← IO.FS.readFile jobsPath))
    else pure none
  let (splits, cuts) ← match plan with
    | some p =>
      IO.println s!"keeping the frontier of {m.full}: {p.1.length} split prefixes, {p.2.size} slices"
      pure p
    | none => do
      let (some p, _) ← obtainPlan m c | throw (IO.userError "no frontier")
      let total := p.costs.foldl (· + ·) 0
      let sliceCost (s : Nat × Nat) := (p.costs.extract s.1 (s.1 + s.2)).foldl (· + ·) 0
      let mx := p.cuts.foldl (fun m s => max m (sliceCost s)) 0
      IO.println s!"{p.cuts.size} slices; the largest has {mx * 1000 / max total 1 / 10}% of the cost"
      for e in ← dir.readDir do
        if e.fileName.startsWith "C" && e.fileName.endsWith ".lean" then IO.FS.removeFile e.path
      pure (p.splits, p.cuts)
  for (p, s) in certFiles m splits cuts do
    writeIfChanged (root / p) s
  IO.println s!"wrote {dir}/: {cuts.size} slices of {(u2Jobs splits m.R).length} jobs and the root {m.topPath.fileName.getD ""}"
  IO.println s!"build with `lake build {m.rootModule}`: it computes each slice once, keeps the finished ones, and prints the bounds"
  if let some c := c then
    let vals ← cachedSlices m c splits (u2Jobs splits m.R).length cuts
    if vals.all (·.isSome) then
      let x := vals.foldl (fun s v => s + v.getD 0) 0
      IO.println s!"the cache {c.dir} holds every slice (from `u2-run`; untrusted), so the build will give"
      IO.println s!"  {x.lo potD} / 2^{m.R} ≤ Ω_U2 ≤ {x.hi potD} / 2^{m.R}"
  return 0

/-! ### `u2-cache-gc` -/

/-- What `gcCache` removes, or would remove, and keeps. -/
structure Gc where
  /-- The files and directories to remove, each with why. -/
  remove : Array (System.FilePath × String) := #[]
  /-- The directories of other code kept, since a run is using them. -/
  busy : Array System.FilePath := #[]

/-- The cleanup of the cache directory `root` for the code `keep` (a subdirectory name): the
subdirectories `lean-*` of other code, and in `keep` the temporary and claim files left over,
older than `staleS` seconds (by the file system's clock: the time of a file written now). A
directory of other code that holds a temporary or claim file younger than that is in use by a run,
and kept. With `delete` it removes them. -/
def gcCache (root : System.FilePath) (keep : String) (staleS : Nat) (delete : Bool) : IO Gc := do
  let probe := root / s!"gc-{← IO.Process.getPID}.probe"
  IO.FS.writeFile probe ""
  let now := (← probe.metadata).modified.sec
  IO.FS.removeFile probe
  let leftover (f : String) := f.endsWith ".tmp" || f.endsWith ".claim"
  let old (p : System.FilePath) : IO Bool := do
    try return now - (← p.metadata).modified.sec ≥ staleS catch _ => return false
  let mut gc : Gc := {}
  for e in ← root.readDir do
    unless ← e.path.isDir do continue
    if e.fileName == keep then
      for f in ← e.path.readDir do
        if leftover f.fileName && (← old f.path) then
          gc := { gc with remove := gc.remove.push (f.path, s!"left over, older than {staleS} s") }
    else if e.fileName.startsWith "lean-" then
      let busy ← (← e.path.readDir).anyM fun f => do
        return leftover f.fileName && !(← old f.path)
      if busy then gc := { gc with busy := gc.busy.push e.path }
      else gc := { gc with remove := gc.remove.push (e.path, "the cache of other code") }
  if delete then
    for (p, _) in gc.remove do
      try (if ← p.isDir then IO.FS.removeDirAll p else IO.FS.removeFile p) catch _ => pure ()
  return gc

/-- Prints what `gcCache` removes from the cache `cache` (the cache of this code is `codeKey`), and
removes it only with `delete = "yes"`. -/
def u2CacheGcCmd (cache delete : String) : IO UInt32 := do
  let del ← match delete with
    | "yes" => pure true
    | "no" => pure false
    | _ =>
      IO.eprintln s!"omega u2-cache-gc: --delete takes yes or no, not {delete}"
      return exitUsage
  let root : System.FilePath := cache
  unless ← root.isDir do
    IO.println s!"no cache directory {root}"
    return 0
  let staleS := ({} : Claims).staleMs / 1000
  let gc ← gcCache root codeKey staleS del
  for p in gc.busy do
    IO.println s!"keeping {p}: a run is using it (a claim or temporary file younger than {staleS} s)"
  for (p, why) in gc.remove do
    IO.println s!"{if del then "removed" else "would remove"} {p} ({why})"
  if gc.remove.isEmpty then IO.println s!"nothing to remove in {root} (this code's cache is {codeKey})"
  else unless del do IO.println "rerun with --delete yes to remove these"
  return 0

/-! ### The command table -/

/-- The commands of this module. -/
def commands : List Command := [
  { names := ["u2-table"], params := [opt "maxBits" "50", opt "fuel" "10000"]
    help := "halting counts of U2 per length, next to Table 2 of the paper"
    run := fun a => ok (u2Table (a.nat 0) (a.nat 1)) },
  { names := ["u2-best"]
    params := [req "R", opt "t" "R", opt "td" "0", opt "fuel" "1000"]
    help := "bounds of the combined explorer, depth ≤ R, text stopping below 2^-t, data below 2^-td"
    run := fun a => ok (u2BestCmd (a.nat 0) (a.nat 1) (a.nat 2) (a.nat 3)) },
  { names := ["u2-run"]
    params := [req "R", opt "t" "R", opt "td" "0", opt "fuel" "1000"]
    flags := [opt "slices" "0", opt "cache" defaultCache .str, opt "seconds" "none" .str]
    help := s!"the proved bounds function u2RunSliced on the slices of u2-chunks-best, in parallel; the plan and finished slices go to the cache (`none`: no cache), and a rerun computes only the missing ones; with --seconds S it starts no slice after S seconds (but one, if it has started none), finishes the up to {inFlight} still running, and exits with {exitStopped}"
    run := fun a => u2RunCmd (a.nat 0) (a.nat 1) (a.nat 2) (a.nat 3) (a.nat 4) (a.str 5) (a.str 6) },
  { names := ["u2-chunks-best"]
    params := [req "R", opt "t" "R", opt "td" "0", opt "fuel" "1000"]
    flags := [opt "slices" "0", opt "cache" defaultCache .str, opt "root" "." .str,
      opt "module" "Certificates.Chunks" .str]
    help := "write the chunked certificate <module>.B<R>T<t>D<td> under the directory root, slices of about a minute when --slices is 0; lake build <module>.B<R>T<t>D<td>.Total computes it"
    run := fun a =>
      chunksWith ⟨a.str 7, a.nat 3, a.nat 0, a.nat 1, a.nat 2, a.nat 4⟩ (a.str 6) (a.str 5) },
  { names := ["u2-cache-gc"], params := []
    flags := [opt "cache" defaultCache .str, opt "delete" "no" .str]
    help := s!"list what no run of this code needs in the cache: the directories of other code, and its own temporary and claim files left for {({} : Claims).staleMs / 1000} s; --delete yes removes them"
    run := fun a => u2CacheGcCmd (a.str 0) (a.str 1) }]

end Chaitin.U2.Cli
