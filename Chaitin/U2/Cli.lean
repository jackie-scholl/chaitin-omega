import Chaitin.U2.Count
import Chaitin.U2.HeadroomCli
import Chaitin.U2.ChunkGen
import Std.Data.HashMap

/-!
The commands of `omega` (`Main.lean`), on the machine U2; `omega help` lists them, from the table
`commands`.

* `u2-table [maxBits] [fuel]` (or `table`) prints the exact halting counts of U2
  (`Chaitin.U2.countU2`) next to Table 2 of Calude & Dinneen (2007), and the binary digits of the
  partial sums `Ω^k_{U2}`.
* `u2-best R [t] [td] [fuel]` (or `u2-bounds`, `bounds`) prints the bounds of the combined
  explorer (`Chaitin.U2.u2Tally`, `omega2_bounds`) with depth at most `R`: a text prefix
  stops when its open mass is below `2^{-t}`, a data prefix when it is below `2^{-td}`.
* `u2-run R [t] [td] [fuel] [target]` runs the proved bounds function `u2JobsFrom` with its
  jobs evaluated in parallel (`omega2_bounds_jobs`, `u2RunValue_eq`).
* `u2-chunks-best R t td root [slices] [fuel] [module]` writes a chunked certificate for the job
  value `u2JobVal` (`Chaitin.U2.ChunkGen`) without computing it, for `lake build` to compute
  once (`Chaitin.U2.SliceCmd`), and `u2-estimate-best R [t] [td] [samples]
  [threads] [fuel]` estimates its cost and result from sampled runs (untrusted).
* `u2-headroom r extra [top]` and `u2-hfrac L extra` (`Chaitin.U2.Headroom`, untrusted) measure
  how much of the open text charge is real halting mass.
-/

namespace Chaitin.U2.Cli

open Chaitin.Cli Chaitin.U2.ChunkGen

instance : Inhabited PState := ⟨PState.init⟩

/-! ### `u2-table` -/

/-- Table 2 of Calude & Dinneen (2007), halting programs of U2 per length; exact up to 61 bits,
lower bounds from 62 to 84. Index `k` is `k` bits. -/
def u2Paper : Array Nat := #[0,
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0, 4, 0, 0, 0, 10, 72, 0,
  40, 20, 32, 0, 0, 212, 90, 609, 9, 473, 177, 249, 9, 602, 3513, 765, 5325, 1521, 4829, 1669,
  2037, 9304, 9605, 49957, 7947, 65211, 23011, 58313, 16441, 64205, 242163, 153251, 663543,
  263032, 832872, 441577, 819167, 805542, 1235011, 5463760, 2229745, 10462631, 6092344,
  12432992, 4798158, 15074843, 6900489, 9773970, 12471418, 18254686, 11807337, 531661, 879692,
  5976924]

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
  IO.println s!"  gap {hi - lo} / 2^{R}: open text and data leaves {up (x.text + x.dhi - x.dlo)} (open text above {up x.text}), undecided after {fuel} steps {x.undec}"
  IO.println s!"  nodes: text {x.tnodes}, data {x.dnodes}"
  IO.println (sharedLine R lo hi)

/-- Prints the bounds of the combined explorer `u2Tally` at depth `R`. -/
def u2BestCmd (R t td fuel : Nat) : IO Unit := do
  let (x, ms) ← timed (·.halt == 0) fun _ => u2Tally fuel R (u2Thresh R t) (u2Thresh R td)
  printTally R fuel x ms

/-- The parser state after the symbols `p` from `s`. -/
def feedPath : PState → List Nat → Option PState
  | s, [] => some s
  | s, c :: p => (feed s ⟨c % 16, Nat.mod_lt _ (by decide)⟩).bind (feedPath · p)

/-- The job `j` with its parser state rebuilt from its path. A task that values a job from a
shared list should value its fresh copy: the shared states are marked as shared between threads,
so that every reference count change on them, and on the instructions of every program built
from them, is atomic, and contended between the tasks of sibling jobs. -/
def freshJob (j : Job) : Job :=
  match feedPath PState.init j.1 with
  | some s => (j.1, j.2.1, s)
  | none => j

theorem frontier_feedPath (chk : TextCheck) (splits : List (List Nat)) :
    ∀ (b : Nat) (path : List Nat) (s : PState) (j : Job), j ∈ frontier chk splits path b s →
      ∃ q, j.1 = path ++ q ∧ feedPath s q = some j.2.2 := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
  intro path s j h
  have base : j = (path, b, s) → ∃ q, j.1 = path ++ q ∧ feedPath s q = some j.2.2 := by
    rintro rfl
    exact ⟨[], by simp, rfl⟩
  obtain ⟨n, rfl⟩ | hb : (∃ n, b = n + 4) ∨ b < 4 := by
    by_cases h4 : 4 ≤ b
    · exact .inl ⟨b - 4, by omega⟩
    · exact .inr (by omega)
  · rw [frontier] at h
    split at h
    · simp only [List.mem_flatMap] at h
      obtain ⟨c, -, hc⟩ := h
      have hcv : (⟨c.val % 16, Nat.mod_lt _ (by decide)⟩ : Code) = c :=
        Fin.ext (Nat.mod_eq_of_lt c.isLt)
      split at hc
      · simp at hc
      · rename_i s' hs'
        split at hc
        · simp only [List.mem_singleton] at hc
          subst hc
          exact ⟨[c.val], by simp, by simp [feedPath, hcv, hs']⟩
        · split at hc
          · simp at hc
          · obtain ⟨q, hq, hf⟩ := ih n (by omega) _ _ _ hc
            exact ⟨c.val :: q, by simp [hq], by simp [feedPath, hcv, hs', hf]⟩
    · exact base (List.mem_singleton.mp h)
  · have : frontier chk splits path b s = [(path, b, s)] := by
      match b, hb with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp [frontier]
    rw [this] at h
    exact base (List.mem_singleton.mp h)

theorem freshJob_of_mem {splits : List (List Nat)} {R : Nat} {j : Job}
    (h : j ∈ u2Jobs splits R) : freshJob j = j := by
  obtain ⟨q, hq, hf⟩ := frontier_feedPath _ _ _ _ _ _ h
  simp only [List.nil_append] at hq
  unfold freshJob
  rw [hq, hf, ← hq]

/-- What `u2-run` computes: the value of every job, in parallel, each on its fresh copy
(`freshJob`), summed as `u2JobsFrom` sums them. -/
def u2RunValue (fuel E Ed R : Nat) (splits : List (List Nat)) : Tally :=
  (parMap (fun j => u2JobVal fuel E Ed (freshJob j)) (u2Jobs splits R)).sum

theorem u2RunValue_eq (fuel E Ed R : Nat) (splits : List (List Nat)) :
    (u2RunValue fuel E Ed R splits).weights = u2JobsFrom fuel E Ed R splits 0 := by
  simp only [u2RunValue, parMap_eq, u2JobsFrom, List.drop_zero]
  congr 2
  exact List.map_congr_left fun j hj => by rw [freshJob_of_mem hj]

/-- The proved program, run: `u2JobsFrom fuel E Ed R splits 0` (the weights of `u2RunValue`, by
`u2RunValue_eq`) with the jobs evaluated in parallel. `omega2_bounds_jobs` proves that its `lo` and `hi` bound
`Ω_U2`. -/
def u2RunCmd (R t td fuel target : Nat) : IO Unit := do
  let splits := runSplits R target
  IO.println s!"{(u2Jobs splits R).length} jobs"
  (← IO.getStdout).flush
  let (x, ms) ← timed (·.halt == 0) fun _ =>
    u2RunValue fuel (u2Thresh R t) (u2Thresh R td) R splits
  printTally R fuel x ms
  IO.println s!"  by omega2_bounds_jobs (in Chaitin.U2) on u2JobsFrom {fuel} (u2Thresh {R} {t}) (u2Thresh {R} {td}) {R} (runSplits {R} {target}) 0, with Lean {Lean.versionString}"

/-! ### The frontier of `u2-chunks-best` and `u2-estimate-best` -/

/-- The frontier at depth `depth`: split uniformly until there are at least 256 jobs, then
measure every new job (`measure` gives a cost and a payload per job, or `none` when it was cut
short) and split the jobs that cost more than `1 / (4 · share)` of the total, while `more round`
holds. A round that is cut short is dropped, so the result is `none` only when the first one is.
-/
def refineFrontier {α : Type} [Inhabited α] (depth share : Nat)
    (measure : Array Job → IO (Option (Array (Nat × α)))) (more : Nat → IO Bool)
    (report : Nat → Nat → Nat → IO Unit) :
    IO (Option (List (List Nat) × Array Job × Array (Nat × α))) := do
  let mut splits : List (List Nat) := []
  for _ in [0:12] do
    if (u2Jobs splits depth).length ≥ 256 then break
    splits := splits ++ ((u2Jobs splits depth).filter fun (p, b, s) =>
      b ≥ 4 && s.finish.isNone && !splits.contains p).map (·.1)
  let mut known : Std.HashMap (List Nat) (Nat × α) := {}
  let mut best := none
  let mut round := 0
  repeat
    let jobs := (u2Jobs splits depth).toArray
    let todo := jobs.filter fun j => !known.contains j.1
    let some c ← measure todo | break
    for j in todo, x in c do
      known := known.insert j.1 x
    let px := jobs.map fun j => known.getD j.1 default
    best := some (splits, jobs, px)
    let total := px.foldl (· + ·.1) 0
    let big := (jobs.zip px).filter fun ((_, b, s), (x, _)) =>
      4 * share * x > total && b ≥ 4 && s.finish.isNone
    report jobs.size total big.size
    round := round + 1
    if big.isEmpty || !(← more round) then break
    splits := splits ++ big.toList.map (·.1.1)
  return best

/-! ### `u2-chunks-best` -/

/-- The seconds of one core that `u2-chunks-best` aims at per slice, by its prediction. -/
def sliceSecs : Float := 60

/-- The frontier of `u2-chunks-best`, each job's cost and nanoseconds with `shift = 8` fewer text
bits, and the number of slices: `slices`, or with `slices = 0` enough that each slice's predicted
time on one core is about `sliceSecs`. The prediction (untrusted) is the time of the jobs with
`shift` fewer bits times the growth of their cost from `2 * shift` to `shift` fewer bits. -/
def planSlices {τ : Type} (m : ChunkMode τ) (slices : Nat) :
    IO (Option (List (List Nat) × Array (Nat × Nat) × Nat)) := do
  let hw := max 1 (System.Platform.Internal.getHardwareConcurrency ()).toNat
  let shift := min 8 m.n
  let far := (← IO.monoMsNow) + 1000000000000
  let measure (todo : Array Job) : IO (Option (Array (Nat × Nat))) := do
    let (out, _) ← pool hw (todo.map fun (p, b, s) => (p, b - shift, s)) (fun j => m.cost (m.val (freshJob j)))
      (· == 0) far far
    return out.mapM fun o => o.map fun (ns, c) => (c, ns)
  let report (n total big : Nat) : IO Unit := do
    IO.println s!"{n} jobs, cost {total} at {m.n - shift} bits; splitting {big}"
    (← IO.getStdout).flush
  let run (share : Nat) := refineFrontier m.n share measure (fun _ => pure true) report
  let predict (jobs : Array Job) (px : Array (Nat × Nat)) : IO Nat := do
    let c1 := px.foldl (· + ·.1) 0
    let c2 := (parMap (fun (p, b, s) => m.cost (m.val (freshJob (p, b - 2 * shift, s)))) jobs.toList).foldl
      (· + ·) 0
    let g := c1.toFloat / (max 1 c2).toFloat
    let ns := px.map (·.2)
    let cpu := (ns.foldl (· + ·) 0).toFloat * g / 1e9
    let k := max 1 (cpu / sliceSecs).ceil.toUInt64.toNat
    let big := (ns.foldl max 0).toFloat * g / 1e9
    IO.println s!"predicted CPU time {fmtF cpu 1} s (the jobs at {m.n - shift} bits times their growth {fmtF g 2} from {m.n - 2 * shift} bits; untrusted, `u2-estimate-best` measures it): {k} slices of about {fmtF (cpu / k.toFloat) 1} s; the largest job about {fmtF big 1} s"
    return k
  if slices != 0 then
    return (← run slices).map fun (sp, _, px) => (sp, px, slices)
  let some (sp, jobs, px) ← run 32 | return none
  let k ← predict jobs px
  if k ≤ 32 then return some (sp, px, k)
  let some (sp, jobs, px) ← run k | return none
  return some (sp, px, ← predict jobs px)

/-- Write the chunked certificate `m.pkg.m.base` under `root`: refine the frontier where a job's
cost (`m.cost` of its value with 8 fewer text bits) is more than a quarter of a slice's share, and
cut the jobs into slices of similar cost (`planSlices`). It computes no slice value: building the
certificate computes each slice once (`u2_slice%`), Lake builds the slices in parallel and keeps
the finished ones in their `.olean`s. Running it again with the same arguments keeps the frontier
and the cuts and rewrites no unchanged file, so the next build computes only the slices that are
missing. -/
def chunksWith {τ : Type} (m : ChunkMode τ) (root : System.FilePath) (slices : Nat) :
    IO UInt32 := do
  let dir := root / m.dir
  let jobsPath := dir / "Jobs.lean"
  IO.FS.createDirAll dir
  let plan ← if ← jobsPath.pathExists then pure (parseJobs m (← IO.FS.readFile jobsPath))
    else pure none
  let (splits, cuts) ← match plan with
    | some p =>
      IO.println s!"keeping the frontier of {m.full}: {p.1.length} split prefixes, {p.2.size} slices"
      pure p
    | none => do
      let some (splits, px, k) ← planSlices m slices | throw (IO.userError "no frontier")
      let costs := px.map (·.1)
      let cut := cutSlices costs k
      let total := costs.foldl (· + ·) 0
      let sliceCost (s : Nat × Nat) := (costs.extract s.1 (s.1 + s.2)).foldl (· + ·) 0
      let mx := cut.foldl (fun m s => max m (sliceCost s)) 0
      IO.println s!"{cut.size} slices; the largest has {mx * 1000 / max total 1 / 10}% of the cost"
      for e in ← dir.readDir do
        if e.fileName.startsWith "C" && e.fileName.endsWith ".lean" then IO.FS.removeFile e.path
      pure (splits, cut)
  for (p, s) in certFiles m splits cuts do
    writeIfChanged (root / p) s
  IO.println s!"wrote {dir}/ and {root / m.topPath}: {cuts.size} slices of {(u2Jobs splits m.n).length} jobs"
  IO.println s!"build with `lake build {m.full}`: it computes each slice once, keeps the finished ones, and prints the bounds"
  return 0

/-! ### `u2-estimate-best` -/

/-- An estimated total and its variance. -/
structure Est where
  /-- The estimated total. -/
  val : Float
  /-- Its variance. -/
  var : Float
  deriving Inhabited

instance : Add Est := ⟨fun a b => ⟨a.val + b.val, a.var + b.var⟩⟩

instance : Zero Est := ⟨⟨0, 0⟩⟩

/-- The sum of the floats. -/
def sumF (a : Array Float) : Float := a.foldl (· + ·) 0

/-- A stratum's total of `y` from a sample of `n` of its `N` jobs: `R·X + N·mean(y − R·x)` with
`R = Σy/Σx` when `ratio` (else 0) and `X` the stratum's total of `x`, and variance
`N²(1 − n/N)/n · s²(y − R·x)`. An empty sample uses `fallback` as `R` (or as the mean of `y`);
an empty or single sample counts as 100% uncertain. -/
def stratumEst (N : Nat) (X : Float) (ys xs : Array Float) (ratio : Bool) (fallback : Float) :
    Est :=
  let n := ys.size
  if n == 0 then
    let v := if ratio then fallback * X else fallback * N.toFloat
    ⟨v, v * v⟩
  else
    let sx := sumF xs
    let R := if ratio && sx > 0 then sumF ys / sx else 0
    let ds := (ys.zip xs).map fun (y, x) => y - R * x
    let md := sumF ds / n.toFloat
    let v := R * X + N.toFloat * md
    if n ≥ N then ⟨v, 0⟩
    else if n < 2 then ⟨v, v * v⟩
    else
      let s2 := ds.foldl (fun a d => a + (d - md) * (d - md)) 0 / (n - 1).toFloat
      ⟨v, N.toFloat * N.toFloat * (1 - n.toFloat / N.toFloat) * s2 / n.toFloat⟩

/-- A uniformly random permutation of `a` (Fisher–Yates), and the generator after it. -/
def shuffle (a : Array Nat) (g : StdGen) : Array Nat × StdGen := Id.run do
  let mut a := a
  let mut g := g
  for t in [0:a.size] do
    let i := a.size - 1 - t
    if i == 0 then break
    let (j, g') := randNat g 0 i
    a := a.swapIfInBounds i j
    g := g'
  return (a, g)

/-- Estimate the cost and the result of a chunked certificate (`u2-chunks-best`) with the job
value `jv` (a `Tally` in units of `2^{-n}` and `2^{-n} / potD`), without running it: build a
frontier as `u2-chunks-best` does (a finer one, so that the sample has more jobs), time and tally
every job with `shift` fewer text bits, stratify the jobs by that time, run a random sample
(seeded) from every stratum at the full depth within a time budget, and scale the sampled times
and tallies up to all jobs. Every phase stops starting runs at its deadline, and the command stops
waiting for runs within 3 minutes: it exits with 1 when a run was still going at the end. Untrusted: nothing here is a proof. -/
def u2EstimateWith (label : String) (jv : Job → Tally) (r n samples threads fuel : Nat) :
    IO UInt32 := do
  let hw := max 1 (System.Platform.Internal.getHardwareConcurrency ()).toNat
  let threads := if threads == 0 then hw else threads
  let shift := if r ≤ 76 then min 8 r else r - 68
  let strataWanted := 8
  let tStart ← IO.monoMsNow
  let workers := hw
  IO.println s!"{label}: an untrusted estimate from sampled runs, not a proof"
  let stragglers ← IO.mkRef false
  let force (x : Tally) := x.halt + x.text == 0
  let measure (todo : Array Job) : IO (Option (Array (Nat × Tally))) := do
    let (out, going) ← pool workers (todo.map fun (p, b, s) => (p, b - shift, s))
      (fun j => jv (freshJob j)) force
      (tStart + 40000) (tStart + 60000)
    unless going.isEmpty do stragglers.set true
    return out.mapM id
  let report (_ _ _ : Nat) : IO Unit := pure ()
  let more (round : Nat) : IO Bool := do return round < 8 && (← IO.monoMsNow) - tStart ≤ 40000
  let some (splits, jobs, px) ← refineFrontier r 64 measure more report
    | IO.eprintln s!"the first {shift}-bit proxy round did not finish within 60 s: depth {r} is too deep to estimate"
      IO.Process.exit 1
  let tProxy ← IO.monoMsNow
  let pxTotal := px.foldl (· + ·.1) 0
  IO.println s!"frontier: {jobs.size} jobs ({splits.length} split prefixes); every job run with {shift} fewer text bits: {pxTotal / 1000000} ms CPU, {tProxy - tStart} ms wall with the refinement"
  if ← stragglers.get then
    IO.println "  the last refinement round did not finish in time and was dropped"
  (← IO.getStdout).flush
  let scale := jobs.map fun (_, b, _) => 2 ^ (min b shift)
  let lo0 := (Array.range jobs.size).foldl (fun a i => a + scale[i]! * px[i]!.2.lo potD) 0
  -- Strata: the jobs sorted by proxy cost, cut into ranges of similar total proxy cost.
  let order := (Array.range jobs.size).qsort fun a b => px[a]!.1 < px[b]!.1
  let strata := (cutSlices (order.map (px[·]!.1)) strataWanted).filter (·.2 > 0)
  let quota := (samples + strata.size - 1) / max strata.size 1
  let mut g := mkStdGen 2026
  let mut picks : Array (Array Nat) := #[]
  for (a, m) in strata do
    let (p, g') := shuffle (order.extract a (a + m)) g
    g := g'
    picks := picks.push (p.extract 0 quota)
  let mut queue : Array (Nat × Nat) := #[]
  for j in [0:quota] do
    for h in (List.range picks.size).reverse do
      if let some x := (picks[h]!)[j]? then queue := queue.push (h, x)
  let elapsed := tProxy - tStart
  let budget := min 60000 (max 10000 (110000 - elapsed))
  let deadline := min (tProxy + budget) (tStart + 140000)
  let hard := min (deadline + 25000) (tStart + 165000)
  let (out, going) ← pool workers queue (fun (_, j) => jv (freshJob jobs[j]!)) force deadline hard
  let tSample ← IO.monoMsNow
  let now ← IO.monoNanosNow
  let mut res : Array (Nat × Nat × Nat × Tally) := #[]
  for (h, j) in queue, o in out do
    if let some (ns, x) := o then res := res.push (h, j, ns, x)
  -- Runs still going: their elapsed time is a lower bound on their time; their tally is unknown.
  let censored : Array (Nat × Nat × Nat × Tally) := going.map fun (i, t0) =>
    let (h, j) := queue[i]!
    (h, j, now - t0, 0)
  let unfinished := censored.size
  let cut := res.size + censored.size < queue.size
  IO.println s!"sampled {res.size} of {queue.size} queued jobs (up to {quota} per stratum) on {workers} threads in {tSample - tProxy} ms; sampling budget {budget / 1000} s{if cut then ", which cut the sample short" else ""}"
  if unfinished > 0 then
    IO.println s!"  {unfinished} runs were still going at {(hard - tProxy) / 1000} s: they count at their elapsed time in the CPU time, which is then a lower bound, and not in the gap (biased low where they are)"
  -- The quantities: full-depth `y` against the proxy `x`, per job.
  -- The width of the charges of the open text and the data leaves, in units of `1 / potD`.
  let wid (t : Tally) : Nat := t.text + t.dhi - t.dlo
  let potF := potD.toFloat
  let gapOf (t : Tally) : Float := t.undec.toFloat + (wid t).toFloat / potF
  let qs : Array (String × Bool × (Nat → Nat → Tally → Float) × (Nat → Float)) := #[
    ("time", true, fun _ ns _ => ns.toFloat, fun j => px[j]!.1.toFloat),
    ("lo", false, fun j _ t =>
      Float.ofInt ((t.lo potD : Int) - (scale[j]! * px[j]!.2.lo potD : Nat)), fun _ => 0),
    ("charges", true, fun _ _ t => (wid t).toFloat / potF,
      fun j => (scale[j]! * wid px[j]!.2).toFloat / potF),
    ("undec", true, fun _ _ t => t.undec.toFloat, fun j => (scale[j]! * px[j]!.2.undec).toFloat),
    ("gap", true, fun _ _ t => gapOf t, fun j => scale[j]!.toFloat * gapOf px[j]!.2)]
  let est (smp : Array (Nat × Nat × Nat × Tally))
      (q : String × Bool × (Nat → Nat → Tally → Float) × (Nat → Float)) : Est := Id.run do
    let (_, ratio, fy, fx) := q
    let ys := smp.map fun (_, j, ns, t) => fy j ns t
    let xs := smp.map fun (_, j, _, _) => fx j
    let fb := if ratio then (if sumF xs > 0 then sumF ys / sumF xs else 0)
      else if smp.isEmpty then 0 else sumF ys / smp.size.toFloat
    let mut e : Est := 0
    for h in [0:strata.size] do
      let (a, m) := strata[h]!
      let X := sumF ((order.extract a (a + m)).map fx)
      let sel := (Array.range smp.size).filter fun i => smp[i]!.1 == h
      e := e + stratumEst m X (sel.map (ys[·]!)) (sel.map (xs[·]!)) ratio fb
    return e
  let es := #[est (res ++ censored) qs[0]!] ++ (qs.extract 1 qs.size).map (est res)
  let ci (e : Est) (unit : Float) (d : Nat) : String :=
    let s := 1.96 * e.var.sqrt
    s!"{fmtF (e.val / unit) d} (95%: {fmtF ((e.val - s) / unit) d} to {fmtF ((e.val + s) / unit) d})"
  let cpu := es[0]!
  let cpuS := cpu.val / 1e9
  let maxJob := (res ++ censored).foldl (fun m (_, _, ns, _) => max m ns) 0
  let wall := max (cpuS / threads.toFloat) (maxJob.toFloat / 1e9)
  IO.println s!"estimated CPU time: {if unfinished > 0 then "at least " else ""}{ci cpu 1e9 1} s, summed over the jobs as timed on {workers} threads"
  IO.println s!"estimated wall time on {threads} threads: {if unfinished > 0 then "at least " else ""}{fmtF wall 2} s (CPU / threads with perfect balance, or the largest sampled job, {fmtF (maxJob.toFloat / 1e9) 2} s, if longer)"
  let gap := es[4]!
  IO.println s!"estimated gap: {ci gap 1 0} / 2^{n}"
  IO.println s!"  open text and data leaves {fmtF es[2]!.val 0}, undecided after {fuel} steps {fmtF es[3]!.val 0}"
  let loEst := lo0 + (max (0 : Float) es[1]!.val).round.toUInt64.toNat
  IO.println s!"lo: at least {lo0} / 2^{n} (exact: the lower bound at {r - shift} text bits, scaled), estimated {loEst} ± {fmtF (1.96 * es[1]!.var.sqrt) 0} (95%)"
  let bitsAt (gp : Float) : Nat := n - (if gp ≤ 1 then 0 else gp.log2.ceil.toUInt64.toNat)
  let sg := 1.96 * gap.var.sqrt
  let b := bitsAt gap.val
  IO.println s!"estimated bits fixed: about {b} ({b - 3} significant), from n − ⌈log2 gap⌉ (one fewer when a carry crosses the interval); {bitsAt (gap.val + sg)} to {bitsAt (max 1 (gap.val - sg))} over the gap's interval"
  let hiEst := loEst + gap.val.round.toUInt64.toNat
  let sb := sharedBits n loEst hiEst
  IO.println s!"  the estimated interval [lo, lo + gap] shares {sb} leading bits (indicative, since lo is sampled too): 0.{binDigits loEst (2 ^ n) sb}"
  IO.println "sampled time per job at full depth, by stratum (jobs sorted by proxy cost):"
  for h in [0:strata.size] do
    let (a, m) := strata[h]!
    let pxs := (order.extract a (a + m)).map (px[·]!.1)
    let ts := (res.filter (·.1 == h)).map (·.2.2.1)
    let mean := if ts.isEmpty then 0 else ts.foldl (· + ·) 0 / ts.size
    let ms (x : Nat) := fmtF (x.toFloat / 1e6) 3
    let cs := (censored.filter (·.1 == h)).map (·.2.2.1)
    let still := if cs.isEmpty then "" else s!"; {cs.size} still going after {ms (cs.foldl min cs[0]!)} ms or more"
    IO.println s!"  {h}: {m} jobs, proxy {ms (pxs.foldl min pxs[0]!)}–{ms (pxs.foldl max 0)} ms; sampled {ts.size}, mean {ms mean} ms, max {ms (ts.foldl max 0)} ms{still}"
  IO.println s!"a full certificate (lake build of its slices, each computed once): about {fmtF wall 0} s on {threads} threads, which {if wall < 180 then "looks like it fits" else "does not fit"} in 3 minutes; one thread at most about {fmtF cpuS 0} s (a thread running alone is faster than one of {workers}); slices of about a minute: {max 1 (cpuS / sliceSecs).ceil.toUInt64.toNat}"
  IO.println s!"done in {(← IO.monoMsNow) - tStart} ms"
  (← IO.getStdout).flush
  if unfinished > 0 then
    IO.eprintln s!"cut short: {unfinished} sampled runs did not finish"
    IO.Process.exit 1
  -- Proxy runs of a dropped round may still be going; exiting stops them.
  if ← stragglers.get then IO.Process.exit 0
  return 0

/-- `u2-estimate-best`: `u2EstimateWith` for the job value of `u2-chunks-best R t td`. -/
def u2EstimateBest (R t td samples threads fuel : Nat) : IO UInt32 :=
  u2EstimateWith s!"u2-estimate-best R {R} t {t} td {td} fuel {fuel}"
    (u2JobVal fuel (u2Thresh R t) (u2Thresh R td)) R R samples
    threads fuel

/-! ### The command table -/

/-- A required argument. -/
def req (name : String) (kind : ParamKind := .nat) : Param := { name, kind }

/-- An optional argument with the default `dflt`. -/
def opt (name dflt : String) (kind : ParamKind := .nat) : Param := { name, kind, dflt }

/-- Runs `act` and exits with 0. -/
def ok (act : IO Unit) : IO UInt32 := do act; return 0

/-- The command table of `omega`, without `u2-compare`. -/
def commands : List Command := [
  { names := ["u2-table", "table"], params := [opt "maxBits" "50", opt "fuel" "10000"]
    help := "halting counts of U2 per length, next to Table 2 of the paper"
    run := fun a => ok (u2Table (a.nat 0) (a.nat 1)) },
  { names := ["u2-best", "u2-bounds", "bounds"]
    params := [req "R", opt "t" "R", opt "td" "0", opt "fuel" "1000"]
    help := "bounds of the combined explorer, depth ≤ R, text stopping below 2^-t, data below 2^-td"
    run := fun a => ok (u2BestCmd (a.nat 0) (a.nat 1) (a.nat 2) (a.nat 3)) },
  { names := ["u2-run"]
    params := [req "R", opt "t" "R", opt "td" "0", opt "fuel" "1000", opt "target" "4096"]
    help := "the proved bounds function u2JobsFrom, at least `target` jobs in parallel"
    run := fun a => ok (u2RunCmd (a.nat 0) (a.nat 1) (a.nat 2) (a.nat 3) (a.nat 4)) },
  { names := ["u2-chunks-best"]
    params := [req "R", req "t", req "td", req "root" .str, opt "slices" "0", opt "fuel" "1000",
      opt "module" "Chaitin.U2.Chunks" .str]
    help := "write the chunked certificate <module>.B<R>T<t>D<td> under `root`, slices of about a minute when slices = 0; lake build computes it"
    run := fun a =>
      chunksWith (u2BestMode (a.str 6) (a.nat 5) (a.nat 0) (a.nat 1) (a.nat 2) (a.nat 4))
        (a.str 3) (a.nat 4) },
  { names := ["u2-estimate-best"]
    params := [req "R", opt "t" "R", opt "td" "0", opt "samples" "256", opt "threads" "0",
      opt "fuel" "1000"]
    help := "estimate the cost and gap of u2-chunks-best R t td (untrusted, within 3 minutes)"
    run := fun a => u2EstimateBest (a.nat 0) (a.nat 1) (a.nat 2) (a.nat 3) (a.nat 4) (a.nat 5) },
  { names := ["u2-headroom"], params := [opt "r" "40", opt "extra" "16", opt "top" "20"]
    help := "how much of the open text charge is real halting mass (untrusted)"
    run := fun a => ok (Headroom.u2Headroom (a.nat 0) (a.nat 1) (a.nat 2)) },
  { names := ["u2-hfrac"], params := [opt "L" "12", opt "extra" "16"]
    help := "halting mass below the complete texts of each length (untrusted)"
    run := fun a => ok (Headroom.u2HaltFrac (a.nat 0) (a.nat 1)) }]

/-- Runs the command of `commands` named by the first argument. -/
def main (args : List String) : IO UInt32 := dispatch "omega" commands args

end Chaitin.U2.Cli
