import Chaitin.Deciders
import Chaitin.Explore
import Chaitin.Count

/-!
* `lake exe omega table [maxBits] [fuel]` enumerates every word of at most `maxBits` bits and
  prints, per length, how many halt and how many are still `unknown` after `fuel` steps.
* `lake exe omega bounds [depth] [fuel] [chars]` runs `tailBoundsBasePar fuel chars depth`
  (default `chars = 2`, as in `omega_bounds_base`), which explores the subtrees below the first
  `chars` characters in parallel, and prints the interval and the binary digits of Ω that it pins
  down, with how many come after the leading zeros. `chars = 0` runs a single task.
* `lake exe omega compare [depth] [fuel] [chars]` also runs the plain bound, which counts the
  full weight of every open prefix (`omega_bounds_plain`), sequentially.
* `lake exe omega chunks depth chars root [slices] [fuel]` writes a chunked certificate for
  `depth` bits into `root/Chaitin/Chunks/` (see `Chaitin.Chunked`): the jobs below the first
  `chars` characters, timed at a depth of at most 63 bits and cut into about `slices` slices
  (default 100) of similar cost.
-/

open Chaitin

def table (maxLen fuel : Nat) : IO Unit := do
  let r := countWords maxLen fuel
  IO.println s!"bits  halting  unknown(fuel {fuel})"
  for k in [1:maxLen + 1] do
    IO.println s!"{k}  {r.halts[k]!}  {r.unknown[k]!}"
  unless r.samples.isEmpty do
    IO.println s!"unknown samples: {r.samples}"

/-- The first `k` binary digits of `n / d`, for `n < d`. -/
def binDigits (n d k : Nat) : String :=
  String.ofList ((List.range k).map fun i => if (n * 2 ^ (i + 1) / d) % 2 = 1 then '1' else '0')

/-- Print an interval `lo / 2^depth ≤ Ω ≤ hi / (den · 2^depth)` and the bits it fixes, with how
many of them are significant (after the leading zeros). -/
def report (name : String) (depth lo hi den ms : Nat) : IO Unit := do
  let d := den * 2 ^ depth
  let lo := lo * den
  let agree := (List.range (depth + 1)).takeWhile fun k =>
    lo * 2 ^ k / d = hi * 2 ^ k / d
  let k := agree.length - 1
  let bits := binDigits lo d k
  let zeros := (bits.toList.takeWhile (· == '0')).length
  IO.println s!"{name}: {lo / den} / 2^{depth} ≤ Ω ≤ {hi} / ({den}·2^{depth})   ({ms} ms)"
  IO.println s!"  gap {(hi - lo).toFloat / den.toFloat} / 2^{depth}; the endpoints share {k} leading bits, {k - zeros} significant: 0.{bits}"

def bounds (depth fuel chars : Nat) (plain : Bool) : IO Unit := do
  let t0 ← IO.monoMsNow
  let (lo, hi) := tailBoundsBasePar fuel chars depth
  let t1 ← IO.monoMsNow
  report "tail bound" depth lo hi tailE (t1 - t0)
  if plain then
    let t0 ← IO.monoMsNow
    let (lo, hi) := exploreBounds (baseVerdict fuel) (fun _ => 1) 1 false depth
    let t1 ← IO.monoMsNow
    report "plain bound" depth lo hi 1 (t1 - t0)

/-- The time each job takes with `shift` fewer bits, in parallel. -/
def jobCosts (fuel shift : Nat) (jobs : List Job) : IO (Array Nat) := do
  let tb := mkTables tailRounds
  let ok := tb.ok
  let tasks ← jobs.toArray.mapM fun j => IO.asTask do
    let t0 ← IO.monoNanosNow
    let x := exploreJobBase fuel tb ok (j.1 - shift, j.2)
    let t1 ← if x.1 + x.2 == 0 then IO.monoNanosNow else IO.monoNanosNow
    return t1 - t0
  tasks.mapM fun t => do IO.ofExcept (← IO.wait t)

/-- Cut the jobs into about `k` contiguous slices `(start, count)` of similar cost. -/
def cutSlices (costs : Array Nat) (k : Nat) : Array (Nat × Nat) := Id.run do
  let total := costs.foldl (· + ·) 0
  let mut slices := #[]
  let mut start := 0
  let mut cum := 0
  for i in [0:costs.size] do
    cum := cum + costs[i]!
    if i + 1 < costs.size && cum * k ≥ (slices.size + 1) * total then
      slices := slices.push (start, i + 1 - start)
      start := i + 1
  return slices.push (start, costs.size - start)

def padNum (w i : Nat) : String :=
  let s := toString i
  String.ofList (List.replicate (w - s.length) '0') ++ s

/-- Write the chunk modules of `Chaitin.Chunks.D<depth>` under `root` (see `Chaitin.Chunked`). -/
def chunks (depth chars : Nat) (root : System.FilePath) (k fuel : Nat) : IO Unit := do
  let jobs := baseJobs fuel chars depth
  let est := if depth ≤ 63 then depth else depth - 7 * ((depth - 63 + 6) / 7)
  let t0 ← IO.monoMsNow
  let costs ← jobCosts fuel (depth - est) jobs
  let t1 ← IO.monoMsNow
  let slices := cutSlices costs k
  let total := costs.foldl (· + ·) 0
  let share (c : Nat) := (c * 1000 / max total 1).toFloat / 10
  let sliceCost (s : Nat × Nat) := (costs.extract s.1 (s.1 + s.2)).foldl (· + ·) 0
  IO.println s!"{jobs.length} jobs below {chars} characters, timed at {est} bits ({t1 - t0} ms)"
  if est < depth && est ≥ 7 * chars + 14 then
    let prev := (← jobCosts fuel (depth - est + 7) jobs).foldl (· + ·) 0
    let g := total.toFloat / (max prev 1).toFloat
    let cpu := total.toFloat / 1e9 * g ^ ((depth - est).toFloat / 7)
    IO.println s!"{total / 1000000} ms summed over the jobs at {est} bits, {prev / 1000000} ms at {est - 7}: about {cpu.toUInt64} s at {depth} bits if each character multiplies it by {g} (timed in parallel, so high); building does the work twice"
  IO.println s!"{slices.size} slices; the largest slice has {share (slices.foldl (fun m s => max m (sliceCost s)) 0)}% of the estimated work, the largest job {share (costs.foldl max 0)}%"
  let w := max 3 (toString (slices.size - 1)).length
  let base := s!"D{depth}"
  let dir := root / "Chaitin" / "Chunks" / base
  if ← dir.pathExists then
    for e in ← dir.readDir do
      if e.fileName.startsWith "C" && e.fileName.endsWith ".lean" then IO.FS.removeFile e.path
  IO.FS.createDirAll dir
  let mut names := #[]
  for i in [0:slices.size] do
    let (a, n) := slices[i]!
    let c := s!"C{padNum w i}"
    names := names.push c
    IO.FS.writeFile (dir / s!"{c}.lean") <|
      s!"import Chaitin.Chunked\n\n/-! Slice {i} of {slices.size} of `Chaitin.Chunks.{base}`, " ++
      s!"written by `omega chunks`:\njobs {a} to {a + n - 1} of `baseJobs {fuel} {chars} {depth}`. -/\n\n" ++
      s!"namespace Chaitin.Chunks.{base}.{c}\n\nchunk_cert chunk : {fuel} {chars} {depth} {a} {n}\n\n" ++
      s!"end Chaitin.Chunks.{base}.{c}\n"
  let imports := String.join (names.toList.map fun c => s!"import Chaitin.Chunks.{base}.{c}\n")
  let cs := ",\n".intercalate (names.toList.map fun c => s!"  {base}.{c}.chunk")
  IO.FS.writeFile (root / "Chaitin" / "Chunks" / s!"{base}.lean") <|
    s!"import Chaitin.CharStep\n{imports}\n" ++
    s!"/-! The {depth}-bit certificate from {slices.size} slices of the {jobs.length} jobs below " ++
    s!"{chars} characters,\nwritten by `omega chunks {depth} {chars} <root> {k} {fuel}`. " ++
    s!"Build it with\n`LEAN_NUM_THREADS=N lake build Chaitin.Chunks.{base}`; see `Chaitin.Chunked`. -/\n\n" ++
    s!"set_option maxRecDepth 100000\n\nnamespace Chaitin.Chunks\n\n" ++
    s!"chunked_bounds omega_bounds_{depth} : {fuel} {chars} {depth} [\n{cs}]\n\nend Chaitin.Chunks\n"
  IO.println s!"wrote {dir}/C*.lean and {dir}.lean; build with `LEAN_NUM_THREADS=N lake build Chaitin.Chunks.{base}`"

def main (args : List String) : IO Unit := do
  let num (i : Nat) (dflt : Nat) := (args[i]? >>= String.toNat?).getD dflt
  match args[0]? with
  | some "bounds" => bounds (num 1 28) (num 2 100) (num 3 2) false
  | some "compare" => bounds (num 1 28) (num 2 100) (num 3 2) true
  | some "table" => table (num 1 42) (num 2 100)
  | some "chunks" =>
    match (args[3]? : Option String) with
    | some root => chunks (num 1 56) (num 2 3) root (num 4 100) (num 5 100)
    | none => IO.println "usage: omega chunks depth chars root [slices] [fuel]"
  | _ =>
    IO.println "usage: omega (table [maxBits] [fuel] | bounds [depth] [fuel] | compare [depth] [fuel] | chunks depth chars root [slices] [fuel])"
