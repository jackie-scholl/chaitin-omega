import Chaitin.U.Deciders
import Chaitin.U.Explore
import Chaitin.U.Count
import Chaitin.U.Potential
import Chaitin.U2.Count
import Chaitin.U2.Potential
import Chaitin.U2.Jobs

/-!
The machine U2:

* `lake exe omega u2-table [maxBits] [fuel]` (or `table`) prints the exact halting counts of the
  machine U2 (`Chaitin.U2.countU2`) next to Table 2 of Calude & Dinneen (2007), and the binary
  digits of the partial sums `Ω^k_{U2}`.
* `lake exe omega u2-bounds [depth] [fuel] [cap] [budget] [k]` (or `bounds`) prints the bounds on
  `Ω_U2` from every word of at most `depth` bits with the check for unreachable `%` and the
  potential bound on open text (`Chaitin.U2.u2TallyPotWith`; the certificates use the defaults
  `deadCap` and `deadBudget`, proved sound by `omega2_bounds_pot`), how the gap splits, and the
  bits of `Ω_U2` that the interval fixes. With a data margin `k` (default 0) it walks the data of
  complete programs to `depth + k` bits (`omega2_bounds_potK`), in units of `2^{-(depth+k)}`. `u2-bounds-dead` does the same with open text at full
  weight (`u2TallyDeadWith`, `omega2_bounds_dead`), and `u2-bounds-plain` with neither the check
  nor the potential (`u2Tally`, `omega2_bounds`).

The deprecated machine `U` (`Chaitin.U`), under the prefix `u`:

* `lake exe omega u table [maxBits] [fuel]` enumerates every word of at most `maxBits` bits and
  prints, per length, how many halt and how many are still `unknown` after `fuel` steps.
* `lake exe omega u bounds [depth] [fuel] [chars]` runs `tailBoundsBasePar fuel chars depth`
  (default `chars = 3`, as in `omega_bounds_base`), which explores the subtrees below the first
  `chars` characters in parallel, and prints the interval and the binary digits of Ω that it pins
  down, with how many come after the leading zeros. `chars = 0` runs a single task.
* `lake exe omega u compare [depth] [fuel] [chars]` also runs the plain bound, which counts the
  full weight of every open prefix (`omega_bounds_plain`), sequentially.
* `lake exe omega u chunks depth chars root [slices] [fuel]` writes a chunked certificate for
  `depth` bits into `root/Chaitin/U/Chunks/` (see `Chaitin.U.Chunked`): the jobs below the first
  `chars` characters, timed at a depth of at most 63 bits and cut into about `slices` slices
  (default 100) of similar cost, each with its value computed here, so that the build evaluates
  it only once. Running it again resumes: slices that already have a value are kept.
-/

open Chaitin Chaitin.U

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

/-- The time each job takes with `shift` fewer bits, and its value there, in parallel. -/
def jobCosts (fuel shift : Nat) (jobs : List Job) : IO (Array (Nat × Nat × Nat)) := do
  let tb := mkTables tailRounds
  let fx := mkFused tb tb.ok
  let tasks ← jobs.toArray.mapM fun j => IO.asTask do
    let t0 ← IO.monoNanosNow
    let x := exploreJobBase fuel fx (j.1 - shift, j.2)
    let t1 ← if x.1 + x.2 == 0 then IO.monoNanosNow else IO.monoNanosNow
    return (t1 - t0, x)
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

/-- The words of `s`, split at spaces, parentheses and commas. -/
def tokens (s : String) : List String :=
  let rec go : List Char → List Char → List String
    | [], cur => if cur.isEmpty then [] else [String.ofList cur.reverse]
    | c :: cs, cur =>
      if c == ' ' || c == '(' || c == ')' || c == ',' then
        if cur.isEmpty then go cs [] else String.ofList cur.reverse :: go cs []
      else go cs (c :: cur)
  go s.toList []

/-- The statement of a slice: its value `(h, q)` as a literal, or `chunk_cert` to compute it. -/
def sliceStmt (fuel chars depth a n : Nat) : Option (Nat × Nat) → String
  | some (h, q) =>
    s!"theorem chunk : Chaitin.U.chunkSum {fuel} {chars} {depth} {a} {n} = ({h}, {q}) := by native_decide"
  | none => s!"chunk_cert chunk : {fuel} {chars} {depth} {a} {n}"

/-- The `(fuel, chars, depth, a, n)` of a slice module written by `sliceStmt`, and its value if
it has one. -/
def readSlice (p : System.FilePath) :
    IO (Option ((Nat × Nat × Nat × Nat × Nat) × Option (Nat × Nat))) := do
  for l in ← IO.FS.lines p do
    match tokens l with
    | ["chunk_cert", "chunk", ":", f, d, r, a, n] =>
      if let [f, d, r, a, n] := [f, d, r, a, n].filterMap String.toNat? then
        return some ((f, d, r, a, n), none)
    | ["theorem", "chunk", ":", "Chaitin.U.chunkSum", f, d, r, a, n, "=", h, q, ":=", "by",
        "native_decide"] =>
      if let [f, d, r, a, n, h, q] := [f, d, r, a, n, h, q].filterMap String.toNat? then
        return some ((f, d, r, a, n), some (h, q))
    | _ => pure ()
  return none

/-- Leaves the file untouched when it already holds `s`, so that Lake does not rebuild it. -/
def writeIfChanged (p : System.FilePath) (s : String) : IO Unit := do
  if ← p.pathExists then
    if (← IO.FS.readFile p) == s then return
  IO.FS.writeFile p s

def sliceFile (base c : String) (i count fuel chars depth a n : Nat) (v : Option (Nat × Nat)) :
    String :=
  s!"import Chaitin.U.Chunked\n\n/-! Slice {i} of {count} of `Chaitin.U.Chunks.{base}`, " ++
  s!"written by `omega u chunks`:\njobs {a} to {a + n - 1} of `baseJobs {fuel} {chars} {depth}`.\n" ++
  s!"Deprecated, like the rest of the machine `U`; not to be extended. -/\n\n" ++
  s!"namespace Chaitin.U.Chunks.{base}.{c}\n\n{sliceStmt fuel chars depth a n v}\n\n" ++
  s!"end Chaitin.U.Chunks.{base}.{c}\n"

def topFile (base : String) (names : Array String) (depth chars k fuel count : Nat) : String :=
  let imports := String.join (names.toList.map fun c => s!"import Chaitin.U.Chunks.{base}.{c}\n")
  let cs := ",\n".intercalate (names.toList.map fun c => s!"  {base}.{c}.chunk")
  s!"import Chaitin.U.CharStep\n{imports}\n" ++
  s!"/-! The {depth}-bit certificate from {names.size} slices of the {count} jobs below " ++
  s!"{chars} characters,\nwritten by `omega u chunks {depth} {chars} <root> {k} {fuel}`. " ++
  s!"Build it with\n`LEAN_NUM_THREADS=N lake build Chaitin.U.Chunks.{base}`; see `Chaitin.U.Chunked`.\n" ++
  s!"Deprecated, like the rest of the machine `U`; not to be extended. -/\n\n" ++
  s!"set_option maxRecDepth 100000\n\nnamespace Chaitin.U.Chunks\n\n" ++
  s!"chunked_bounds omega_bounds_{depth} : {fuel} {chars} {depth} [\n{cs}]\n\nend Chaitin.U.Chunks\n"

def sliceNames (count : Nat) : Array String :=
  let w := max 3 (toString (count - 1)).length
  (Array.range count).map fun i => s!"C{padNum w i}"

/-- Write the chunk modules of `Chaitin.U.Chunks.D<depth>` under `root` (see `Chaitin.U.Chunked`),
then compute the missing slice values in parallel and write each into its module as it is done.
When the slices already there cover the jobs and `D<depth>.lean` is what this command writes, it
keeps their cuts and values, so an interrupted run resumes; otherwise it cuts again and keeps the
values of the slices whose `(a, n)` did not change. -/
def chunks (depth chars : Nat) (root : System.FilePath) (k fuel : Nat) : IO Unit := do
  let jobs := baseJobs fuel chars depth
  let base := s!"D{depth}"
  let dir := root / "Chaitin" / "U" / "Chunks" / base
  let top := root / "Chaitin" / "U" / "Chunks" / s!"{base}.lean"
  let mut old : Array (Nat × Nat × Option (Nat × Nat)) := #[]
  if ← dir.pathExists then
    for e in ← dir.readDir do
      if e.fileName.startsWith "C" && e.fileName.endsWith ".lean" then
        if let some ((f, d, r, a, n), v) ← readSlice e.path then
          if f == fuel && d == chars && r == depth then old := old.push (a, n, v)
  old := old.qsort (·.1 < ·.1)
  let ends := old.foldl (fun b s => if b == some s.1 then some (s.1 + s.2.1) else none) (some 0)
  let topNow ← if ← top.pathExists then some <$> IO.FS.readFile top else pure none
  let resume := !old.isEmpty && ends == some jobs.length &&
    topNow == some (topFile base (sliceNames old.size) depth chars k fuel jobs.length)
  let mut cuts := old.map fun s => (s.1, s.2.1)
  let mut vals := old.map (·.2.2)
  if resume then
    IO.println s!"resuming the {old.size} slices in {dir}, {(vals.filter Option.isSome).size} with values"
  else
    let est := if depth ≤ 63 then depth else depth - 7 * ((depth - 63 + 6) / 7)
    let t0 ← IO.monoMsNow
    let timed ← jobCosts fuel (depth - est) jobs
    let t1 ← IO.monoMsNow
    let costs := timed.map (·.1)
    let cut := cutSlices costs k
    let total := costs.foldl (· + ·) 0
    let share (c : Nat) := (c * 1000 / max total 1).toFloat / 10
    let sliceCost (s : Nat × Nat) := (costs.extract s.1 (s.1 + s.2)).foldl (· + ·) 0
    IO.println s!"{jobs.length} jobs below {chars} characters, timed at {est} bits ({t1 - t0} ms)"
    if est < depth && est ≥ 7 * chars + 14 then
      let prev := ((← jobCosts fuel (depth - est + 7) jobs).map (·.1)).foldl (· + ·) 0
      let g := total.toFloat / (max prev 1).toFloat
      let threads := max 1 (System.Platform.Internal.getHardwareConcurrency ()).toNat
      let wall := total.toFloat / 1e9 / threads.toFloat * g ^ ((depth - est).toFloat / 7)
      IO.println s!"{total / 1000000} ms summed over the jobs at {est} bits, {prev / 1000000} ms at {est - 7}: if each character multiplies the work by {g}, computing the slices at {depth} bits takes about {wall.toUInt64} s on {threads} threads, and building them about as long again"
    IO.println s!"{cut.size} slices; the largest slice has {share (cut.foldl (fun m s => max m (sliceCost s)) 0)}% of the estimated work, the largest job {share (costs.foldl max 0)}%"
    vals := cut.map fun (a, n) =>
      if est == depth then some ((timed.extract a (a + n)).foldr (fun x acc => addPair x.2 acc) (0, 0))
      else match old.find? fun s => s.1 == a && s.2.1 == n with
        | some (_, _, v) => v
        | none => none
    cuts := cut
  let slices := cuts
  let names := sliceNames slices.size
  IO.FS.createDirAll dir
  for e in ← dir.readDir do
    if e.fileName.startsWith "C" && e.fileName.endsWith ".lean" &&
        !names.any (fun c => s!"{c}.lean" == e.fileName) then
      IO.FS.removeFile e.path
  let write (i : Nat) (v : Option (Nat × Nat)) : IO Unit :=
    let (a, n) := slices[i]!
    writeIfChanged (dir / s!"{names[i]!}.lean")
      (sliceFile base names[i]! i slices.size fuel chars depth a n v)
  for i in [0:slices.size] do
    write i vals[i]!
  writeIfChanged top (topFile base names depth chars k fuel jobs.length)
  let todo := (Array.range slices.size).filter fun i => vals[i]!.isNone
  unless todo.isEmpty do
    IO.println s!"computing {todo.size} of the {slices.size} slices"
    let tb := mkTables tailRounds
    let fx := mkFused tb tb.ok
    let jobsA := jobs.toArray
    let t0 ← IO.monoMsNow
    let tasks ← todo.mapM fun i => do
      let (a, n) := slices[i]!
      let js := (jobsA.extract a (a + n)).toList.map fun j =>
        Task.spawn fun _ => exploreJobBase fuel fx j
      IO.mapTasks (fun xs => write i (some (xs.foldr addPair (0, 0)))) js
    for t in tasks do
      IO.ofExcept (← IO.wait t)
    let t1 ← IO.monoMsNow
    IO.println s!"computed them in {t1 - t0} ms"
  IO.println s!"wrote {dir}/C*.lean and {dir}.lean; build with `LEAN_NUM_THREADS=N lake build Chaitin.U.Chunks.{base}`"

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

def u2Table (maxLen fuel : Nat) : IO Unit := do
  let r := U2.countU2 maxLen fuel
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
    IO.println s!"halting words with more than 1000 `=` executions: {r.long}"
  unless r.samples.isEmpty do
    IO.println s!"undecided samples: {r.samples}"

/-! ### `u2-bounds` -/

/-- `mode`: 0 neither the check nor the potential, 1 the check, 2 both. -/
def u2BoundsCmd (mode : Nat) (depth fuel cap budget margin : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let t := match mode with
    | 0 => U2.u2Tally fuel depth
    | 1 => U2.u2TallyDeadWith cap budget fuel depth
    | _ => U2.u2TallyPotWith cap budget fuel depth margin
  let text := if mode ≥ 2 then (t.text + U2.potD - 1) / U2.potD else t.text
  let hi := if mode ≥ 2 then t.hiPot else t.hi
  let t1 ← if hi == 0 then IO.monoMsNow else IO.monoMsNow
  let n := if mode ≥ 2 then depth + margin else depth
  let d := 2 ^ n
  let agree := (List.range (n + 1)).takeWhile fun k => t.halt * 2 ^ k / d = hi * 2 ^ k / d
  let k := agree.length - 1
  let bits := binDigits t.halt d k
  let zeros := (bits.toList.takeWhile (· == '0')).length
  IO.println s!"{t.halt} / 2^{n} ≤ Ω_U2 ≤ {hi} / 2^{n}   ({t1 - t0} ms)"
  IO.println s!"  gap {hi - t.halt} / 2^{n}: open text {text}, complete programs still reading {t.data}, undecided after {fuel} steps {t.undec}"
  IO.println s!"  the endpoints share {k} leading bits, {k - zeros} significant: 0.{bits}"

/-! ### `u2-chunks` -/

/-- Each job's cost in nanoseconds with `shift` fewer text bits, in parallel. -/
def u2JobCosts (fuel k shift : Nat) (jobs : Array U2.Job) : IO (Array Nat) := do
  let tasks ← jobs.mapM fun (p, b, s) => IO.asTask do
    let t0 ← IO.monoNanosNow
    let x := U2.u2JobVal fuel k (p, b - shift, s)
    let t1 ← if x.halt + x.text == 0 then IO.monoNanosNow else IO.monoNanosNow
    return t1 - t0
  tasks.mapM fun t => do IO.ofExcept (← IO.wait t)

def showPath (p : List Nat) : String := "[" ++ ", ".intercalate (p.map toString) ++ "]"

def showTally (t : U2.Tally) : String := s!"⟨{t.halt}, {t.text}, {t.data}, {t.undec}⟩"

/-- The numerals of a line, ignoring everything else. -/
def numsOf (l : String) : List Nat :=
  let rec go : List Char → Option Nat → List Nat
    | [], cur => cur.toList
    | c :: cs, cur =>
      if c.isDigit then go cs (some (10 * cur.getD 0 + (c.toNat - '0'.toNat)))
      else cur.toList ++ go cs none
  go l.toList none

def u2JobsFile (base : String) (fuel k depth : Nat) (splits : List (List Nat))
    (cuts : Array (Nat × Nat)) : String :=
  s!"import Chaitin.U2.Jobs\n\n/-! The frontier of `Chaitin.U2.Chunks.{base}`, written by " ++
  s!"`omega u2-chunks`: the text prefixes split into their\nchildren. -/\n\n" ++
  s!"-- u2-chunks fuel {fuel} k {k} depth {depth}\n" ++
  s!"-- cuts {" ".intercalate (cuts.toList.map fun (a, n) => s!"{a} {n}")}\n\n" ++
  s!"namespace Chaitin.U2.Chunks.{base}\n\n" ++
  s!"def splits : List (List Nat) := [\n  " ++
  ",\n  ".intercalate (splits.map showPath) ++ "]\n\n" ++
  s!"end Chaitin.U2.Chunks.{base}\n"

def u2SliceStmt (fuel k depth a n : Nat) (v : U2.Tally) : String :=
  s!"theorem chunk : u2ChunkSum {fuel} {k} {depth} splits {a} {n} = {showTally v} := by native_decide"

def u2SliceFile (base c : String) (i count fuel k depth a n : Nat) (v : U2.Tally) : String :=
  s!"import Chaitin.U2.Chunks.{base}.Jobs\n\n/-! Slice {i} of {count} of " ++
  s!"`Chaitin.U2.Chunks.{base}`, written by `omega u2-chunks`:\njobs {a} to {a + n - 1}. -/\n\n" ++
  s!"namespace Chaitin.U2.Chunks.{base}.{c}\n\nopen Chaitin.U2\n\n" ++
  s!"{u2SliceStmt fuel k depth a n v}\n\nend Chaitin.U2.Chunks.{base}.{c}\n"

/-- The `(a, n)` and value of a slice module written by `u2SliceFile`. -/
def u2ReadSlice (p : System.FilePath) (fuel k depth : Nat) :
    IO (Option (Nat × Nat × U2.Tally)) := do
  for l in ← IO.FS.lines p do
    if l.startsWith "theorem chunk : u2ChunkSum" then
      if let [f, kk, d, a, n, h, t, dd, u] := numsOf (String.ofList (l.toList.drop 27)) then
        if f == fuel && kk == k && d == depth then return some (a, n, ⟨h, t, dd, u⟩)
  return none

def u2TopFile (base : String) (names : Array String) (vals : Array U2.Tally)
    (cuts : Array (Nat × Nat)) (fuel k depth njobs : Nat) : String :=
  let total := vals.foldr (· + ·) 0
  let imports := String.join (names.toList.map fun c => s!"import Chaitin.U2.Chunks.{base}.{c}\n")
  let m := names.size
  let haves := String.join ((List.range m).reverse.map fun i =>
    s!"  have e{i} := u2JobsFrom_step {base}.{names[i]!}.chunk e{i + 1}\n")
  let lo := total.halt
  let hi := total.hiPot
  s!"import Chaitin.U2.JobsSound\n{imports}\n" ++
  s!"/-! The certificate for Ω_U2 with text of at most {depth} bits and data to {depth + k} " ++
  s!"bits, from {m} slices of\nthe {njobs} jobs of `{base}.splits`, written by " ++
  s!"`omega u2-chunks {depth} {k}`. Build it with\n`lake build Chaitin.U2.Chunks.{base}`. -/\n\n" ++
  s!"open scoped ENNReal\n\nnamespace Chaitin.U2.Chunks\n\nopen Chaitin.U2\n\n" ++
  s!"theorem {base}.length : (u2Jobs {base}.splits {depth}).length = {njobs} := by native_decide\n\n" ++
  s!"theorem {base}.total :\n    u2JobsFrom {fuel} {k} {depth} {base}.splits 0 = {showTally total} := by\n" ++
  s!"  have e{m} : u2JobsFrom {fuel} {k} {depth} {base}.splits {(cuts.back?.map fun (a, n) => a + n).getD 0} = 0 :=\n" ++
  s!"    u2JobsFrom_of_length (Nat.le_of_eq {base}.length)\n{haves}  exact e0.trans rfl\n\n" ++
  s!"theorem omega2_bounds_{base} :\n    ({lo} : ℝ≥0∞) / 2 ^ ({depth} + {k}) ≤ Ω_U2 ∧ " ++
  s!"Ω_U2 ≤ {hi} / 2 ^ ({depth} + {k}) :=\n  omega2_bounds_jobs {base}.total rfl rfl\n\n" ++
  s!"/--\ninfo: 'Chaitin.U2.Chunks.omega2_bounds_{base}' depends on axioms: [propext,\n" ++
  ",\n".intercalate ((["Classical.choice", "Quot.sound",
      s!"{base}.length._native.native_decide.ax_1_1"] ++
    names.toList.map fun c => s!"{base}.{c}.chunk._native.native_decide.ax_1_1").map
      (" " ++ ·)) ++ "]\n-/\n" ++
  s!"#guard_msgs in #print axioms omega2_bounds_{base}\n\n" ++
  s!"end Chaitin.U2.Chunks\n"

/-- Write the chunked certificate `Chaitin.U2.Chunks.D<depth>K<k>` under `root`: refine the
frontier where a job's estimated cost (timed with 8 fewer text bits) is more than a quarter of a
slice's share, cut the jobs into about `slices` slices of similar estimated cost, compute the
slices in parallel and write each one as it is done. Running it again with the same arguments
keeps the frontier, the cuts and every slice already written. -/
def u2Chunks (depth k : Nat) (root : System.FilePath) (slices fuel : Nat) : IO Unit := do
  let base := s!"D{depth}K{k}"
  let dir := root / "Chaitin" / "U2" / "Chunks" / base
  let jobsPath := dir / "Jobs.lean"
  let top := root / "Chaitin" / "U2" / "Chunks" / s!"{base}.lean"
  IO.FS.createDirAll dir
  let mut plan : Option (List (List Nat) × Array (Nat × Nat)) := none
  if ← jobsPath.pathExists then
    let ls ← IO.FS.lines jobsPath
    if ls.contains s!"-- u2-chunks fuel {fuel} k {k} depth {depth}" then
      let cutNums := match ls.find? (·.startsWith "-- cuts") with
        | some l => numsOf l
        | none => []
      let rec pairs : List Nat → List (Nat × Nat)
        | a :: n :: r => (a, n) :: pairs r
        | _ => []
      let body := String.join ((ls.toList.dropWhile (!·.startsWith "def splits")).drop 1)
      let paths := (body.splitOn "]").filterMap fun s =>
        match s.splitOn "[" with
        | [_, inner] => some (numsOf inner)
        | _ => none
      plan := some (paths, (pairs cutNums).toArray)
  let (splits, cuts) ← match plan with
    | some p =>
      IO.println s!"resuming {base}: {p.1.length} split prefixes, {p.2.size} slices"
      pure p
    | none => do
      let shift := min 8 depth
      if U2.u2Pot U2.PState.init == 0 then IO.println "the potential is 0 at the empty text"
      -- Split uniformly until there are 256 jobs, so that the timing runs in parallel.
      let mut splits : List (List Nat) := []
      for _ in [0:12] do
        if (U2.u2Jobs splits depth).length ≥ 256 then break
        splits := splits ++ ((U2.u2Jobs splits depth).filter fun (p, b, s) =>
          b ≥ 4 && s.finish.isNone && !splits.contains p).map (·.1)
      let mut known : Std.HashMap (List Nat) Nat := {}
      let mut costs : Array Nat := #[]
      let mut jobs : Array U2.Job := #[]
      repeat
        jobs := (U2.u2Jobs splits depth).toArray
        let todo := jobs.filter fun j => !known.contains j.1
        let c ← u2JobCosts fuel k shift todo
        for j in todo, x in c do
          known := known.insert j.1 x
        costs := jobs.map fun j => known.getD j.1 0
        let total := costs.foldl (· + ·) 0
        let big := (jobs.zip costs).filter fun ((_, b, s), x) =>
          4 * slices * x > total && b ≥ 4 && s.finish.isNone
        IO.println s!"{jobs.size} jobs, estimated {total / 1000000} ms at {depth - shift} bits; splitting {big.size}"
        (← IO.getStdout).flush
        if big.isEmpty then break
        splits := splits ++ big.toList.map (·.1.1)
      let cut := cutSlices costs slices
      let total := costs.foldl (· + ·) 0
      let sliceCost (s : Nat × Nat) := (costs.extract s.1 (s.1 + s.2)).foldl (· + ·) 0
      let mx := cut.foldl (fun m s => max m (sliceCost s)) 0
      IO.println s!"{cut.size} slices; the largest has {mx * 1000 / max total 1 / 10}% of the estimated work"
      for e in ← dir.readDir do
        if e.fileName.startsWith "C" && e.fileName.endsWith ".lean" then IO.FS.removeFile e.path
      writeIfChanged jobsPath (u2JobsFile base fuel k depth splits cut)
      pure (splits, cut)
  let names := sliceNames cuts.size
  let mut vals : Array (Option U2.Tally) := cuts.map fun _ => none
  for i in [0:cuts.size] do
    let p := dir / s!"{names[i]!}.lean"
    if ← p.pathExists then
      if let some (a, n, v) ← u2ReadSlice p fuel k depth then
        if (a, n) == cuts[i]! then vals := vals.set! i (some v)
  let jobsA := (U2.u2Jobs splits depth).toArray
  let todo := (Array.range cuts.size).filter fun i => vals[i]!.isNone
  IO.println s!"{jobsA.size} jobs; computing {todo.size} of the {cuts.size} slices"
  (← IO.getStdout).flush
  let t0 ← IO.monoMsNow
  let tasks ← todo.mapM fun i => do
    let (a, n) := cuts[i]!
    let js := (jobsA.extract a (a + n)).toList.map fun j =>
      Task.spawn fun _ => U2.u2JobVal fuel k j
    IO.mapTasks (fun xs => do
      let v := xs.foldr (· + ·) 0
      writeIfChanged (dir / s!"{names[i]!}.lean")
        (u2SliceFile base names[i]! i cuts.size fuel k depth a n v)
      return v) js
  let mut done := vals
  for i in todo, t in tasks do
    done := done.set! i (some (← IO.ofExcept (← IO.wait t)))
  let t1 ← IO.monoMsNow
  IO.println s!"computed them in {t1 - t0} ms"
  let vs := done.map (·.getD 0)
  writeIfChanged top (u2TopFile base names vs cuts fuel k depth jobsA.size)
  let t := vs.foldr (· + ·) 0
  let n := depth + k
  let d := 2 ^ n
  let hi := t.hiPot
  let agree := (List.range (n + 1)).takeWhile fun j => t.halt * 2 ^ j / d = hi * 2 ^ j / d
  let j := agree.length - 1
  let bits := binDigits t.halt d j
  let zeros := (bits.toList.takeWhile (· == '0')).length
  IO.println s!"{t.halt} / 2^{n} ≤ Ω_U2 ≤ {hi} / 2^{n}"
  IO.println s!"  gap {hi - t.halt}: open text {(t.text + U2.potD - 1) / U2.potD}, still reading {t.data}, undecided {t.undec}"
  IO.println s!"  the endpoints share {j} leading bits, {j - zeros} significant: 0.{bits}"
  IO.println s!"wrote {dir}/ and {top}; build with `lake build Chaitin.U2.Chunks.{base}`"

def usage : String :=
  "usage: omega (u2-table [maxBits] [fuel] | u2-bounds [depth] [fuel] [cap] [budget] [k] | " ++
  "u2-bounds-dead [depth] [fuel] [cap] [budget] | u2-bounds-plain [depth] [fuel] | " ++
  "u2-chunks depth k root [slices] [fuel])\n" ++
  "  `table` and `bounds` are `u2-table` and `u2-bounds`.\n" ++
  "Deprecated machine U: omega u (table [maxBits] [fuel] | bounds [depth] [fuel] [chars] | " ++
  "compare [depth] [fuel] [chars] | chunks depth chars root [slices] [fuel])"

/-- The commands for the deprecated machine `U`, after the prefix `u`. -/
def uMain (args : List String) : IO Unit := do
  let num (i : Nat) (dflt : Nat) := (args[i]? >>= String.toNat?).getD dflt
  match args[0]? with
  | some "bounds" => bounds (num 1 28) (num 2 100) (num 3 3) false
  | some "compare" => bounds (num 1 28) (num 2 100) (num 3 3) true
  | some "table" => table (num 1 42) (num 2 100)
  | some "chunks" =>
    match (args[3]? : Option String) with
    | some root => chunks (num 1 56) (num 2 3) root (num 4 100) (num 5 100)
    | none => IO.println "usage: omega u chunks depth chars root [slices] [fuel]"
  | _ => IO.println usage

def main (args : List String) : IO Unit := do
  let num (i : Nat) (dflt : Nat) := (args[i]? >>= String.toNat?).getD dflt
  match args[0]? with
  | some "u" => uMain args.tail
  | some "u2-table" | some "table" => u2Table (num 1 50) (num 2 10000)
  | some "u2-bounds" | some "bounds" =>
    u2BoundsCmd 2 (num 1 44) (num 2 1000) (num 3 U2.deadCap) (num 4 U2.deadBudget) (num 5 0)
  | some "u2-bounds-dead" =>
    u2BoundsCmd 1 (num 1 44) (num 2 1000) (num 3 U2.deadCap) (num 4 U2.deadBudget) 0
  | some "u2-bounds-plain" => u2BoundsCmd 0 (num 1 44) (num 2 1000) 0 0 0
  | some "u2-chunks" =>
    match (args[3]? : Option String) with
    | some root => u2Chunks (num 1 76) (num 2 0) root (num 4 32) (num 5 1000)
    | none => IO.println "usage: omega u2-chunks depth k root [slices] [fuel]"
  | some "compare" | some "chunks" =>
    IO.println s!"`{args[0]!}` is a command of the deprecated machine U: run `omega u {args[0]!} …`"
  | _ => IO.println usage
