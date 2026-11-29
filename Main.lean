import Chaitin.U.Cli
import Chaitin.U2.Count
import Chaitin.U2.Potential
import Chaitin.U2.Jobs
import Chaitin.U2.ProfileCli
import Chaitin.U2.TextDead
import Chaitin.U2.DataBound
import Chaitin.U2.Adaptive
import Chaitin.U2.HeadroomCli
import Chaitin.U2.LowPot
import Chaitin.U2.Best

/-!
The machine U2:

* `lake exe omega u2-table [maxBits] [fuel]` (or `table`) prints the exact halting counts of the
  machine U2 (`Chaitin.U2.countU2`) next to Table 2 of Calude & Dinneen (2007), and the binary
  digits of the partial sums `Ω^k_{U2}`.
* `lake exe omega u2-bounds [depth] [fuel] [cap] [budget] [k]` (or `bounds`) prints the bounds on
  `Ω_U2` from every word of at most `depth` bits with the check for unreachable `%` and the
  potential bound on open text (`Chaitin.U2.u2TallyPotWith`, proved sound for any `cap` and
  `budget` by `omega2_bounds_potK_with`; the certificates use the defaults `deadCap` and
  `deadBudget`), how the gap splits, and the bits of `Ω_U2` that the interval fixes. With a data
  margin `k` (default 0) it walks the data of complete programs to `depth + k` bits, in units of
  `2^{-(depth+k)}`. `u2-bounds-dead` does the same with open text at full weight
  (`u2TallyDeadWith`, `omega2_bounds_dead_with`), and `u2-bounds-plain` with neither the check
  nor the potential (`u2Tally`, `omega2_bounds`). `u2-bounds-x … [k] [tcap] [tbudget]` compares
  `u2-bounds` without and with the dead check on unfinished text (`Chaitin.U2.TextDead`).
* `lake exe omega u2-profile r k [top] [fuel] [cap] [budget]` (`Chaitin.U2.Profile`) shows where
  the gap and the time of `u2-bounds r fuel cap budget k` go. Untrusted.
* `lake exe omega u2-bounds-b [depth] [fuel] [cap] [budget] [k] [lazy] [loRounds] [hiRounds]`
  is `u2-bounds` with the bounds on the halting mass in data mode at the runs still reading
  (`Chaitin.U2.u2TallyPotB`, `omega2_bounds_potB_with`); `cap`, `budget` and the rounds are those
  of `dataBound`, and the check for unreachable `%` keeps its defaults.
* `lake exe omega u2-bounds-l [depth] [fuel] [k] [qcap] [qbudget] [qrounds]` prints
  `u2-bounds-b` and the same with the lower bound on open text (`Chaitin.U2.u2TallyPotLQ`,
  `omega2_bounds_potLQ`), with precision `−log2(hi − lo)` and the ratio of the run times; the
  `q…` knobs are those of `dataLo` in `qOf`.
* `lake exe omega u2-headroom r extra [top]` and `u2-hfrac L extra` (`Chaitin.U2.Headroom`,
  untrusted) measure how much of the open text charge is real halting mass.
* `lake exe omega u2-adaptive R t td [fuel]` prints the bounds of the adaptive explorer
  (`Chaitin.U2.u2TallyA`, `omega2_bounds_adaptive`) with depth at most `R`: a text prefix stops
  when its open mass is below `2^{-t}`, a data prefix when it is below `2^{-td}`.
* `lake exe omega u2-best R t td [fuel]` is `u2-adaptive` with the dead check on unfinished text,
  `dataBound` with one table per program and the lower bound on open text `potLo`
  (`Chaitin.U2.u2TallyBest`, `omega2_bounds_best`).
  `u2-chunks-best R t td root [slices] [fuel]` and `u2-estimate-best R t td [samples] [threads]`
  are `u2-chunks` and `u2-estimate` for its job value (`u2JobValBest`).

The commands for the deprecated machine `U` are in `Chaitin.U.Cli`, under the prefix `u`.
-/

open Chaitin Chaitin.Cli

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
    IO.println s!"halting words with more than {U2.longEqs} `=` executions: {r.long}"
  unless r.samples.isEmpty do
    IO.println s!"undecided samples: {r.samples}"

/-! ### `u2-bounds` -/

/-- What the explorer uses beyond full weight for every open prefix. -/
inductive BoundsMode where
  /-- Neither the check for unreachable `%` nor the potential (`u2Tally`). -/
  | plain
  /-- The check (`u2TallyDeadWith`). -/
  | dead
  /-- The check and the potential (`u2TallyPotWith`). -/
  | pot

def u2BoundsCmd (mode : BoundsMode) (depth fuel cap budget margin : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let t := match mode with
    | .plain => U2.u2Tally fuel depth
    | .dead => U2.u2TallyDeadWith cap budget fuel depth
    | .pot => U2.u2TallyPotWith cap budget fuel depth margin
  let (text, hi, n) := match mode with
    | .pot => ((t.text + U2.potD - 1) / U2.potD, t.hiPot, depth + margin)
    | _ => (t.text, t.hi, depth)
  -- Branching on `hi` forces the tally before the second clock read.
  let t1 ← if hi == 0 then IO.monoMsNow else IO.monoMsNow
  IO.println s!"{t.halt} / 2^{n} ≤ Ω_U2 ≤ {hi} / 2^{n}   ({t1 - t0} ms)"
  IO.println s!"  gap {hi - t.halt} / 2^{n}: open text {text}, complete programs still reading {t.data}, undecided after {fuel} steps {t.undec}"
  IO.println (sharedLine n t.halt hi)

/-! ### `u2-bounds-x` -/

/-- `u2-bounds` without and with the dead check on unfinished text (`Chaitin.U2.exploreTPX`), the
check run at instruction boundaries (`textCheckWith tcap tbudget`, proved by
`omega2_bounds_potX_with`) and at every text state (`all`): bounds, the split of the gap, and
the text states walked and complete programs reached. -/
def u2BoundsXCmd (depth fuel cap budget margin tcap tbudget : Nat) : IO Unit := do
  let n := depth + margin
  let runs : List (String × U2.TextCheck) :=
    [("no text check", fun _ => false), ("boundary check", U2.textCheckWith tcap tbudget),
     ("check at every state", fun s => U2.textDead tcap tbudget s)]
  for (name, chk) in runs do
    let t0 ← IO.monoMsNow
    let t := U2.u2TallyPotXWith chk cap budget fuel depth margin
    let hi := t.hiPot
    let t1 ← if hi == 0 then IO.monoMsNow else IO.monoMsNow
    let (nt, np) := U2.textNodesX chk depth U2.PState.init
    IO.println s!"{name}: {t.halt} / 2^{n} ≤ Ω_U2 ≤ {hi} / 2^{n}   ({t1 - t0} ms)"
    IO.println s!"  gap {hi - t.halt} / 2^{n}: open text {(t.text + U2.potD - 1) / U2.potD} (raw {t.text} / 2^32), complete programs still reading {t.data}, undecided after {fuel} steps {t.undec}"
    IO.println s!"  text states walked {nt}, complete programs reached {np}"
    IO.println (sharedLine n t.halt hi)

/-! ### `u2-bounds-b` -/

/-- `u2-bounds` with `dataBound` at the runs still reading at the cutoff (`u2TallyPotB`, sound by
`omega2_bounds_potB_with`). -/
def u2BoundsBCmd (depth fuel cap budget margin lazy loR hiR : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let prm : U2.DBParams := ⟨cap, budget, loR, hiR⟩
  let t := U2.u2TallyPotB U2.deadCap U2.deadBudget prm lazy fuel depth margin
  let n := depth + margin
  let lo := t.lo
  let hi := t.hi
  let t1 ← if hi == 0 then IO.monoMsNow else IO.monoMsNow
  IO.println s!"{lo} / 2^{n} ≤ Ω_U2 ≤ {hi} / 2^{n}   ({t1 - t0} ms)"
  IO.println s!"  gap {hi - lo} / 2^{n}: open text {(t.text + U2.potD - 1) / U2.potD}, data-mode bounds {(t.bhi - t.blo + U2.potD - 1) / U2.potD}, still reading without a bound {t.data}, undecided after {fuel} steps {t.undec}"
  IO.println (sharedLine n lo hi)

/-! ### `u2-bounds-l` -/

/-- `u2-bounds-b` and the same with the lower bound `potLo` on the open text (`u2TallyPotL`,
sound by `omega2_bounds_potL_with`). -/
def fmtRatio (a b : Nat) : String :=
  if b == 0 then "-" else
  let i := (a.toFloat / b.toFloat * 100).round.toUInt64.toNat
  let f := toString (i % 100)
  s!"{i / 100}.{if f.length < 2 then "0" ++ f else f}"

/-- `-log2((hi - lo) / 2^n)`, two decimals. -/
def precisionStr (n lo hi : Nat) : String :=
  if hi ≤ lo then "∞" else
  let x := n.toFloat - (hi - lo).toFloat.log2
  let i := (x * 100).round.toUInt64.toNat
  let f := toString (i % 100)
  s!"{i / 100}.{if f.length < 2 then "0" ++ f else f}"

def u2BoundsLCmd (depth fuel margin qcap qbudget qrounds : Nat) : IO Unit := do
  let n := depth + margin
  let up (x : Nat) := (x + U2.potD - 1) / U2.potD
  let t0 ← IO.monoMsNow
  let b := U2.u2TallyPotB U2.deadCap U2.deadBudget U2.dbDefault U2.dbLazy fuel depth margin
  let t1 ← if b.hi == 0 then IO.monoMsNow else IO.monoMsNow
  let l := U2.u2TallyPotLQ U2.deadCap U2.deadBudget U2.dbDefault ⟨qcap, qbudget, qrounds, 0⟩ U2.dbLazy fuel depth margin
  let t2 ← if l.hi == 0 then IO.monoMsNow else IO.monoMsNow
  IO.println s!"u2-bounds-b: {b.lo} / 2^{n} ≤ Ω_U2 ≤ {b.hi} / 2^{n}   ({t1 - t0} ms)"
  IO.println s!"  gap {b.hi - b.lo}: open text {up b.text}, data-mode bounds {up (b.bhi - b.blo)}, still reading {b.data}, undecided {b.undec}"
  IO.println (sharedLine n b.lo b.hi)
  IO.println s!"  precision {precisionStr n b.lo b.hi}"
  IO.println s!"u2-bounds-l: {l.lo} / 2^{n} ≤ Ω_U2 ≤ {l.hi} / 2^{n}   ({t2 - t1} ms)"
  let tlo := l.blo - b.blo
  IO.println s!"  gap {l.hi - l.lo}: open text {up b.text} above, {tlo / U2.potD} below (left {up (b.text - tlo)}), data-mode bounds {up (b.bhi - b.blo)}, still reading {l.data}, undecided {l.undec}"
  IO.println (sharedLine n l.lo l.hi)
  IO.println s!"  precision {precisionStr n l.lo l.hi}; time ratio {fmtRatio (t2 - t1) (t1 - t0)}"

/-! ### `u2-adaptive` -/

/-- The threshold for open mass below `2^{-t}`, in the units `2^{-R} / potD` of `exploreTA`. -/
def u2Thresh (R t : Nat) : Nat := 2 ^ (R + 32) / 2 ^ t

def u2AdaptiveCmd (R t td fuel : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let x := U2.u2TallyA fuel R (u2Thresh R t) (u2Thresh R td)
  let lo := x.lo U2.potD
  let hi := x.hi U2.potD
  let t1 ← if hi == 0 then IO.monoMsNow else IO.monoMsNow
  IO.println s!"{lo} / 2^{R} ≤ Ω_U2 ≤ {hi} / 2^{R}   ({t1 - t0} ms)"
  let up (n : Nat) := (n + U2.potD - 1) / U2.potD
  IO.println s!"  gap {hi - lo} / 2^{R}: open text {up x.text}, data leaves {up (x.dhi - x.dlo)}, undecided after {fuel} steps {x.undec}"
  IO.println s!"  nodes: text {x.tnodes}, data {x.dnodes}"
  IO.println (sharedLine R lo hi)

/-! ### `u2-best` -/

def u2BestCmd (R t td fuel : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let x := U2.u2TallyBest fuel R (u2Thresh R t) (u2Thresh R td)
  let lo := x.lo U2.potD
  let hi := x.hi U2.potD
  let t1 ← if hi == 0 then IO.monoMsNow else IO.monoMsNow
  IO.println s!"{lo} / 2^{R} ≤ Ω_U2 ≤ {hi} / 2^{R}   ({t1 - t0} ms)"
  let up (n : Nat) := (n + U2.potD - 1) / U2.potD
  IO.println s!"  gap {hi - lo} / 2^{R}: open text and data leaves {up (x.text + x.dhi - x.dlo)} (open text above {up x.text}), undecided after {fuel} steps {x.undec}"
  IO.println s!"  nodes: text {x.tnodes}, data {x.dnodes}"
  IO.println (sharedLine R lo hi)

/-! ### `u2-run` -/

/-- Splits for `u2Jobs`: refine every unfinished job with at least 8 text bits left, level by
level, until there are at least `target` jobs. Any splits give sound bounds
(`omega2_bounds_jobsBest`), but a job does not apply the text check at its own root, so finer
splits lose a little: at depth 60, 460 jobs give the bounds of `u2-best`, 1352 a slightly wider
gap. -/
def runSplits (R target : Nat) : List (List Nat) := Id.run do
  let mut splits : List (List Nat) := []
  for _ in [0:R / 4] do
    let jobs := U2.u2Jobs splits R
    if jobs.length ≥ target then break
    let more := jobs.filter fun (_, b, s) => b ≥ 8 && s.finish.isNone
    if more.isEmpty then break
    splits := splits ++ more.map (·.1)
  return splits

/-- The proved program, run: `u2JobsFromBest fuel E Ed R splits 0` with the jobs evaluated in
parallel. `omega2_bounds_jobsBest` proves that its `lo` and `hi` bound `Ω_U2`. The only code
here outside the proved definitions is the parallel map, which evaluates the same list
`(u2Jobs splits R).map (u2JobValBest fuel E Ed)` and sums it with the same `foldr`. -/
def u2RunCmd (R t td fuel target : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let E := u2Thresh R t
  let Ed := u2Thresh R td
  let splits := runSplits R target
  let jobs := U2.u2Jobs splits R
  IO.println s!"{jobs.length} jobs"
  (← IO.getStdout).flush
  let tasks := jobs.map fun j => Task.spawn (prio := .dedicated) fun _ => U2.u2JobValBest fuel E Ed j
  let x := (tasks.map Task.get).foldr (· + ·) 0
  let lo := x.lo U2.potD
  let hi := x.hi U2.potD
  let t1 ← if hi == 0 then IO.monoMsNow else IO.monoMsNow
  IO.println s!"{lo} / 2^{R} ≤ Ω_U2 ≤ {hi} / 2^{R}   ({t1 - t0} ms)"
  let up (n : Nat) := (n + U2.potD - 1) / U2.potD
  IO.println s!"  gap {hi - lo} / 2^{R}: open text and data leaves {up (x.text + x.dhi - x.dlo)} (open text above {up x.text}), undecided after {fuel} steps {x.undec}"
  IO.println (sharedLine R lo hi)
  IO.println s!"  by omega2_bounds_jobsBest: u2JobsFromBest {fuel} (u2Thresh {R} {t}) (u2Thresh {R} {td}) {R} (runSplits {R} {target}) 0"

/-! ### `u2-chunks` -/

/-- What `u2-chunks` and `u2-chunks-best` write: the job value, its slice statements and the root
module. -/
structure ChunkMode (τ : Type) where
  base : String
  /-- The line of the jobs file that names the settings, to resume only with the same ones. -/
  header : String
  /-- The command, for the docstrings. -/
  cmd : String
  /-- The module that defines the job value, imported by the jobs file. -/
  imp : String
  /-- The total exponent `n` of the units `2^{-n}`. -/
  n : Nat
  val : U2.Job → τ
  /-- Forces a value (branching on it) before a clock read. -/
  force : τ → Bool
  /-- The statement of slice `(a, n)`. -/
  stmt : Nat → Nat → τ → String
  /-- The `(a, n)` and value of a slice statement written by `stmt`, if its settings match. -/
  read : String → Option (Nat × Nat × τ)
  /-- The root module from the slice names, their values, the cuts and the number of jobs. -/
  top : Array String → Array τ → Array (Nat × Nat) → Nat → String
  /-- The bounds `(lo, hi)` in units of `2^{-n}`, and a line on the gap. -/
  summary : τ → Nat × Nat × String

/-- Each job's cost in nanoseconds with `shift` fewer text bits, in parallel. -/
def jobCosts {τ : Type} (m : ChunkMode τ) (shift : Nat) (jobs : Array U2.Job) : IO (Array Nat) := do
  let tasks ← jobs.mapM fun (p, b, s) => IO.asTask do
    let t0 ← IO.monoNanosNow
    let x := m.val (p, b - shift, s)
    let t1 ← if m.force x then IO.monoNanosNow else IO.monoNanosNow
    return t1 - t0
  tasks.mapM fun t => do IO.ofExcept (← IO.wait t)

def showPath (p : List Nat) : String := "[" ++ ", ".intercalate (p.map toString) ++ "]"

def showTally (t : U2.Tally) : String := s!"⟨{t.halt}, {t.text}, {t.data}, {t.undec}⟩"

def showATally (t : U2.ATally) : String :=
  s!"⟨{t.halt}, {t.undec}, {t.text}, {t.dlo}, {t.dhi}, {t.tnodes}, {t.dnodes}⟩"

/-- The numerals of a line, ignoring everything else. -/
def numsOf (l : String) : List Nat :=
  let rec go : List Char → Option Nat → List Nat
    | [], cur => cur.toList
    | c :: cs, cur =>
      if c.isDigit then go cs (some (10 * cur.getD 0 + (c.toNat - '0'.toNat)))
      else cur.toList ++ go cs none
  go l.toList none

def jobsFile {τ : Type} (m : ChunkMode τ) (splits : List (List Nat)) (cuts : Array (Nat × Nat)) :
    String :=
  s!"import {m.imp}\n\n/-! The frontier of `Chaitin.U2.Chunks.{m.base}`, written by " ++
  s!"`omega {m.cmd}`: the text prefixes split into their\nchildren. -/\n\n" ++
  s!"{m.header}\n" ++
  s!"-- cuts {" ".intercalate (cuts.toList.map fun (a, n) => s!"{a} {n}")}\n\n" ++
  s!"namespace Chaitin.U2.Chunks.{m.base}\n\n" ++
  s!"def splits : List (List Nat) := [\n  " ++
  ",\n  ".intercalate (splits.map showPath) ++ "]\n\n" ++
  s!"end Chaitin.U2.Chunks.{m.base}\n"

def sliceFile {τ : Type} (m : ChunkMode τ) (c : String) (i count a n : Nat) (v : τ) : String :=
  s!"import Chaitin.U2.Chunks.{m.base}.Jobs\n\n/-! Slice {i} of {count} of " ++
  s!"`Chaitin.U2.Chunks.{m.base}`, written by `omega {m.cmd}`:\njobs {a} to {a + n - 1}. -/\n\n" ++
  s!"namespace Chaitin.U2.Chunks.{m.base}.{c}\n\nopen Chaitin.U2\n\n" ++
  s!"{m.stmt a n v}\n\nend Chaitin.U2.Chunks.{m.base}.{c}\n"

/-- The `(a, n)` and value of a slice module written by `sliceFile`. -/
def readSlice {τ : Type} (m : ChunkMode τ) (p : System.FilePath) : IO (Option (Nat × Nat × τ)) := do
  for l in ← IO.FS.lines p do
    if let some r := m.read l then return some r
  return none

/-- The axioms of a root module's headline theorem. -/
def chunkAxioms (base : String) (names : Array String) (thm : String) : String :=
  s!"/--\ninfo: 'Chaitin.U2.Chunks.{thm}' depends on axioms: [propext,\n" ++
  ",\n".intercalate ((["Classical.choice", "Quot.sound",
      s!"{base}.length._native.native_decide.ax_1_1"] ++
    names.toList.map fun c => s!"{base}.{c}.chunk._native.native_decide.ax_1_1").map
      (" " ++ ·)) ++ "]\n-/\n" ++
  s!"#guard_msgs in #print axioms {thm}\n\n"

/-- The `have` chain from the last slice down to the first. -/
def chunkHaves (base step : String) (names : Array String) : String :=
  String.join ((List.range names.size).reverse.map fun i =>
    s!"  have e{i} := {step} {base}.{names[i]!}.chunk e{i + 1}\n")

def u2Mode (fuel k depth : Nat) : ChunkMode U2.Tally :=
  let base := s!"D{depth}K{k}"
  { base, header := s!"-- u2-chunks fuel {fuel} k {k} depth {depth}", cmd := s!"u2-chunks {depth} {k}",
    imp := "Chaitin.U2.Jobs",
    n := depth + k, val := U2.u2JobVal fuel k, force := fun x => x.halt + x.text == 0
    stmt := fun a n v =>
      s!"theorem chunk : u2ChunkSum {fuel} {k} {depth} splits {a} {n} = {showTally v} := by native_decide"
    read := fun l =>
      if l.startsWith "theorem chunk : u2ChunkSum" then
        match numsOf (String.ofList (l.toList.drop 27)) with
        | [f, kk, d, a, n, h, t, dd, u] =>
          if f == fuel && kk == k && d == depth then some (a, n, ⟨h, t, dd, u⟩) else none
        | _ => none
      else none
    top := fun names vals cuts njobs =>
      let total := vals.foldr (· + ·) 0
      let imports := String.join (names.toList.map fun c => s!"import Chaitin.U2.Chunks.{base}.{c}\n")
      let m := names.size
      s!"import Chaitin.U2.JobsSound\n{imports}\n" ++
      s!"/-! The certificate for Ω_U2 with text of at most {depth} bits and data to {depth + k} " ++
      s!"bits, from {m} slices of\nthe {njobs} jobs of `{base}.splits`, written by " ++
      s!"`omega u2-chunks {depth} {k}`. Build it with\n`lake build Chaitin.U2.Chunks.{base}`. -/\n\n" ++
      s!"open scoped ENNReal\n\nnamespace Chaitin.U2.Chunks\n\nopen Chaitin.U2\n\n" ++
      s!"theorem {base}.length : (u2Jobs {base}.splits {depth}).length = {njobs} := by native_decide\n\n" ++
      s!"theorem {base}.total :\n    u2JobsFrom {fuel} {k} {depth} {base}.splits 0 = {showTally total} := by\n" ++
      s!"  have e{m} : u2JobsFrom {fuel} {k} {depth} {base}.splits {(cuts.back?.map fun (a, n) => a + n).getD 0} = 0 :=\n" ++
      s!"    u2JobsFrom_of_length (Nat.le_of_eq {base}.length)\n{chunkHaves base "u2JobsFrom_step" names}  exact e0.trans rfl\n\n" ++
      s!"theorem omega2_bounds_{base} :\n    ({total.halt} : ℝ≥0∞) / 2 ^ ({depth} + {k}) ≤ Ω_U2 ∧ " ++
      s!"Ω_U2 ≤ {total.hiPot} / 2 ^ ({depth} + {k}) :=\n  omega2_bounds_jobs {base}.total rfl rfl\n\n" ++
      chunkAxioms base names s!"omega2_bounds_{base}" ++
      s!"end Chaitin.U2.Chunks\n"
    summary := fun t =>
      (t.halt, t.hiPot, s!"open text {(t.text + U2.potD - 1) / U2.potD}, still reading {t.data}, undecided {t.undec}") }

/-- The combined job value with thresholds `E` and `Ed` (`u2-best R t td`). -/
def u2BestMode (fuel R t td : Nat) : ChunkMode U2.ATally :=
  let base := s!"B{R}T{t}D{td}"
  let E := u2Thresh R t
  let Ed := u2Thresh R td
  { base, header := s!"-- u2-chunks-best fuel {fuel} R {R} E {E} Ed {Ed}",
    cmd := s!"u2-chunks-best {R} {t} {td}", imp := "Chaitin.U2.Best", n := R, val := U2.u2JobValBest fuel E Ed,
    force := fun x => x.halt + x.text == 0
    stmt := fun a n v =>
      s!"theorem chunk : u2ChunkSumBest {fuel} {E} {Ed} {R} splits {a} {n} = {showATally v} := by native_decide"
    read := fun l =>
      if l.startsWith "theorem chunk : u2ChunkSumBest" then
        match numsOf (String.ofList (l.toList.drop 31)) with
        | [f, e, ed, r, a, n, h, u, x, dl, dh, tn, dn] =>
          if f == fuel && e == E && ed == Ed && r == R then some (a, n, ⟨h, u, x, dl, dh, tn, dn⟩)
          else none
        | _ => none
      else none
    top := fun names vals cuts njobs =>
      let total := vals.foldr (· + ·) 0
      let imports := String.join (names.toList.map fun c => s!"import Chaitin.U2.Chunks.{base}.{c}\n")
      let m := names.size
      s!"import Chaitin.U2.BestSound\n{imports}\n" ++
      s!"/-! The certificate for Ω_U2 from the combined explorer with depth at most {R}, text " ++
      s!"stopping below 2^-{t} and data below\n2^-{td}, from {m} slices of the {njobs} jobs of " ++
      s!"`{base}.splits`, written by `omega u2-chunks-best {R} {t} {td}`.\nBuild it with " ++
      s!"`lake build Chaitin.U2.Chunks.{base}`. -/\n\n" ++
      s!"open scoped ENNReal\n\nnamespace Chaitin.U2.Chunks\n\nopen Chaitin.U2\n\n" ++
      s!"theorem {base}.length : (u2Jobs {base}.splits {R}).length = {njobs} := by native_decide\n\n" ++
      s!"theorem {base}.total :\n    u2JobsFromBest {fuel} {E} {Ed} {R} {base}.splits 0 =\n      {showATally total} := by\n" ++
      s!"  have e{m} : u2JobsFromBest {fuel} {E} {Ed} {R} {base}.splits {(cuts.back?.map fun (a, n) => a + n).getD 0} = 0 :=\n" ++
      s!"    u2JobsFromBest_of_length (Nat.le_of_eq {base}.length)\n{chunkHaves base "u2JobsFromBest_step" names}  exact e0.trans rfl\n\n" ++
      s!"theorem omega2_bounds_{base} :\n    ({total.lo U2.potD} : ℝ≥0∞) / 2 ^ {R} ≤ Ω_U2 ∧ " ++
      s!"Ω_U2 ≤ {total.hi U2.potD} / 2 ^ {R} :=\n  omega2_bounds_jobsBest {base}.total rfl rfl\n\n" ++
      chunkAxioms base names s!"omega2_bounds_{base}" ++
      s!"end Chaitin.U2.Chunks\n"
    summary := fun x =>
      let up (n : Nat) := (n + U2.potD - 1) / U2.potD
      (x.lo U2.potD, x.hi U2.potD,
        s!"open text and data leaves {up (x.text + x.dhi - x.dlo)} (open text above {up x.text}), undecided {x.undec}") }

/-- Write the chunked certificate `Chaitin.U2.Chunks.<base>` of `m` under `root`, with frontier
depth `depth`: refine the frontier where a job's estimated cost (timed with 8 fewer text bits)
is more than a quarter of a slice's share, cut the jobs into about `slices` slices of similar
estimated cost, compute the slices in parallel and write each one as it is done. Running it
again with the same arguments keeps the frontier, the cuts and every slice already written. -/
def chunksWith {τ : Type} [Add τ] [Zero τ] (m : ChunkMode τ) (depth : Nat)
    (root : System.FilePath) (slices : Nat) : IO Unit := do
  let base := m.base
  let dir := root / "Chaitin" / "U2" / "Chunks" / base
  let jobsPath := dir / "Jobs.lean"
  let top := root / "Chaitin" / "U2" / "Chunks" / s!"{base}.lean"
  IO.FS.createDirAll dir
  let mut plan : Option (List (List Nat) × Array (Nat × Nat)) := none
  if ← jobsPath.pathExists then
    let ls ← IO.FS.lines jobsPath
    if ls.contains m.header then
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
        let c ← jobCosts m shift todo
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
      writeIfChanged jobsPath (jobsFile m splits cut)
      pure (splits, cut)
  let names := sliceNames cuts.size
  let mut vals : Array (Option τ) := cuts.map fun _ => none
  for i in [0:cuts.size] do
    let p := dir / s!"{names[i]!}.lean"
    if ← p.pathExists then
      if let some (a, n, v) ← readSlice m p then
        if (a, n) == cuts[i]! then vals := vals.set! i (some v)
  let jobsA := (U2.u2Jobs splits depth).toArray
  let todo := (Array.range cuts.size).filter fun i => vals[i]!.isNone
  IO.println s!"{jobsA.size} jobs; computing {todo.size} of the {cuts.size} slices"
  (← IO.getStdout).flush
  let t0 ← IO.monoMsNow
  let tasks ← todo.mapM fun i => do
    let (a, n) := cuts[i]!
    let js := (jobsA.extract a (a + n)).toList.map fun j => Task.spawn fun _ => m.val j
    IO.mapTasks (fun xs => do
      let v := xs.foldr (· + ·) 0
      writeIfChanged (dir / s!"{names[i]!}.lean") (sliceFile m names[i]! i cuts.size a n v)
      return v) js
  let mut done := vals
  for i in todo, t in tasks do
    done := done.set! i (some (← IO.ofExcept (← IO.wait t)))
  let t1 ← IO.monoMsNow
  IO.println s!"computed them in {t1 - t0} ms"
  let vs := done.map (·.getD 0)
  writeIfChanged top (m.top names vs cuts jobsA.size)
  let (lo, hi, line) := m.summary (vs.foldr (· + ·) 0)
  IO.println s!"{lo} / 2^{m.n} ≤ Ω_U2 ≤ {hi} / 2^{m.n}"
  IO.println s!"  gap {hi - lo}: {line}"
  IO.println (sharedLine m.n lo hi)
  IO.println s!"wrote {dir}/ and {top}; build with `lake build Chaitin.U2.Chunks.{base}`"

def u2Chunks (depth k : Nat) (root : System.FilePath) (slices fuel : Nat) : IO Unit :=
  chunksWith (u2Mode fuel k depth) depth root slices

def u2ChunksBest (R t td : Nat) (root : System.FilePath) (slices fuel : Nat) : IO Unit :=
  chunksWith (u2BestMode fuel R t td) R root slices

/-! ### `u2-estimate` -/

/-- Each job's time in nanoseconds and tally with `shift` fewer text bits, in parallel. -/
def u2JobProxies (jv : U2.Job → U2.Tally) (shift : Nat) (jobs : Array U2.Job) :
    IO (Array (Nat × U2.Tally)) := do
  let tasks ← jobs.mapM fun (p, b, s) => IO.asTask do
    let t0 ← IO.monoNanosNow
    let x := jv (p, b - shift, s)
    -- Branching on the tally forces it before the second clock read.
    let t1 ← if x.halt + x.text == 0 then IO.monoNanosNow else IO.monoNanosNow
    return (t1 - t0, x)
  tasks.mapM fun t => do IO.ofExcept (← IO.wait t)

/-- An estimated total and its variance. -/
instance : Inhabited U2.Tally := ⟨0⟩

instance : Inhabited U2.PState := ⟨U2.PState.init⟩

structure Est where
  val : Float
  var : Float
  deriving Inhabited

instance : Add Est := ⟨fun a b => ⟨a.val + b.val, a.var + b.var⟩⟩

instance : Zero Est := ⟨⟨0, 0⟩⟩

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

/-- `x` with `d` decimals (negative numbers print as 0). -/
def fmtF (x : Float) (d : Nat := 1) : String :=
  let m := 10 ^ d
  let i := (x * m.toFloat).round.toUInt64.toNat
  if d == 0 then toString i
  else
    let f := toString (i % m)
    s!"{i / m}.{String.ofList (List.replicate (d - f.length) '0')}{f}"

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

/-- Estimate the cost and the result of a chunked certificate (`u2-chunks r k`, or
`u2-chunks-best`) with the job value `jv` in units of `2^{-n}`, without running it: build a frontier
as `u2-chunks` does (a finer one, so that the sample has more jobs), time and tally every job with `shift` fewer text bits, stratify the jobs by
that cost, run a random sample (seeded) from every stratum at the full depth within a time
budget, and scale the sampled times and tallies up to all jobs. Untrusted: nothing here is a
proof. -/
def u2EstimateWith (label : String) (jv : U2.Job → U2.Tally) (r n samples threads fuel : Nat) :
    IO Unit := do
  let hw := max 1 (System.Platform.Internal.getHardwareConcurrency ()).toNat
  let threads := if threads == 0 then hw else threads
  let shift := if r ≤ 76 then min 8 r else r - 68
  let strataWanted := 8
  let tStart ← IO.monoMsNow
  IO.println s!"{label}: an untrusted estimate from sampled runs, not a proof"
  let mut splits : List (List Nat) := []
  for _ in [0:12] do
    if (U2.u2Jobs splits r).length ≥ 256 then break
    splits := splits ++ ((U2.u2Jobs splits r).filter fun (p, b, s) =>
      b ≥ 4 && s.finish.isNone && !splits.contains p).map (·.1)
  let mut known : Std.HashMap (List Nat) (Nat × U2.Tally) := {}
  let mut jobs : Array U2.Job := #[]
  let mut px : Array (Nat × U2.Tally) := #[]
  let mut rounds := 0
  repeat
    jobs := (U2.u2Jobs splits r).toArray
    let todo := jobs.filter fun j => !known.contains j.1
    let c ← u2JobProxies jv shift todo
    for j in todo, x in c do
      known := known.insert j.1 x
    px := jobs.map fun j => known.getD j.1 (0, 0)
    let total := px.foldl (· + ·.1) 0
    let big := (jobs.zip px).filter fun ((_, b, s), (x, _)) =>
      4 * 64 * x > total && b ≥ 4 && s.finish.isNone
    rounds := rounds + 1
    if big.isEmpty || rounds ≥ 8 || (← IO.monoMsNow) - tStart > 40000 then break
    splits := splits ++ big.toList.map (·.1.1)
  let tProxy ← IO.monoMsNow
  let pxTotal := px.foldl (· + ·.1) 0
  IO.println s!"frontier: {jobs.size} jobs ({splits.length} split prefixes); every job run with {shift} fewer text bits: {pxTotal / 1000000} ms CPU, {tProxy - tStart} ms wall with the refinement"
  (← IO.getStdout).flush
  let scale := jobs.map fun (_, b, _) => 2 ^ (min b shift)
  let lo0 := (Array.range jobs.size).foldl (fun a i => a + scale[i]! * px[i]!.2.halt) 0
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
  let grace := 25000
  let workers := hw
  let deadline := tProxy + budget
  let refs ← (Array.range workers).mapM fun _ =>
    IO.mkRef (#[] : Array (Nat × Nat × Nat × U2.Tally))
  let curs ← (Array.range workers).mapM fun _ => IO.mkRef (none : Option (Nat × Nat × Nat))
  let next ← IO.mkRef 0
  let tasks ← (refs.zip curs).mapM fun (rf, cur) => IO.asTask (prio := .dedicated) do
    repeat
      if (← IO.monoMsNow) ≥ deadline then break
      let i ← next.modifyGet fun i => (i, i + 1)
      if i ≥ queue.size then break
      let (h, j) := queue[i]!
      let t0 ← IO.monoNanosNow
      cur.set (some (h, j, t0))
      let x := jv jobs[j]!
      -- Branching on the tally forces it before the second clock read.
      let t1 ← if x.halt + x.text == 0 then IO.monoNanosNow else IO.monoNanosNow
      rf.modify (·.push (h, j, t1 - t0, x))
      cur.set none
  repeat
    if ← tasks.allM fun t => (IO.hasFinished t : IO Bool) then break
    if (← IO.monoMsNow) ≥ deadline + grace then break
    IO.sleep 100
  let tSample ← IO.monoMsNow
  let now ← IO.monoNanosNow
  let mut res : Array (Nat × Nat × Nat × U2.Tally) := #[]
  for rf in refs do
    res := res ++ (← rf.get)
  -- Runs still going: their elapsed time is a lower bound on their time; their tally is unknown.
  let mut censored : Array (Nat × Nat × Nat × U2.Tally) := #[]
  for t in tasks, cur in curs do
    if !(← IO.hasFinished t) then
      if let some (h, j, t0) ← cur.get then censored := censored.push (h, j, now - t0, 0)
  let unfinished := censored.size
  let cut := res.size + censored.size < queue.size
  IO.println s!"sampled {res.size} of {queue.size} queued jobs (up to {quota} per stratum) on {workers} threads in {tSample - tProxy} ms; sampling budget {budget / 1000} s{if cut then ", which cut the sample short" else ""}"
  if unfinished > 0 then
    IO.println s!"  {unfinished} runs were still going after a grace of {grace / 1000} s: they count at their elapsed time in the CPU time, which is then a lower bound, and not in the gap (biased low where they are)"
  -- The quantities: full-depth `y` against the proxy `x`, per job.
  let potD := U2.potD.toFloat
  let gapOf (t : U2.Tally) : Float := t.data.toFloat + t.undec.toFloat + t.text.toFloat / potD
  let qs : Array (String × Bool × (Nat → Nat → U2.Tally → Float) × (Nat → Float)) := #[
    ("time", true, fun _ ns _ => ns.toFloat, fun j => px[j]!.1.toFloat),
    ("halt", false, fun j _ t => Float.ofInt ((t.halt : Int) - (scale[j]! * px[j]!.2.halt : Nat)),
      fun _ => 0),
    ("text", true, fun _ _ t => t.text.toFloat / potD,
      fun j => (scale[j]! * px[j]!.2.text).toFloat / potD),
    ("data", true, fun _ _ t => t.data.toFloat, fun j => (scale[j]! * px[j]!.2.data).toFloat),
    ("undec", true, fun _ _ t => t.undec.toFloat, fun j => (scale[j]! * px[j]!.2.undec).toFloat),
    ("gap", true, fun _ _ t => gapOf t, fun j => scale[j]!.toFloat * gapOf px[j]!.2)]
  let est (smp : Array (Nat × Nat × Nat × U2.Tally))
      (q : String × Bool × (Nat → Nat → U2.Tally → Float) × (Nat → Float)) : Est := Id.run do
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
  let ci (e : Est) (unit : Float) (d : Nat := 1) : String :=
    let s := 1.96 * e.var.sqrt
    s!"{fmtF (e.val / unit) d} (95%: {fmtF ((e.val - s) / unit) d} to {fmtF ((e.val + s) / unit) d})"
  let cpu := es[0]!
  let cpuS := cpu.val / 1e9
  let maxJob := (res ++ censored).foldl (fun m (_, _, ns, _) => max m ns) 0
  let wall := max (cpuS / threads.toFloat) (maxJob.toFloat / 1e9)
  IO.println s!"estimated CPU time: {if unfinished > 0 then "at least " else ""}{ci cpu 1e9} s, summed over the jobs as timed on {workers} threads"
  IO.println s!"estimated wall time on {threads} threads: {if unfinished > 0 then "at least " else ""}{fmtF wall 2} s (CPU / threads with perfect balance, or the largest sampled job, {fmtF (maxJob.toFloat / 1e9) 2} s, if longer)"
  let gap := es[5]!
  IO.println s!"estimated gap: {ci gap 1 0} / 2^{n}"
  IO.println s!"  open text {fmtF es[2]!.val 0}, complete programs still reading {fmtF es[3]!.val 0}, undecided after {fuel} steps {fmtF es[4]!.val 0}"
  let loEst := lo0 + (max (0 : Float) es[1]!.val).round.toUInt64.toNat
  IO.println s!"lo: at least {lo0} / 2^{n} (exact: the halting mass at {r - shift} text bits, scaled), estimated {loEst} ± {fmtF (1.96 * es[1]!.var.sqrt) 0} (95%)"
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
  let cert := 2 * wall
  IO.println s!"a full certificate (the chunks, then lake build of the slices, about twice the wall time): about {fmtF cert 0} s on {threads} threads, which {if cert < 180 then "looks like it fits" else "does not fit"} in 3 minutes; one thread at most about {fmtF cpuS 0} s (a thread running alone is faster than one of {workers})"
  IO.println s!"done in {(← IO.monoMsNow) - tStart} ms"
  (← IO.getStdout).flush
  if unfinished > 0 then IO.Process.exit 0

def u2Estimate (r k samples threads fuel : Nat) : IO Unit :=
  u2EstimateWith s!"u2-estimate r {r} k {k} fuel {fuel}" (U2.u2JobVal fuel k) r (r + k) samples
    threads fuel

/-- The combined job value as a `Tally` for the estimate: the lower charges (data leaves and
open text) go to the lower bound, and the width of all charges to the open text. -/
def bestAsTally (x : U2.ATally) : U2.Tally :=
  ⟨x.halt + x.dlo / U2.potD, x.text + x.dhi - x.dlo, 0, x.undec⟩

def u2EstimateBest (R t td samples threads fuel : Nat) : IO Unit :=
  u2EstimateWith s!"u2-estimate-best R {R} t {t} td {td} fuel {fuel}"
    (fun j => bestAsTally (U2.u2JobValBest fuel (u2Thresh R t) (u2Thresh R td) j)) R R samples
    threads fuel

def usage : String :=
  "usage: omega (u2-table [maxBits] [fuel] | u2-bounds [depth] [fuel] [cap] [budget] [k] | " ++
  "u2-bounds-b [depth] [fuel] [cap] [budget] [k] [lazy] [loRounds] [hiRounds] | " ++
  "u2-bounds-dead [depth] [fuel] [cap] [budget] | u2-bounds-plain [depth] [fuel] | " ++
  "u2-bounds-x [depth] [fuel] [cap] [budget] [k] [tcap] [tbudget] | " ++
  "u2-bounds-l [depth] [fuel] [k] [qcap] [qbudget] [qrounds] | " ++
  "u2-headroom r extra [top] | u2-hfrac L extra | " ++
  "u2-adaptive R t td [fuel] | " ++
  "u2-chunks depth k root [slices] [fuel] | u2-estimate r k [samples] [threads] | " ++
  "u2-best R t td [fuel] | u2-chunks-best R t td root [slices] [fuel] | " ++
  "u2-estimate-best R t td [samples] [threads] | " ++
  "u2-profile r k [top] [fuel] [cap] [budget])\n" ++
  "  `u2-estimate` estimates the time and result of `u2-chunks r k` from sampled runs, within\n" ++
  "  3 minutes; it is untrusted (timings and sampling, not a proof).\n" ++
  "  `u2-profile` shows where the gap and the time of `u2-bounds r … k` go (untrusted).\n" ++
  "  `table` and `bounds` are `u2-table` and `u2-bounds`.\n" ++
  "Deprecated machine U: omega u (table [maxBits] [fuel] | bounds [depth] [fuel] [chars] | " ++
  "compare [depth] [fuel] [chars] | chunks depth chars root [slices] [fuel])"

def main (args : List String) : IO Unit := do
  let num (i : Nat) (dflt : Nat) := (args[i]? >>= String.toNat?).getD dflt
  match args[0]? with
  | some "u" => U.Cli.uMain usage args.tail
  | some "u2-table" | some "table" => u2Table (num 1 50) (num 2 10000)
  | some "u2-bounds" | some "bounds" =>
    u2BoundsCmd .pot (num 1 44) (num 2 1000) (num 3 U2.deadCap) (num 4 U2.deadBudget) (num 5 0)
  | some "u2-bounds-b" =>
    u2BoundsBCmd (num 1 44) (num 2 1000) (num 3 U2.dbDefault.cap) (num 4 U2.dbDefault.budget)
      (num 5 0) (num 6 U2.dbLazy) (num 7 U2.dbDefault.loRounds) (num 8 U2.dbDefault.hiRounds)
  | some "u2-bounds-dead" =>
    u2BoundsCmd .dead (num 1 44) (num 2 1000) (num 3 U2.deadCap) (num 4 U2.deadBudget) 0
  | some "u2-bounds-plain" => u2BoundsCmd .plain (num 1 44) (num 2 1000) 0 0 0
  | some "u2-bounds-x" =>
    u2BoundsXCmd (num 1 44) (num 2 1000) (num 3 U2.deadCap) (num 4 U2.deadBudget) (num 5 0)
      (num 6 U2.textCap) (num 7 U2.textBudget)
  | some "u2-chunks" =>
    match (args[3]? : Option String) with
    | some root => u2Chunks (num 1 76) (num 2 0) root (num 4 32) (num 5 1000)
    | none => IO.println "usage: omega u2-chunks depth k root [slices] [fuel]"
  | some "u2-adaptive" => u2AdaptiveCmd (num 1 48) (num 2 50) (num 3 50) (num 4 1000)
  | some "u2-best" => u2BestCmd (num 1 48) (num 2 50) (num 3 50) (num 4 1000)
  | some "u2-run" => u2RunCmd (num 1 60) (num 2 (num 1 60)) (num 3 0) (num 4 1000) (num 5 300)
  | some "u2-estimate" => u2Estimate (num 1 76) (num 2 4) (num 3 256) (num 4 0) 1000
  | some "u2-estimate-best" =>
    u2EstimateBest (num 1 72) (num 2 72) (num 3 0) (num 4 256) (num 5 0) 1000
  | some "u2-chunks-best" =>
    match (args[4]? : Option String) with
    | some root => u2ChunksBest (num 1 72) (num 2 72) (num 3 0) root (num 5 32) (num 6 1000)
    | none => IO.println "usage: omega u2-chunks-best R t td root [slices] [fuel]"
  | some "u2-profile" =>
    U2.Profile.u2Profile (num 1 52) (num 2 0) (num 3 30) (num 4 1000) (num 5 U2.deadCap)
      (num 6 U2.deadBudget)
  | some "u2-bounds-l" => u2BoundsLCmd (num 1 44) (num 2 1000) (num 3 0) (num 4 64) (num 5 2000) (num 6 200)
  | some "u2-headroom" => U2.Headroom.u2Headroom (num 1 40) (num 2 16) (num 3 20)
  | some "u2-hfrac" => U2.Headroom.u2HaltFrac (num 1 12) (num 2 16)
  | some "compare" | some "chunks" =>
    IO.println s!"`{args[0]!}` is a command of the deprecated machine U: run `omega u {args[0]!} …`"
  | _ => IO.println usage
