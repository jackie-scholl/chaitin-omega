module

public import Chaitin.U2.Compare

/-!
# `omega u2-study`: where the gap and the time of `u2-run` go

`u2-study R [every] [seed] [extra] [msample] [target]` values the jobs of `u2-run R` (the splits
`runSplits R target`) with an instrumented copy of the job value `u2JobVal` and prints (the copy
computes the text check and `qOf` per child, as `jobValQ` does, with the same values as
`u2JobVal` by `Chaitin.U2.u2JobVal_eq`):

* the gap split into open text (upper charge `2^b · pot`, lower charge `2^b · potL`), data leaves
  and undecided runs, which `Tally` cannot do since it merges the lower charges of open text into
  `dlo`;
* the open text by bits left, parser mode, registers, finished instructions and the reason the
  lower charge is `0`;
* with `extra > 0`, every `msample`-th open text leaf explored `extra` more bits with the combined
  explorer, which brackets the true mass below it: how much of the open text is real mass;
* how often each check runs and fires;
* the time of the jobs and the makespan of their schedules on 16 threads (for a sample, each
  sampled job standing for `every` jobs).

Only the jobs whose index is `seed` modulo `every` run (all with `every = 1`), so that deep depths
can be sampled; the totals are then scaled by `every`. `u2-study-time R [target]` times the jobs
of `u2JobVal` itself. Untrusted: nothing here is a proof.
-/

@[expose] public section

namespace Chaitin.U2.Study

open Chaitin.Cli Chaitin.U2

/-- Counters and sums, in one array (`nStats` slots). -/
abbrev Stats := Array Nat

/-- The number of slots of `Stats`. -/
def nStats : Nat := 1300

/-- The instrumented walks run in this monad. -/
abbrev SM := StateM Stats

/-- Add `v` to slot `i`. -/
@[inline] def bump (i : Nat) (v : Nat := 1) : SM Unit := modify fun a => a.modify i (· + v)

/-! ### Slots -/

/-- The named counters, with their slots. -/
def counters : List (String × Nat) := [
  ("text nodes", 0), ("data nodes", 1), ("halt", 2), ("undec", 3), ("text hi", 4),
  ("text lo", 5), ("data lo", 6), ("data hi", 7),
  ("textCheck calls (at a boundary)", 8), ("  ruled out by textEscapes", 9),
  ("  textDead fired (subtree dropped)", 10), ("  parents with a boundary child", 11),
  ("qOf computed (cache misses)", 12), ("  regs check failed", 13), ("  Q halts on []", 14),
  ("  eof, no = after: potD", 15), ("  eof, dataLo", 16), ("  dataLo = 0", 17),
  ("  fails/loops/undecided: 0", 18), ("  parents with a qOf child", 19),
  ("complete programs", 20), ("brentS runs", 21), ("dead checks", 22), ("  dead fired", 23),
  ("mkTable at first read", 24), ("  graph nodes", 25), ("mkTable rebuilt on a miss", 26),
  ("  still a miss (full weight)", 27), ("table hits", 28), ("eof nodes", 29),
  ("data leaves at 0 bits", 30), ("data leaves cut (narrow)", 31), ("undecided, charged", 32),
  ("text leaves", 33), ("expanded text nodes", 34), ("mass samples", 35),
  ("text leaves stopped by the threshold (b ≥ 4)", 36), ("hiOk failed (hi = potD)", 37),
  ("dataLo graph nodes", 38), ("data width at 0 bits (1/potD)", 40),
  ("data width at cut leaves (1/potD)", 41), ("data width at undecided (1/potD)", 42),
  ("data leaves at least potD/2 wide", 43), ("  their width (1/potD)", 44),
  ("data leaves at most 1 wide", 45)]

/-- The slot of the text leaf counter that picks the mass samples. -/
def cLeafSeq : Nat := 63

/-- A dimension of the open text: its name, first slot and size. Each entry has 4 slots: leaves,
upper charge, lower charge, and `q · pot / potD`. -/
structure Dim where
  /-- The name. -/
  name : String
  /-- The first slot. -/
  base : Nat
  /-- The number of entries. -/
  size : Nat

/-- Bits left. -/
def dBits : Dim := ⟨"bits left", 64, 128⟩
/-- Parser mode. -/
def dMode : Dim := ⟨"parser mode", 576, 38⟩
/-- Registers. -/
def dRegs : Dim := ⟨"registers", 728, 16⟩
/-- Why the lower charge is 0. -/
def dWhy : Dim := ⟨"lower charge", 792, 8⟩
/-- Finished instructions. -/
def dDone : Dim := ⟨"finished instructions", 824, 40⟩

/-- The first slot of the mass samples by mode (5 slots per entry: samples, upper and lower
charge times `2^extra`, the lower and upper end of the mass). -/
def mModeBase : Nat := 1000
/-- The first slot of the mass samples by `dWhy`. -/
def mWhyBase : Nat := 1190

/-- The mode's entry in `dMode`. -/
def modeIdx : Mode → Nat
  | .idle => 0
  | .data _ => 37
  | .ops op args tok =>
    1 + (op.idx * 3 + min args.length 2) * 3 +
      match tok with
      | .none => 0
      | .name _ => 1
      | .num _ _ => 2

/-- The name of entry `i` of `dMode`. -/
def modeName (i : Nat) : String :=
  if i == 0 then "idle" else if i == 37 then "data" else
    let j := i - 1
    let op := match j / 9 with | 0 => "=" | 1 => "&" | 2 => "+" | _ => "!"
    let args := String.join (List.replicate (j / 3 % 3) "R,")
    let tok := match j % 3 with | 0 => "·" | 1 => "name" | _ => "const"
    s!"{op}{args}{tok}"

/-- The names of the entries of `dWhy`. -/
def whyName : Nat → String
  | 0 => "positive"
  | 1 => "0: inside ="
  | 2 => "0: no index"
  | 3 => "0: F = 0"
  | 4 => "0: regs"
  | 5 => "0: q = 0"
  | _ => "?"

/-- Add a leaf to entry `i` of `d`. -/
def addDim (d : Dim) (i hi lo qt : Nat) : SM Unit := do
  let k := d.base + 4 * min i (d.size - 1)
  bump k
  bump (k + 1) hi
  bump (k + 2) lo
  bump (k + 3) qt

/-! ### The instrumented explorer -/

/-- The settings of a study. -/
structure Env where
  /-- The steps before a run counts as undecided. -/
  fuel : Nat
  /-- The text threshold. -/
  E : Nat
  /-- The data threshold. -/
  Ed : Nat
  /-- Extra bits explored below the sampled leaves (0: no mass samples). -/
  extra : Nat
  /-- One leaf in `msample` is sampled. -/
  msample : Nat

/-- `chargerTable dbDefault`, counting. -/
def charge (P : Program) (x : Option BTable) (c : Config) : SM (BTable × Option (Nat × Nat)) := do
  let tb ← match x with
    | some t => pure t
    | none =>
      let t := mkTable P dbDefault c.pc c.regs
      bump 24
      bump 25 t.nodes.size
      if t.hi.isEmpty then bump 37
      pure t
  match tb.findC c.pc c.regs with
  | some q =>
    bump 28
    pure (tb, some q)
  | none =>
    bump 26
    let tb' := mkTable P dbDefault c.pc c.regs
    let q := tb'.findC c.pc c.regs
    if q.isNone then bump 27
    pure (tb', q)

/-- A data leaf of weight `w` charged `q`, whose width goes to slot `k`; leaves whose interval is
at least half of `potD` wide also go to slots 43 and 44, and those at most one unit wide to 45. -/
def dataLeaf (k w : Nat) (q : Nat × Nat) : SM Unit := do
  bump 6 (w * q.1)
  bump 7 (w * q.2)
  bump k (w * (q.2 - q.1))
  if 2 * (q.2 - q.1) ≥ potD then
    bump 43
    bump 44 (w * (q.2 - q.1))
  if q.2 ≤ q.1 + 1 then bump 45

/-- `exploreData` with `u2Dead` and `chargerTable dbDefault`, counting. -/
partial def sData (env : Env) (P : Program) :
    Option BTable → Nat → Nat → Config → Config → Nat → Nat → SM Unit
  | x, b, n, sp, c, pow, lam => do
    bump 1
    bump 21
    match brentS P n sp c pow lam with
    | .halt => bump 2 (2 ^ b)
    | .fatal | .loops => pure ()
    | .undecided c =>
      bump 22
      if u2Dead P c.pc c.regs then bump 23
      else if c.input.isEmpty then
        let (_, q) ← charge P x c
        match q with
        | some q =>
          bump 32
          dataLeaf 42 (2 ^ b) q
        | none => bump 3 (2 ^ b)
      else bump 3 (2 ^ b)
    | .eof m sp c pow lam =>
      bump 29
      bump 22
      if u2Dead P c.pc c.regs then bump 23
      else
        let (tb, q0) ← charge P x c
        let q := q0.getD (0, potD)
        match b with
        | 0 =>
          bump 30
          dataLeaf 40 1 q
        | b + 1 =>
          if q.1 + 1 < q.2 ∧ env.Ed ≤ 2 ^ (b + 1) * (q.2 - q.1) then
            sData env P (some tb) b m (sp.push false) (c.push false) pow lam
            sData env P (some tb) b m (sp.push true) (c.push true) pow lam
          else
            bump 31
            dataLeaf 41 (2 ^ (b + 1)) q

/-- The kind of `qOf B`: 0 regs check failed, 1 halts, 2 no `=` after the first read, 3
`dataLo`, 4 fails, loops or still going. -/
def qKind (B : List Instr) : Nat :=
  let Q := progQ B
  if B.all fun i => i.regsBelow Q.nregs && i != .halt then
    match outcome Q qFuel [] with
    | .halt => 1
    | .eof c => if (Q.body.toList.drop c.pc).all (!·.isEq) then 2 else 3
    | _ => 4
  else 0

/-- `qOf dbDefault B`, counting. -/
def sQ (B : List Instr) : SM Nat := do
  bump 12
  let k := qKind B
  bump (13 + k)
  let q := qOf dbDefault B
  if k == 3 then
    if q == 0 then bump 17
    let Q := progQ B
    if let .eof c := outcome Q qFuel [] then
      bump 38 (bBuild Q dbDefault.cap dbDefault.budget (DConf.ofConcrete dbDefault.cap c.pc c.regs)).1.nodes.size
  pure q

/-- `textCheck`, counting. -/
def sCheck (s : PState) : SM Bool := do
  if s.atBoundary then
    bump 8
    let B := s.done.reverse.toArray
    if textEscapes B s.nregs then
      bump 9
      pure false
    else if textDeadBody B s.nregs textCap textBudget then
      bump 10
      pure true
    else pure false
  else pure false

/-- An open text leaf with `n` bits left. -/
def sLeaf (env : Env) (n : Nat) (qc : List Instr × Nat) (s : PState) : SM Unit := do
  bump 0
  bump 33
  if n ≥ 4 then bump 36
  let pot := u2Pot s
  let hi := 2 ^ n * pot
  let lo := 2 ^ n * potLoQ slTable s qc.2
  bump 4 hi
  bump 5 lo
  let qt := 2 ^ n * (qc.2 * pot / potD)
  let why : Nat :=
    match s.mode with
    | .ops .eq _ _ => 1
    | _ =>
      if s.kidx.isNone then 2
      else if slAt slTable s == 0 then 3
      else if regsNeeded s.done > s.nregs then 4
      else if qc.2 == 0 then 5
      else 0
  addDim dBits n hi lo qt
  addDim dMode (modeIdx s.mode) hi lo qt
  addDim dRegs s.nregs hi lo qt
  addDim dWhy why hi lo qt
  addDim dDone s.done.length hi lo qt
  if env.extra > 0 then
    let seq := (← get).getD cLeafSeq 0
    bump cLeafSeq
    if seq % env.msample == 0 then
      bump 35
      let t := exploreTextQ u2Parts env.fuel slTable dbDefault 0 0
        (n + env.extra) qc s
      let mlo := potD * t.halt + t.dlo
      let mhi := potD * (t.halt + t.undec) + t.text + t.dhi
      for base in [mModeBase + 5 * modeIdx s.mode, mWhyBase + 5 * why] do
        bump base
        bump (base + 1) (2 ^ env.extra * hi)
        bump (base + 2) (2 ^ env.extra * lo)
        bump (base + 3) mlo
        bump (base + 4) mhi

/-- `exploreTextQ` with the default instance, counting. -/
partial def sText (env : Env) : Nat → List Instr × Nat → PState → SM Unit
  | b + 4, qc, s => do
    if u2Parts.expand.test env.E (b + 4) (u2Pot s) (potLoQ slTable s qc.2) then
      bump 0
      bump 34
      let mut anyB := false
      let mut anyQ := false
      for c in List.finRange 16 do
        match feed s c with
        | none => pure ()
        | some s' =>
          match s'.finish with
          | some (P, d) =>
            bump 20
            sData env P none b env.fuel (P.start d) (P.start d) 1 0
          | none =>
            if s'.atBoundary then anyB := true
            if ← sCheck s' then pure ()
            else
              let qc' ← if qc.1 = s'.done then pure qc else do
                anyQ := true
                pure (s'.done, ← sQ s'.done)
              sText env b qc' s'
      if anyB then bump 11
      if anyQ then bump 19
    else sLeaf env (b + 4) qc s
  | b, qc, s => sLeaf env b qc s

/-- `jobValQ` with the default instance, counting. -/
def sJob (env : Env) (j : Job) : SM Unit :=
  match j.state.finish with
  | some (P, d) => do
    bump 20
    sData env P none j.bits env.fuel (P.start d) (P.start d) 1 0
  | none => do
    if ← sCheck j.state then pure ()
    else sText env j.bits (j.state.done, ← sQ j.state.done) j.state

/-- The complete programs below a text node, by the path of their text, with the width of their
data charges (and `potD` per undecided unit), where it is positive. -/
partial def progWidths (env : Env) (path : List Nat) :
    Nat → List Instr × Nat → PState → Array (Nat × List Nat)
  | b + 4, qc, s =>
    if u2Parts.expand.test env.E (b + 4) (u2Pot s) (potLoQ slTable s qc.2) then
      (List.finRange 16).foldl (init := #[]) fun acc c =>
        match feed s c with
        | none => acc
        | some s' =>
          match s'.finish with
          | some (P, d) =>
            let t := exploreDataS u2Dead potD u2Charger env.Ed P env.fuel b d
            let w := t.dhi - t.dlo + potD * t.undec
            if w > 0 then acc.push (w, path ++ [c.val]) else acc
          | none =>
            if textCheck s' then acc
            else acc ++ progWidths env (path ++ [c.val]) b (qCache dbDefault qc s'.done) s'
    else #[]
  | _, _, _ => #[]

/-- The text of a path of symbols. -/
def pathText (p : List Nat) : String := Text.toString (p.map fun c => ⟨c % 16, Nat.mod_lt _ (by decide)⟩)

/-! ### Schedules -/

/-- The makespan of running jobs of the times `ts`, in this order, each on the first thread that
is free, on `k` threads. -/
def makespan (k : Nat) (ts : Array Nat) : Nat := Id.run do
  let mut free := Array.replicate k 0
  for t in ts do
    let mut m := 0
    for i in [1:k] do
      if free[i]! < free[m]! then m := i
    free := free.set! m (free[m]! + t)
  return free.foldl max 0

/-- Print the job times: CPU, the makespans of the list order and of the longest first on 16
threads, and the largest jobs. -/
def printTimes (jobs : Array Job) (ts : Array Nat) (every : Nat) : IO Unit := do
  let cpu := ts.foldl (· + ·) 0
  let sorted := ts.qsort (· > ·)
  let byW := (Array.range ts.size).qsort fun a b => jobs[a]!.weight > jobs[b]!.weight
  let s (x : Nat) := fmtF (x.toFloat / 1e9) 2
  -- A sample of every `every`-th job stands for `every` jobs of its time in its place in the list.
  let rep {α : Type} (a : Array α) : Array α := a.flatMap fun x => Array.replicate every x
  let tsF := rep ts
  let byWF := rep byW
  IO.println s!"job times: {ts.size} jobs, CPU {s cpu} s (scaled ×{every}: {s (cpu * every)} s), CPU/16 {s (cpu * every / 16)} s"
  IO.println s!"  makespan on 16 threads (each sampled job standing for {every}): list order {s (makespan 16 tsF)} s, reversed {s (makespan 16 tsF.reverse)} s, longest first {s (makespan 16 (tsF.qsort (· > ·)))} s, heaviest first (runOrder) {s (makespan 16 (byWF.map (ts[·]!)))} s"
  IO.println s!"  largest jobs: {(sorted.extract 0 10).toList.map s} s; the largest 1% of the jobs take {pct (sorted.extract 0 (max 1 (ts.size / 100))) cpu}% of the CPU, the largest 10% {pct (sorted.extract 0 (max 1 (ts.size / 10))) cpu}%"
  let order := (Array.range ts.size).qsort fun a b => ts[a]! > ts[b]!
  for i in order.extract 0 5 do
    let ⟨p, b, st⟩ := jobs[i]!
    IO.println s!"    job {i} of {ts.size}: {s ts[i]!} s, {b} bits left, path {pathText p}, {Headroom.showKey st}"
where
  /-- The share of `cpu` that the times `a` take, in percent. -/
  pct (a : Array Nat) (cpu : Nat) : String := fmtF (100 * (a.foldl (· + ·) 0).toFloat / (max 1 cpu).toFloat) 1

/-! ### The commands -/

/-- The jobs of `u2-run R` at index `seed` modulo `every`. -/
def pick (R target every seed : Nat) : Array Job :=
  let jobs := (u2Jobs (runSplits R target) R).toArray
  (jobs.zipIdx.filter fun (_, i) => i % every == seed % every).map (·.1)

/-- `x` in units of `2^{-R}` from units of `1 / potD`, as a float. -/
def u (x : Nat) : Float := x.toFloat / potD.toFloat

/-- Print a dimension of the open text: per entry with leaves, the leaves, the upper and lower
charge, their difference (the gap of this part) and its share of the total open text gap. -/
def printDim (st : Stats) (d : Dim) (name : Nat → String) (scale : Float) : IO Unit := do
  let gapT := u (st[4]! - st[5]!) * scale
  IO.println s!"open text by {d.name}: leaves, upper, lower, gap (upper − lower), share of the open text gap, q·pot/potD"
  for i in [0:d.size] do
    let k := d.base + 4 * i
    if st[k]! > 0 then
      let g := u (st[k + 1]! - st[k + 2]!) * scale
      IO.println s!"  {Headroom.pad 14 (name i)} {Headroom.pad 10 (toString (st[k]! * scale.toUInt64.toNat))} {Headroom.pad 12 (fmtF (u st[k + 1]! * scale) 0)} {Headroom.pad 12 (fmtF (u st[k + 2]! * scale) 0)} {Headroom.pad 12 (fmtF g 0)} {Headroom.pad 7 (Headroom.pct g gapT)} {Headroom.pad 12 (fmtF (u st[k + 3]! * scale) 0)}"

/-- Print the mass samples of a table: per entry, the samples, the charges and the mass interval
as fractions of the upper charge. -/
def printMass (st : Stats) (base size : Nat) (name : Nat → String) : IO Unit := do
  IO.println "  entry: samples, lower/upper, mass lo/upper, mass hi/upper; of the gap upper − lower: above the mass (pot slack) and below it (potL slack)"
  for i in [0:size] do
    let k := base + 5 * i
    if st[k]! > 0 then
      let hi := st[k + 1]!.toFloat
      let lo := st[k + 2]!.toFloat
      let ml := st[k + 3]!.toFloat
      let mh := st[k + 4]!.toFloat
      let gp := hi - lo
      IO.println s!"  {Headroom.pad 14 (name i)} {Headroom.pad 8 (toString st[k]!)}  {fmtF (lo / hi) 3}  {fmtF (ml / hi) 3}  {fmtF (mh / hi) 3};  pot slack ≥ {Headroom.pct (hi - mh) gp}, potL slack ≥ {Headroom.pct (ml - lo) gp}, unresolved {Headroom.pct (mh - ml) gp}"

/-- `u2-study`: see the module docstring. -/
def study (R every seed extra msample target : Nat) : IO UInt32 := do
  let every := max 1 every
  let jobs := pick R target every seed
  let env : Env := { fuel := 1000, E := u2Thresh R R, Ed := u2Thresh R 0, extra, msample := max 1 msample }
  IO.println s!"u2-study depth {R}: {jobs.size} jobs (index ≡ {seed % every} mod {every}) of runSplits {R} {target}, extra {extra}, one leaf in {msample} sampled (untrusted)"
  (← IO.getStdout).flush
  let t0 ← IO.monoMsNow
  -- Each job starts its leaf count at an offset from its path, so that the first leaf of every
  -- job is not always sampled.
  let start (j : Job) : Stats :=
    (Array.replicate nStats 0).set! cLeafSeq ((hash j.path).toNat % env.msample)
  let (out, going) ← pool 16 jobs (fun j => ((sJob env (freshJob j)).run (start j)).2)
    (fun st => st[0]! == 0) (t0 + 165000) (t0 + 170000)
  unless going.isEmpty do
    IO.println s!"cut short at 170 s with {going.size} jobs still going"
    IO.Process.exit 1
  let some res := out.mapM id | IO.println "some jobs did not run"; return 1
  IO.println s!"done in {(← IO.monoMsNow) - t0} ms"
  let st := res.foldl (fun a (_, x) => (a.zip x).map fun (p, q) => p + q) (Array.replicate nStats 0)
  let sc := every.toFloat
  let halt := st[2]!
  let lo := halt + (st[5]! + st[6]!) / potD
  let hi := halt + st[3]! + (st[4]! + st[7]! + potD - 1) / potD
  IO.println s!"bounds of these jobs: {lo} ≤ {hi} / 2^{R} (gap {hi - lo}); scaled ×{every}: gap {fmtF ((hi - lo).toFloat * sc) 0}"
  IO.println s!"gap split (units 2^-{R}, scaled ×{every}):"
  IO.println s!"  open text: upper {fmtF (u st[4]! * sc) 0}, lower {fmtF (u st[5]! * sc) 0}, width {fmtF (u (st[4]! - st[5]!) * sc) 0}"
  IO.println s!"  data leaves: upper {fmtF (u st[7]! * sc) 0}, lower {fmtF (u st[6]! * sc) 0}, width {fmtF (u (st[7]! - st[6]!) * sc) 0}"
  IO.println s!"  undecided: {st[3]! * every}"
  IO.println "counters (not scaled):"
  for (name, i) in counters do
    if i ∉ [2, 3, 4, 5, 6, 7] then IO.println s!"  {name}: {st[i]!}"
  printDim st dBits toString sc
  printDim st dMode modeName sc
  printDim st dRegs toString sc
  printDim st dWhy whyName sc
  printDim st dDone toString sc
  if extra > 0 then
    IO.println s!"mass below the sampled open text leaves, {extra} more bits with every bound (units 2^-{R + extra}):"
    IO.println "by lower charge:"
    printMass st mWhyBase 8 whyName
    IO.println "by parser mode:"
    printMass st mModeBase 38 modeName
  let dw := res.map fun (_, x) => x[7]! - x[6]!
  let totW := dw.foldl (· + ·) 0
  let byW := (Array.range jobs.size).qsort fun a b => dw[a]! > dw[b]!
  IO.println s!"data width by job (unscaled, units 2^-{R}): total {fmtF (u totW) 0}"
  for i in byW.extract 0 8 do
    IO.println s!"  job {i}: {fmtF (u dw[i]!) 0} ({Headroom.pct dw[i]!.toFloat totW.toFloat}), path {pathText jobs[i]!.path}"
  for i in byW.extract 0 3 do
    let j := freshJob jobs[i]!
    let ps := match j.state.finish with
      | some (P, d) =>
        let t := exploreDataS u2Dead potD u2Charger env.Ed P env.fuel j.bits d
        #[(t.dhi - t.dlo + potD * t.undec, j.path)]
      | none => progWidths env j.path j.bits (j.state.done, qOf dbDefault j.state.done) j.state
    let ps := ps.qsort fun a b => a.1 > b.1
    IO.println s!"  programs of job {i} by data width: {ps.size} with a positive width"
    for (w, p) in ps.extract 0 6 do
      IO.println s!"    {fmtF (u w) 0} ({Headroom.pct w.toFloat dw[i]!.toFloat}) {pathText p}"
  printTimes jobs (res.map (·.1)) every
  return 0

/-- `u2-study-time`: the times of the jobs of `u2-run R` on 16 threads, under the job value
`u2JobVal` (`cfg = jobval`) or a configuration of `u2-compare`. -/
def studyTime (R : Nat) (cfg : String) (every seed target : Nat) : IO UInt32 := do
  let every := max 1 every
  let jobs := pick R target every seed
  let val ← if cfg == "jobval" then pure (u2JobVal 1000 (u2Thresh R R) (u2Thresh R 0))
    else match Compare.parseVariant cfg with
      | .ok c => pure (c.val R)
      | .error e => IO.eprintln e; return 2
  let t0 ← IO.monoMsNow
  let (out, going) ← pool 16 jobs (fun j => val (freshJob j)) (·.halt == 0) (t0 + 165000)
    (t0 + 170000)
  unless going.isEmpty do
    IO.println s!"cut short at 170 s with {going.size} jobs still going"
    IO.Process.exit 1
  let some res := out.mapM id | IO.println "some jobs did not run"; return 1
  IO.println s!"u2-study-time depth {R}, {cfg}: {jobs.size} jobs in {(← IO.monoMsNow) - t0} ms wall on 16 dedicated threads"
  let x := (res.map (·.2)).foldl (· + ·) 0
  IO.println s!"  {x.lo potD} ≤ {x.hi potD} / 2^{R}: gap {x.hi potD - x.lo potD}, precision {precision R (x.lo potD) (x.hi potD)}, text nodes {x.tnodes}, data nodes {x.dnodes}"
  printTimes jobs (res.map (·.1)) every
  return 0

/-- `u2-study-data`: the complete programs of `u2-run R` by the width of their data charges, with
the totals by text length. -/
def studyData (R top target : Nat) : IO UInt32 := do
  let jobs := pick R target 1 0
  let env : Env := { fuel := 1000, E := u2Thresh R R, Ed := u2Thresh R 0, extra := 0, msample := 1 }
  let t0 ← IO.monoMsNow
  let val (j : Job) : Array (Nat × List Nat) :=
    let j := freshJob j
    match j.state.finish with
    | some (P, d) =>
      let t := exploreDataS u2Dead potD u2Charger env.Ed P env.fuel j.bits d
      if t.dhi - t.dlo + potD * t.undec > 0 then #[(t.dhi - t.dlo + potD * t.undec, j.path)] else #[]
    | none =>
      if textCheck j.state then #[]
      else progWidths env j.path j.bits (j.state.done, qOf dbDefault j.state.done) j.state
  let (out, going) ← pool 16 jobs val (fun _ => false) (t0 + 165000) (t0 + 170000)
  unless going.isEmpty do
    IO.println s!"cut short at 170 s with {going.size} jobs still going"
    IO.Process.exit 1
  let some res := out.mapM id | IO.println "some jobs did not run"; return 1
  let ps := (res.flatMap (·.2)).qsort fun a b => a.1 > b.1
  let tot := ps.foldl (· + ·.1) 0
  IO.println s!"u2-study-data depth {R} in {(← IO.monoMsNow) - t0} ms: {ps.size} programs with a positive data width, total {fmtF (u tot) 1} / 2^{R}"
  let mut byLen : Array Nat := Array.replicate (R / 4 + 2) 0
  for (w, p) in ps do byLen := byLen.modify p.length (· + w)
  IO.println "  by text length (bits): width, share"
  for i in [0:byLen.size] do
    if byLen[i]! > 0 then
      IO.println s!"    {4 * i}: {fmtF (u byLen[i]!) 1} ({Headroom.pct byLen[i]!.toFloat tot.toFloat})"
  IO.println s!"  the {top} widest:"
  for (w, p) in ps.extract 0 top do
    IO.println s!"    {fmtF (u w) 1} ({Headroom.pct w.toFloat tot.toFloat}) {pathText p}"
  return 0

/-- The commands of this module. -/
def commands : List Command := [
  { names := ["u2-study"]
    params := [Cli.req "R", Cli.opt "every" "1", Cli.opt "seed" "0", Cli.opt "extra" "0",
      Cli.opt "msample" "1", Cli.opt "target" "4096"]
    help := "the gap and the checks of u2-run R split by kind, on the jobs ≡ seed mod every (untrusted)"
    run := fun a => study (a.nat 0) (a.nat 1) (a.nat 2) (a.nat 3) (a.nat 4) (a.nat 5) },
  { names := ["u2-study-time"]
    params := [Cli.req "R", Cli.opt "cfg" "jobval" .str, Cli.opt "every" "1", Cli.opt "seed" "0",
      Cli.opt "target" "4096"]
    help := "the times of the jobs of u2-run R under u2JobVal (cfg = jobval) or a u2-compare configuration, and their schedules on 16 threads (untrusted)"
    run := fun a => studyTime (a.nat 0) (a.str 1) (a.nat 2) (a.nat 3) (a.nat 4) },
  { names := ["u2-study-data"]
    params := [Cli.req "R", Cli.opt "top" "30", Cli.opt "target" "4096"]
    help := "the complete programs of u2-run R by the width of their data charges (untrusted)"
    run := fun a => studyData (a.nat 0) (a.nat 1) (a.nat 2) }]

end Chaitin.U2.Study
