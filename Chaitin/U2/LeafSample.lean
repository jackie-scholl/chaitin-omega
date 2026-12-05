module

public import Chaitin.U2.Cells
public import Chaitin.U2.Gap

/-!
# Random samples of a cell's leaves, for `omega u2-deepen`

While `u2-deepen` values a cell (`Cell.valWith`, whose value is `Cell.val`: `sampleCell_fst`), it
hands every event of the walk to the observer `obs`, which keeps each leaf with a positive width
(the leaves of `u2-gap`: open text, data leaves, runs going after the fuel, undecided runs; their
width `leafWidth` is that of `Chaitin.U2.Gap.leafOf`, in units of `2^{-exp} / potD`) on its own,
independently of the others: a leaf of width `w` with the probability `min(1, w · M / 2^K)`. It
draws a uniform integer below `2^K` (`drawBits`) and keeps the leaf when it is below `w · M`, so
the probability is exact. `M` and `K` are fixed before the walk (`keepOf`): for a rate of `r`
kept leaves per CPU-second, `M / 2^K` is about `r · T / W`, where `T` is the walk's estimated CPU
time and `W` the cell's estimated gap in these units, so the leaves kept are about `r · T`
whatever the depth, spread over the cell in proportion to width. The estimates only change how
many leaves are kept: `M` and `K` are recorded, so each leaf's probability is known exactly. The
draws come from a splitmix64 generator seeded by the cell, its settings and the rate (`seedOf`),
so a rerun keeps the same leaves. Only the events of the kept leaves are kept during the walk;
after it, they become the records of `u2-gap` (`Gap.leafOf`), with the data leaves diagnosed
(`Gap.diagRecs`), and the lines of the samples log (`CellSample.lines`).

Each cell valued gives a `cell` line (its settings, `M` and `K`, its leaves with a positive width,
their width, the kept ones and their width, and the width of all its open text leaves and of all
its other leaves, which sum to the cell's gap `hi − lo` whatever the rate, and the walk's
estimated and measured nanoseconds, so the rate kept can be checked, then the worker that walked it
and when it started, the walk's counts of each kind of event and those of each child of the cell:
see "The cost of a walk" below) and a `leaf` line per kept leaf, with the columns of `u2-gap`'s
TSV (`Gap.tsvHeader`). The readers of the older columns (`parseCellLine`, `parseCellNs`) read
them by position, so they read the lines of older logs, which end at the nanoseconds, and those of
newer ones alike; `parseCellCost` reads the new columns. A leaf's keep probability
`p = min(1, width · M / 2^K)` follows from its line, so `Σ width / p` over the kept leaves is an
unbiased (Horvitz–Thompson) estimate of the cell's gap `hi − lo`. Untrusted: diagnostics, not
facts.
-/

@[expose] public section

namespace Chaitin.U2.LeafSample

open Chaitin.U2 Chaitin.U2.Gap

/-- The width of the leaf of an event, `0` for the events that are not leaves with charges. -/
def leafWidth : Ev → Nat
  | .text _ _ _ lo hi => hi - lo
  | .data _ _ _ _ lo hi => hi - lo
  | .undec _ _ w => potD * w
  | _ => 0

theorem leafWidth_eq (e : Ev) : leafWidth e = ((leafOf e).map Rec.width).getD 0 := by
  cases e <;> simp [leafWidth, leafOf, Rec.width]

/-! ## The generator -/

/-- The output function of splitmix64. -/
def mix (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- The next output of splitmix64 and its next state. -/
def next (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  (mix s, s)

/-- A uniform draw below `2^k` and the next state: the top `k` bits of an output, or for `k > 64`
an output and a draw below `2^(k − 64)`. -/
def drawBits (k : Nat) (s : UInt64) : Nat × UInt64 :=
  if k = 0 then (0, s)
  else if k ≤ 64 then
    let (x, s) := next s
    ((x >>> (64 - k).toUInt64).toNat, s)
  else
    let (x, s) := next s
    let (y, s) := drawBits (k - 64) s
    (y * 2 ^ 64 + x.toNat, s)
termination_by k
decreasing_by omega

/-- The seed of the samples of the cell `c` at the settings `st`, for the sampling settings
`tag` (`u2-deepen` gives its rate, `Rate.text`). -/
def seedOf (c : Cell) (st : Settings) (tag : String) : UInt64 :=
  mix (hash s!"u2-deepen samples {c.key} R {st.R} t {st.t} td {st.td} fuel {st.fuel} rate {tag}")

/-! ## The keep probability -/

/-- A rate of kept leaves per CPU-second, the decimal `num / 10^dec`. -/
structure Rate where
  /-- The digits. -/
  num : Nat
  /-- The digits after the point. -/
  dec : Nat := 0
  deriving Repr, BEq, DecidableEq

/-- The rate as a real. -/
def Rate.toFloat (r : Rate) : Float := r.num.toFloat / (10 ^ r.dec : Nat).toFloat

/-- The rate as a decimal, as `Rate.parse?` reads it. -/
def Rate.text (r : Rate) : String :=
  if r.dec = 0 then toString r.num
  else
    let fr := toString (r.num % 10 ^ r.dec)
    s!"{r.num / 10 ^ r.dec}.{String.ofList (List.replicate (r.dec - fr.length) '0')}{fr}"

/-- A rate written as a decimal: digits, with at most one `.` between digits. -/
def Rate.parse? (s : String) : Option Rate :=
  match s.splitOn "." with
  | [a] => a.toNat?.map (⟨·, 0⟩)
  | [a, b] =>
    if a.isEmpty || b.isEmpty then none else (a ++ b).toNat?.map (⟨·, b.length⟩)
  | _ => none

/-- The factor `(M, K)` of the keep probability `min(1, w · M / 2^K)` of a leaf of width `w`
(`2^K ≥ 1`), the dyadic of about 32 bits nearest to the real `x ≥ 0`: `(1, 0)` for `x ≥ 1`, and
`(0, 0)` (never kept) for `x = 0` or a `NaN`. -/
def dyadicOf (x : Float) : Nat × Nat :=
  if !(x > 0) then (0, 0)
  else if x ≥ 1 then (1, 0)
  else
    let K := (32 - Float.log2 x).ceil.toUInt64.toNat
    ((Float.scaleB x K).round.toUInt64.toNat, K)

/-- The factor `(M, K)` of the keep probability of the leaves of the job `j`, for the rate `r` of
kept leaves per CPU-second, the estimated nanoseconds `estNs` of its walk and the estimated gap
`gap` (a mass) of its cell at this depth: `M / 2^K ≈ r · estNs / 10^9 / W`, where `W` is the gap in
the units of the leaves' widths, `2^{-exp} / potD` (`exp = j.depth`), so that about `r · estNs /
10^9` leaves are kept when the estimates are right. Without a gap, `W` is the job's weight
`2^{j.bits} · u2Pot j.state` (`Job.weight`), the potential's charge of the cell, an upper bound of
its value. Estimates change how many leaves are kept, never the probability recorded. -/
def keepOf (r : Rate) (estNs : Float) (gap : Option Float) (j : Job) : Nat × Nat :=
  let W := match gap with
    | some g => Float.scaleB (g * potD.toFloat) (j.depth : Int)
    | none => j.weight.toFloat
  dyadicOf (r.toFloat * estNs / 1e9 / W)

/-! ## The cost of a walk

The observer also counts the walk's events by kind (`kindOf`, named by `kindNames`), in a bucket
per child of the cell (`bucketOf`: the symbol of the text after the cell's path, or `16` for the
events at the cell's own text), so that a cell's cost can be fitted to its counts
(`omega u2-cost-fit`) and split among its children. The counts are deterministic: a rerun gives
the same ones on any machine. -/

/-- The names of the kinds of events, by `kindOf`. -/
def kindNames : Array String :=
  #["tnode", "text", "textDead", "prog", "dnode", "halt", "dead", "data", "undec"]

/-- The number of kinds of events. -/
def nKinds : Nat := 9

/-- The buckets of the counts: the 16 children of the cell, then its own text. -/
def nBuckets : Nat := 17

/-- The kind of an event: its index in `kindNames`. -/
def kindOf : Ev → Nat
  | .tnode .. => 0
  | .text .. => 1
  | .textDead .. => 2
  | .prog .. => 3
  | .dnode .. => 4
  | .halt .. => 5
  | .dead .. => 6
  | .data .. => 7
  | .undec .. => 8

/-- Where an event is. -/
def ctxOf : Ev → Ctx
  | .tnode c _ | .text c .. | .textDead c _ | .prog c _ | .dnode c _ | .halt c .. | .dead c _
  | .data c .. | .undec c .. => c

/-- The bucket of an event at the text `rp` (last first) below a cell whose path has `n` symbols:
the symbol after the cell's path, or `16` for the cell's own text. -/
def bucketOf (n : Nat) (rp : List Nat) : Nat :=
  let L := rp.length
  if n < L then
    match rp[L - 1 - n]? with
    | some x => if x < 16 then x else 16
    | none => 16
  else 16

/-- The index in the counts of the kind `k` in the bucket `b`. -/
def countIdx (b k : Nat) : Nat := nKinds * b + k

/-- The counts of each kind over all the buckets of `cs`. -/
def totalsOf (cs : Array Nat) : Array Nat :=
  (Array.range nKinds).map fun k =>
    (List.range nBuckets).foldl (fun a b => a + cs.getD (countIdx b k) 0) 0

/-- The name of a bucket in a `cell` line: the child's hexadecimal digit, or `.` for the cell's
own text. -/
def bucketName (b : Nat) : String := if b < 16 then (hexDigit b).toString else "."

/-- The `children` column of a `cell` line: for each bucket with events, its name, `:` and its
counts of each kind separated by commas, the buckets separated by `;`; `-` for none. -/
def childrenText (cs : Array Nat) : String :=
  let parts := (List.range nBuckets).filterMap fun b =>
    let xs := (List.range nKinds).map fun k => cs.getD (countIdx b k) 0
    if xs.all (· == 0) then none
    else some s!"{bucketName b}:{",".intercalate (xs.map toString)}"
  if parts.isEmpty then "-" else ";".intercalate parts

/-- The buckets of a `children` column (`childrenText`) with their counts of each kind. -/
def parseChildren (s : String) : Option (List (Nat × Array Nat)) :=
  if s == "-" then some [] else
  (s.splitOn ";").mapM fun p => do
    let [b, xs] := p.splitOn ":" | none
    let b ← if b == "." then some 16 else
      match b.toList with
      | [ch] => hexVal ch
      | _ => none
    let xs ← (xs.splitOn ",").mapM String.toNat?
    guard (xs.length == nKinds)
    return (b, xs.toArray)

/-! ## The observer -/

/-- The state of the sampler during a walk. -/
structure St where
  /-- The generator's state. -/
  rng : UInt64
  /-- The numerator of the keep probability `min(1, w · M / 2^K)`. -/
  M : Nat
  /-- Its exponent. -/
  K : Nat
  /-- `2^K`: a leaf with `w · M` at least this is kept without a draw. -/
  cap : Nat
  /-- The leaves with a positive width seen. -/
  leaves : Nat := 0
  /-- Their width. -/
  width : Nat := 0
  /-- The width of the open text leaves among them (`Ev.text`). -/
  textWidth : Nat := 0
  /-- The width of the others: data leaves, runs going after the fuel, undecided runs. -/
  restWidth : Nat := 0
  /-- The events of the kept leaves, in the order of the walk. -/
  kept : Array Ev := #[]
  /-- The symbols of the cell's path, for `bucketOf`. -/
  n : Nat := 0
  /-- The events of each kind in each bucket (`countIdx`). -/
  counts : Array Nat := Array.replicate (nKinds * nBuckets) 0

/-- The state at the start of the walk of the job `j` of the cell `c` at `st`, for the sampling
settings `tag` and the keep factor `keep j` (`keepOf`). -/
def St.init (c : Cell) (st : Settings) (tag : String) (keep : Job → Nat × Nat) (j : Job) : St :=
  let (M, K) := keep j
  { rng := seedOf c st tag, M, K, cap := 2 ^ K, n := c.path.length }

/-- The state `s` with one more event `e` in its counts. The array is taken out of the state
before it is changed, so that it is changed in place. -/
def St.count (s : St) (e : Ev) : St :=
  let a := s.counts
  let s := { s with counts := #[] }
  { s with counts := a.modify (countIdx (bucketOf s.n (ctxOf e).rpath) (kindOf e)) (· + 1) }

/-- The observer: counts every event (`St.count`), and keeps a leaf of width `w > 0` when
`w · M ≥ 2^K`, and otherwise when a uniform draw below `2^K` is below `w · M`. -/
def obs (s : St) (e : Ev) : St :=
  let s := s.count e
  let w := leafWidth e
  if w = 0 then s
  else
    let s := match e with
      | .text .. => { s with leaves := s.leaves + 1, width := s.width + w, textWidth := s.textWidth + w }
      | _ => { s with leaves := s.leaves + 1, width := s.width + w, restWidth := s.restWidth + w }
    if s.cap ≤ w * s.M then { s with kept := s.kept.push e }
    else
      let (v, rng) := drawBits s.K s.rng
      if v < w * s.M then { s with rng, kept := s.kept.push e } else { s with rng }

/-! ## A cell's sample -/

/-- The sample of one cell's leaves at its settings. -/
structure CellSample where
  /-- The cell. -/
  cell : Cell
  /-- Its settings. -/
  st : Settings
  /-- The exponent of the units: those of the leaves are `2^{-exp} / potD`. -/
  exp : Nat
  /-- The numerator of the keep probability `min(1, width · M / 2^K)`. -/
  M : Nat
  /-- Its exponent. -/
  K : Nat
  /-- The leaves with a positive width. -/
  leaves : Nat
  /-- Their width. -/
  width : Nat
  /-- The width of the open text leaves among all of them, kept or not. -/
  textWidth : Nat
  /-- The width of the other leaves, kept or not. -/
  restWidth : Nat
  /-- The kept leaves, as `u2-gap`'s records, the data leaves diagnosed. -/
  recs : Array Rec
  /-- The walk's events of each kind in each bucket (`countIdx`). -/
  counts : Array Nat := #[]

/-- The value of the cell `c` at `st` (`Cell.val`: `sampleCell_fst`) and the sample of its leaves
for the sampling settings `tag` and the keep factor `keep` of its job (`keepOf`), from one walk;
no sample where the path does not parse. -/
def sampleCell (tag : String) (keep : Job → Nat × Nat) (c : Cell) (st : Settings) :
    CellVal × Option CellSample :=
  let r := c.valWith obs (St.init c st tag keep) st
  (r.1, r.2.map fun s =>
    { cell := c, st, exp := r.1.exp, M := s.M, K := s.K, leaves := s.leaves, width := s.width
      textWidth := s.textWidth, restWidth := s.restWidth, counts := s.counts
      recs := (diagRecs r.1.exp false 0 (s.kept.filterMap leafOf)).1 })

theorem sampleCell_fst (tag : String) (keep : Job → Nat × Nat) (c : Cell) (st : Settings) :
    (sampleCell tag keep c st).1 = c.val st :=
  Cell.valWith_fst obs (St.init c st tag keep) c st

/-- The width of the kept leaves. -/
def CellSample.keptWidth (x : CellSample) : Nat := x.recs.foldl (· + ·.width) 0

/-- The fields of the lines of a sample before their own: the cell, its settings, the code key
`code` of the value's producer, the exponent, `M` and `K`. -/
def CellSample.fields (x : CellSample) (code : String) : String :=
  "\t".intercalate [x.cell.key, toString x.st.R, toString x.st.t, toString x.st.td,
    toString x.st.fuel, code, toString x.exp, toString x.M, toString x.K]

/-- The lines of the sample in the samples log: its `cell` line, with the estimated and the
measured nanoseconds `est` and `ns` of the walk, the worker `worker` that walked it from
`start` (nanoseconds since the samples log was opened), the counts of each kind of event and
those of each child (`childrenText`), then a `leaf` line per kept leaf. -/
def CellSample.lines (x : CellSample) (code : String) (est ns : Nat := 0) (worker start : Nat := 0) :
    Array String :=
  let f := x.fields code
  let tot := "\t".intercalate ((totalsOf x.counts).toList.map toString)
  #[s!"cell\t{f}\t{x.leaves}\t{x.width}\t{x.recs.size}\t{x.keptWidth}\t{x.textWidth}\t{x.restWidth}\t{est}\t{ns}\t{worker}\t{start}\t{tot}\t{childrenText x.counts}"] ++
    x.recs.map fun r => s!"leaf\t{f}\t{r.tsv}"

/-- The `start` line of the samples log when the worker `worker` starts to walk the cell `key`
at the depth `R`, estimated at `est` nanoseconds, `start` nanoseconds after the log was
opened. -/
def startLine (key : String) (R worker start est : Nat) : String :=
  s!"start\t{key}\t{R}\t{worker}\t{start}\t{est}"

/-- What a `start` line gives: the cell's key, the depth, the worker, the start and the
estimate. -/
def parseStartLine (l : String) : Option (String × Nat × Nat × Nat × Nat) := do
  let ["start", key, R, w, t, e] := l.splitOn "\t" | none
  return (key, ← R.toNat?, ← w.toNat?, ← t.toNat?, ← e.toNat?)

/-- The columns before those of a line's own. -/
def fieldsHeader : String := "key\tR\tt\ttd\tfuel\tcode\texp\tM\tK"

/-- The first lines of a samples log, after its first: the columns of the two kinds of line. -/
def headerLines : List String :=
  ["# a leaf of width w (units 2^-exp / potD) is kept, independently of the others, with probability min(1, w * M / 2^K), M and K on its line, set before the walk to keep about rate * estimated CPU seconds of the cell's leaves; potD = " ++ toString potD ++ "; untrusted diagnostics",
    "# n_<kind>: the walk's events of each kind; children: for each child of the cell with events, its hex digit (. for the cell's own text), : and its counts of the kinds in the order of the n_ columns, separated by ;; start_ns: nanoseconds since this log was opened; a start line is written when a worker starts a cell",
    s!"# cell\t{fieldsHeader}\tleaves\twidth\tkept\tkept_width\ttext_width\trest_width\test_ns\tns\tworker\tstart_ns\t{"\t".intercalate (kindNames.toList.map ("n_" ++ ·))}\tchildren",
    s!"# leaf\t{fieldsHeader}\t{tsvHeader}",
    "# start\tkey\tR\tworker\tstart_ns\test_ns"]

/-- What a `cell` line of a samples log gives of the cell's gap: the cell's key, its settings, and
the width of its open text leaves and of its other leaves; `none` for another line, or a `cell`
line without these columns. The columns after them, if any, are left. -/
def parseCellLine (l : String) : Option (String × Settings × Nat × Nat) := do
  let ws := l.splitOn "\t"
  let ["cell", key, R, t, td, fuel] := ws.take 6 | none
  let text :: rest :: _ := ws.drop 14 | none
  return (key, ⟨← R.toNat?, ← t.toNat?, ← td.toNat?, ← fuel.toNat?⟩, ← text.toNat?, ← rest.toNat?)

/-- What a `cell` line of a samples log gives of the walk's cost: the cell's key, its depth and
the measured nanoseconds (the last column); `none` for another line, a `cell` line without the
column, or one that measured nothing (`0`). -/
def parseCellNs (l : String) : Option (String × Nat × Nat) := do
  let ws := l.splitOn "\t"
  let ["cell", key, R] := ws.take 3 | none
  let some ns := (ws[17]?).bind (·.toNat?) | none
  guard (ns != 0)
  return (key, ← R.toNat?, ns)

/-- What a `cell` line with the columns of the walk's cost gives. -/
structure CellCost where
  /-- The cell's key. -/
  key : String
  /-- The depth. -/
  R : Nat
  /-- The estimated nanoseconds. -/
  est : Nat
  /-- The measured nanoseconds. -/
  ns : Nat
  /-- The worker that walked it. -/
  worker : Nat
  /-- When it started, in nanoseconds since the samples log was opened. -/
  start : Nat
  /-- The events of each kind (`kindNames`). -/
  totals : Array Nat
  /-- The events of each kind in each bucket with events (`bucketOf`). -/
  children : List (Nat × Array Nat)
  deriving Repr, BEq

/-- What a `cell` line gives of the walk's cost (`CellCost`); `none` for another line, or a
`cell` line written before these columns. -/
def parseCellCost (l : String) : Option CellCost := do
  let ws := l.splitOn "\t"
  let ["cell", key, R] := ws.take 3 | none
  let est :: ns :: worker :: start :: rest := ws.drop 16 | none
  guard (rest.length == nKinds + 1)
  let totals ← (rest.take nKinds).mapM String.toNat?
  let children ← parseChildren (rest.getD nKinds "")
  return { key, R := ← R.toNat?, est := ← est.toNat?, ns := ← ns.toNat?, worker := ← worker.toNat?
           start := ← start.toNat?, totals := totals.toArray, children }

end Chaitin.U2.LeafSample
