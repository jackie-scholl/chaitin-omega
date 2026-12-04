module

public import Chaitin.U2.Cells
public import Chaitin.U2.Gap

/-!
# Random samples of a cell's leaves, for `omega u2-deepen`

While `u2-deepen` values a cell (`Cell.valWith`, whose value is `Cell.val`: `sampleCell_fst`), it
hands every event of the walk to the observer `obs`, which keeps each leaf with a positive width
(the leaves of `u2-gap`: open text, data leaves, runs going after the fuel, undecided runs; their
width `leafWidth` is that of `Chaitin.U2.Gap.leafOf`) on its own, independently of the others: a
leaf of width `w` (in units of `2^{-exp} / potD`, so of mass `w / (potD · 2^exp)`) with the
probability `min(1, mass / 2^{-B})` = `min(1, w / 2^K)`, `K = exp + log₂ potD − B` (`keepExp`). It
draws a uniform integer below `2^K` (`drawBits`) and keeps the leaf when it is below `w`, so the
probability is exact. The draws come from a splitmix64 generator seeded by the cell, its settings
and `B` (`seedOf`), so a rerun keeps the same leaves. Only the events of the kept leaves are kept
during the walk; after it, they become the records of `u2-gap` (`Gap.leafOf`), with the data leaves
diagnosed (`Gap.diagRecs`), and the lines of the samples log (`CellSample.lines`).

Each cell valued gives a `cell` line (its settings, `K`, its leaves with a positive width, their
width, the kept ones and their width, and the width of all its open text leaves and of all its
other leaves, which sum to the cell's gap `hi − lo` whatever `B`) and a `leaf` line per kept leaf, with the columns of
`u2-gap`'s TSV (`Gap.tsvHeader`). A leaf's keep probability `p = min(1, width / 2^K)` follows from
its line, so `Σ width / p` over the kept leaves is an unbiased (Horvitz–Thompson) estimate of the
cell's gap `hi − lo`. Untrusted: diagnostics, not facts.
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

/-- The seed of the samples of the cell `c` at the settings `st` with the mass `2^{-B}`. -/
def seedOf (c : Cell) (st : Settings) (B : Nat) : UInt64 :=
  mix (hash s!"u2-deepen samples {c.key} R {st.R} t {st.t} td {st.td} fuel {st.fuel} B {B}")

/-! ## The observer -/

/-- The exponent `K` of the keep probability `min(1, w / 2^K)` of a leaf of width `w` of a job of
depth `exp`, for the mass `2^{-B}`: `exp + log₂ potD − B`. -/
def keepExp (B exp : Nat) : Int := (exp : Int) + potD.log2 - B

/-- The state of the sampler during a walk. -/
structure St where
  /-- The generator's state. -/
  rng : UInt64
  /-- The exponent of the keep probability (`keepExp`). -/
  K : Int
  /-- `2^K` for `K ≥ 0`, else `1`: a leaf at least as wide is kept without a draw. -/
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

/-- The state at the start of the walk of the job `j` of the cell `c` at `st`, for `2^{-B}`. -/
def St.init (c : Cell) (st : Settings) (B : Nat) (j : Job) : St :=
  let K := keepExp B j.depth
  { rng := seedOf c st B, K, cap := 2 ^ K.toNat }

/-- The observer: keeps a leaf of width `w > 0` when `w ≥ 2^K`, and otherwise when a uniform draw
below `2^K` is below `w`. -/
def obs (s : St) (e : Ev) : St :=
  let w := leafWidth e
  if w = 0 then s
  else
    let s := match e with
      | .text .. => { s with leaves := s.leaves + 1, width := s.width + w, textWidth := s.textWidth + w }
      | _ => { s with leaves := s.leaves + 1, width := s.width + w, restWidth := s.restWidth + w }
    if s.cap ≤ w then { s with kept := s.kept.push e }
    else
      let (v, rng) := drawBits s.K.toNat s.rng
      if v < w then { s with rng, kept := s.kept.push e } else { s with rng }

/-! ## A cell's sample -/

/-- The sample of one cell's leaves at its settings. -/
structure CellSample where
  /-- The cell. -/
  cell : Cell
  /-- Its settings. -/
  st : Settings
  /-- The mass `2^{-B}` at which every leaf is kept. -/
  B : Nat
  /-- The exponent of the units: those of the leaves are `2^{-exp} / potD`. -/
  exp : Nat
  /-- The exponent of the keep probability `min(1, width / 2^K)`. -/
  K : Int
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

/-- The value of the cell `c` at `st` (`Cell.val`: `sampleCell_fst`) and the sample of its leaves
for the mass `2^{-B}`, from one walk; no sample where the path does not parse. -/
def sampleCell (B : Nat) (c : Cell) (st : Settings) : CellVal × Option CellSample :=
  let r := c.valWith obs (St.init c st B) st
  (r.1, r.2.map fun s =>
    { cell := c, st, B, exp := r.1.exp, K := s.K, leaves := s.leaves, width := s.width
      textWidth := s.textWidth, restWidth := s.restWidth
      recs := (diagRecs r.1.exp false 0 (s.kept.filterMap leafOf)).1 })

theorem sampleCell_fst (B : Nat) (c : Cell) (st : Settings) :
    (sampleCell B c st).1 = c.val st :=
  Cell.valWith_fst obs (St.init c st B) c st

/-- The width of the kept leaves. -/
def CellSample.keptWidth (x : CellSample) : Nat := x.recs.foldl (· + ·.width) 0

/-- The fields of the lines of a sample before their own: the cell, its settings, the code key
`code` of the value's producer, the exponent, `B` and `K`. -/
def CellSample.fields (x : CellSample) (code : String) : String :=
  "\t".intercalate [x.cell.key, toString x.st.R, toString x.st.t, toString x.st.td,
    toString x.st.fuel, code, toString x.exp, toString x.B, toString x.K]

/-- The lines of the sample in the samples log: its `cell` line, then a `leaf` line per kept
leaf. -/
def CellSample.lines (x : CellSample) (code : String) : Array String :=
  let f := x.fields code
  #[s!"cell\t{f}\t{x.leaves}\t{x.width}\t{x.recs.size}\t{x.keptWidth}\t{x.textWidth}\t{x.restWidth}"] ++
    x.recs.map fun r => s!"leaf\t{f}\t{r.tsv}"

/-- The columns before those of a line's own. -/
def fieldsHeader : String := "key\tR\tt\ttd\tfuel\tcode\texp\tB\tK"

/-- The first lines of a samples log, after its first: the columns of the two kinds of line. -/
def headerLines : List String :=
  ["# a leaf of width w (units 2^-exp / potD) is kept, independently of the others, with probability min(1, w / 2^K); K = exp + log2 potD - B, potD = " ++ toString potD ++ "; untrusted diagnostics",
    s!"# cell\t{fieldsHeader}\tleaves\twidth\tkept\tkept_width\ttext_width\trest_width",
    s!"# leaf\t{fieldsHeader}\t{tsvHeader}"]

/-- What a `cell` line of a samples log gives of the cell's gap: the cell's key, its settings, and
the width of its open text leaves and of its other leaves; `none` for another line, or a `cell`
line without these columns. -/
def parseCellLine (l : String) : Option (String × Settings × Nat × Nat) := do
  let ws := l.splitOn "\t"
  let ["cell", key, R, t, td, fuel] := ws.take 6 | none
  let [text, rest] := ws.drop 14 | none
  return (key, ⟨← R.toNat?, ← t.toNat?, ← td.toNat?, ← fuel.toNat?⟩, ← text.toNat?, ← rest.toNat?)

end Chaitin.U2.LeafSample
