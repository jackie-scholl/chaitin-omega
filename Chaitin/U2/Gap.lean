module

public import Chaitin.U2.Observe
public import Chaitin.U2.ParRun
public import Chaitin.U2.Render
public import Chaitin.U2.Run

/-!
# `omega u2-gap`: the leaves that make up the gap

`u2-gap R [t] [td] [top] [file] [--slices k] [--cache DIR]` walks the jobs of
`u2-run R t td 1000 slices --cache DIR` with `slices = k` (its frontier `u2ChunkSplits`, from the same plan `obtainPlan`,
fuel 1000) with the observer walk `u2JobO`, which is the job value `u2JobVal` itself
(`Chaitin.U2.u2JobO_tally`), and keeps every leaf whose charges differ: open text, data leaves (no
bits left, or not split), runs still going with all their data read, and undecided runs. The
width `hi − lo` of a leaf is its share of the gap: the widths sum to `hiS − loS` of the run's
tally, which `u2-run` rounds to its gap. It prints the `top` widest leaves, the `top` data leaves
widest for their weight (which shows the intervals that stay wide, such as `[1/2, 1]`), the `top`
complete programs with the widest data leaves, the programs' widths by text length and the widths
by kind, checks that the leaves add up to the tally `u2RunValue` of that frontier, whose weights
are those of `u2-run` (exiting with 1 if not), and with `file` writes every leaf as TSV
(`tsvHeader`: the columns up to `text` first, then the parser mode, the registers, the charges per
unit of weight and where the leaf stopped, `Rec.stop`). Untrusted: a diagnostic, not a proof.
-/

@[expose] public section

namespace Chaitin.U2.Gap

open Chaitin.Cli Chaitin.U2

/-- The kind of a leaf with a positive width. -/
inductive Kind where
  /-- Open text: charged `2^b · potL` and `2^b · pot`. -/
  | text
  /-- A read past the data with no bits left. -/
  | zero
  /-- A read past the data where the data are not split further. -/
  | cut
  /-- A run still going after `fuel` steps with all its data read, charged by `dataBound`. -/
  | run
  /-- A run still going, charged its full weight. -/
  | undec
  deriving DecidableEq, Inhabited, Repr

/-- The kinds, in the order of `Kind.idx`. -/
def kinds : List Kind := [.text, .zero, .cut, .run, .undec]

/-- The index of a kind in `kinds`. -/
def Kind.idx : Kind → Nat
  | .text => 0 | .zero => 1 | .cut => 2 | .run => 3 | .undec => 4

/-- A short name of the kind, for the TSV. -/
def Kind.tag : Kind → String
  | .text => "text" | .zero => "data0" | .cut => "datacut" | .run => "run" | .undec => "undec"

/-- A description of the kind. -/
def Kind.name : Kind → String
  | .text => "open text"
  | .zero => "data leaf, no bits left"
  | .cut => "data leaf, not split"
  | .run => "run going after fuel, data read, charged"
  | .undec => "undecided run, full weight"

/-- A leaf: its kind, text (last symbol first), data bits (last first), bits left and charges, in
units of `2^{-R} / potD`, and the parser mode and the registers at it (`.data []` and the
program's registers past the text). -/
structure Rec where
  /-- The kind. -/
  kind : Kind
  /-- The symbols of the text, last first. -/
  rpath : List Nat
  /-- The data bits, last first. -/
  rdata : List Bool
  /-- The bits left. -/
  bits : Nat
  /-- The lower charge. -/
  lo : Nat
  /-- The upper charge. -/
  hi : Nat
  /-- The parser mode. -/
  mode : Mode := .data []
  /-- The registers. -/
  nregs : Nat := 0
  deriving Inhabited

/-- The width of a leaf. -/
def Rec.width (r : Rec) : Nat := r.hi - r.lo

/-- A leaf's charges per unit of its weight `2^bits` (in units of `1 / potD`): for open text,
`leafLo` and `pot`; for data leaves, the data bounds; for undecided runs, `0` and `potD`. -/
def Rec.perUnit (r : Rec) : Nat × Nat := (r.lo / 2 ^ r.bits, r.hi / 2 ^ r.bits)

/-- Where a leaf stopped: open text at the threshold (4 bits left or more) or at the depth (fewer
than 4, no symbol fits), a data leaf at the depth (no bits left), as narrow (its bounds at most one
unit apart) or at the data threshold, a run at the fuel. -/
def Rec.stop (r : Rec) : String :=
  match r.kind with
  | .text => if r.bits ≥ 4 then "threshold" else "depth"
  | .zero => "depth"
  | .cut => if r.perUnit.2 ≤ r.perUnit.1 + 1 then "narrow" else "threshold"
  | .run | .undec => "fuel"

/-- A data leaf (no bits left, not split, or a run charged by `dataBound`). -/
def Rec.isData (r : Rec) : Bool := r.kind == .zero || r.kind == .cut || r.kind == .run

/-- `x` is wider than `y` for its weight, or as wide and wider. -/
def Rec.relGt (x y : Rec) : Bool :=
  let a := x.width * 2 ^ y.bits
  let b := y.width * 2 ^ x.bits
  a > b || (a == b && x.width > y.width)

/-- The leaf of an event, if it is one with charges. -/
def leafOf : Ev → Option Rec
  | .text c s _ lo hi => some ⟨.text, c.rpath, c.rdata, c.bits, lo, hi, s.mode, s.nregs⟩
  | .data c P k lo hi =>
    some ⟨match k with | .zero => .zero | .cut => .cut | .run => .run, c.rpath, c.rdata, c.bits,
      lo, hi, .data [], P.nregs⟩
  | .undec c P w => some ⟨.undec, c.rpath, c.rdata, c.bits, 0, potD * w, .data [], P.nregs⟩
  | _ => none

/-- What the walk of one job collects. -/
structure Acc where
  /-- The leaves with a positive width. -/
  recs : Array Rec := #[]
  /-- The complete programs: the text (last symbol first), the width of their leaves and the
  number of leaves with a positive width. -/
  progs : Array (List Nat × Nat × Nat) := #[]
  /-- The tally of every event. -/
  tally : Tally := 0
  /-- The leaves whose upper charge is below the lower one. -/
  neg : Nat := 0

/-- The observer of `u2-gap`. -/
def obs (a : Acc) (e : Ev) : Acc :=
  let a := { a with tally := a.tally + e.tally }
  match e with
  | .prog c _ => { a with progs := a.progs.push (c.rpath, 0, 0) }
  | _ =>
    match leafOf e with
    | none => a
    | some r =>
      let a := if r.hi < r.lo then { a with neg := a.neg + 1 } else a
      if r.lo < r.hi then
        let a := { a with recs := a.recs.push r }
        if r.kind != .text then
          { a with progs := a.progs.modify (a.progs.size - 1) fun (p, w, n) => (p, w + r.width, n + 1) }
        else a
      else a

/-- The result of one job: its leaves (all of them, or none when not kept), its `top` widest
leaves and programs, the widths and leaves by kind, its tally and its leaves with `hi < lo`. -/
structure JobGap where
  /-- All the leaves with a positive width, if kept. -/
  recs : Array Rec
  /-- The widest leaves. -/
  top : Array Rec
  /-- The data leaves widest for their weight (`Rec.relGt`). -/
  topRel : Array Rec
  /-- The programs with the widest leaves. -/
  progs : Array (List Nat × Nat × Nat)
  /-- Per text length in symbols: the programs with a positive width and their width. -/
  progsByLen : Array (Nat × Nat)
  /-- Per kind (`Kind.idx`): the leaves and their width. -/
  byKind : Array (Nat × Nat)
  /-- Per bits left: the leaves and their width. -/
  byBits : Array (Nat × Nat)
  /-- Per length in `prefixLens`, the width of the leaves below each text prefix of that many
  symbols (first symbol first). -/
  byPrefix : Array (Std.HashMap (List Nat) Nat)
  /-- The tally of the job. -/
  tally : Tally
  /-- The leaves with `hi < lo`. -/
  neg : Nat

/-- What the walk of the job `j` of `u2-run R t td` (fuel `fuel`) collects. -/
def jobAcc (R t td fuel : Nat) (j : Job) : Acc := u2JobO obs fuel (u2Thresh R t) (u2Thresh R td) j {}

/-- The prefix lengths, in symbols, by which `u2-gap` sums the widths. -/
def prefixLens : List Nat := [3, 5, 8]

/-- Add `n` leaves of width `w` at `i`, growing `a` as needed. -/
def addAt (a : Array (Nat × Nat)) (i : Nat) (nw : Nat × Nat) : Array (Nat × Nat) :=
  let a := if i < a.size then a else a ++ Array.replicate (i + 1 - a.size) (0, 0)
  a.modify i fun (n, x) => (n + nw.1, x + nw.2)

/-- The walk of the job `j` of `u2-run R t td` (fuel `fuel`), keeping all its leaves when `keep`
holds. -/
def gapJob (R t td fuel top : Nat) (keep : Bool) (j : Job) : JobGap :=
  let a := jobAcc R t td fuel j
  let byKind := a.recs.foldl (init := Array.replicate kinds.length (0, 0)) fun k r =>
    k.modify r.kind.idx fun (n, w) => (n + 1, w + r.width)
  let byBits := a.recs.foldl (init := #[]) fun k r => addAt k r.bits (1, r.width)
  let byPrefix := prefixLens.toArray.map fun L =>
    a.recs.foldl (init := ({} : Std.HashMap (List Nat) Nat)) fun m r =>
      let p := r.rpath.reverse.take L
      m.insert p (m.getD p 0 + r.width)
  let top' := (a.recs.qsort fun x y => x.width > y.width).extract 0 top
  let topRel := ((a.recs.filter (·.isData)).qsort Rec.relGt).extract 0 top
  let wide := a.progs.filter (·.2.1 > 0)
  let progs := (wide.qsort fun x y => x.2.1 > y.2.1).extract 0 top
  let progsByLen := wide.foldl (init := #[]) fun k (p, w, _) => addAt k p.length (1, w)
  { recs := if keep then a.recs else #[], top := top', topRel, progs, progsByLen, byKind, byBits,
    byPrefix, tally := a.tally, neg := a.neg }

/-- The text of the symbols `p`, first first. -/
def pathText (p : List Nat) : String :=
  Text.toString (p.map fun c => ⟨c % 16, Nat.mod_lt _ (by decide)⟩)

/-- The text of the symbols `rp`, last first. -/
def textOf (rp : List Nat) : String := pathText rp.reverse

/-- The data bits `rd`, last first. -/
def dataOf (rd : List Bool) : String := String.ofList (rd.reverse.map fun b => if b then '1' else '0')

/-- `x` in units of `2^{-R}` from units of `2^{-R} / potD`. -/
def u (x : Nat) : Float := x.toFloat / potD.toFloat

/-- The symbol of the instruction. -/
def opChar : Op → Char
  | .eq => '=' | .set => '&' | .add => '+' | .read => '!'

/-- A parser mode: the instruction in progress with `R` for each finished operand and the token
in progress (`·` none, a name, `0`, or `1…` for a constant), `idle` or `data`. -/
def modeKey : Mode → String
  | .idle => "idle"
  | .data _ => "data"
  | .ops op args tok =>
    let t := match tok with
      | .none => "·"
      | .name v => Text.toString ((nameDigits v).map letterCode)
      | .num _ z => if z then "0" else "1…"
    String.ofList [opChar op] ++ String.join (args.map fun _ => "R,") ++ t

/-- The columns of the TSV. -/
def tsvHeader : String :=
  "kind\twidth\tlo\thi\tbits_left\tdata\ttext\tmode\tregs\tpot\tlower\tstop"

/-- The TSV line of a leaf. -/
def Rec.tsv (r : Rec) : String :=
  s!"{r.kind.tag}\t{r.width}\t{r.lo}\t{r.hi}\t{r.bits}\t{dataOf r.rdata}\t{textOf r.rpath}\t{modeKey r.mode}\t{r.nregs}\t{r.perUnit.2}\t{r.perUnit.1}\t{r.stop}"

/-- `u2-gap`: see the module docstring. -/
def gapCmd (R t td top : Nat) (file : String) (slices : Nat) (cache : String) : IO UInt32 := do
  let fuel := 1000
  let m : ChunkGen.ChunkCert := ⟨"", fuel, R, t, td, slices⟩
  let (some p, _) ← Run.obtainPlan m (← Run.openCache cache) false
    | throw (IO.userError "no frontier")
  let splits := p.splits
  let jobs := runOrder (u2Jobs splits R)
  IO.println s!"u2-gap depth {R}, t {t}, td {td}: the leaves of the {jobs.length} jobs of u2-run {R} {t} {td} (u2ChunkSplits {fuel} {R} {t} {td} {p.share}; untrusted)"
  (← IO.getStdout).flush
  let t0 ← IO.monoMsNow
  let keep := file != ""
  let res := (parMap (fun j => gapJob R t td fuel top keep (freshJob j)) jobs).toArray
  let tally := res.foldl (· + ·.tally) 0
  let byKind := res.foldl (init := Array.replicate kinds.length (0, 0)) fun k g =>
    (k.zip g.byKind).map fun ((n, w), (n', w')) => (n + n', w + w')
  let neg := res.foldl (· + ·.neg) 0
  IO.println s!"walked in {(← IO.monoMsNow) - t0} ms"
  let run := u2RunValue fuel (u2Thresh R t) (u2Thresh R td) R splits
  let lo := tally.lo potD
  let hi := tally.hi potD
  let total := byKind.foldl (· + ·.2) 0
  let exact := tally.hiS potD - tally.loS potD
  IO.println s!"{lo} / 2^{R} ≤ Ω_U2 ≤ {hi} / 2^{R}: gap {hi - lo} / 2^{R}; the leaves' widths sum to {fmtF (u total) 2} / 2^{R} (the gap before rounding)"
  let okRun := tally.weights == run.weights
  let okSum := total == exact && neg == 0
  IO.println s!"check: the walk's tally {if okRun then "equals" else "DIFFERS FROM"} that of u2-run ({run.lo potD} ≤ {run.hi potD}); the widths {if okSum then "sum to" else "DO NOT sum to"} hiS − loS = {exact}{if neg > 0 then s!" ({neg} leaves with hi < lo)" else ""}"
  IO.println s!"by kind: leaves with a positive width, width (units 2^-{R}), share of the gap"
  for k in kinds do
    let (n, w) := byKind[k.idx]!
    IO.println s!"  {pad 42 k.name} {pad 9 (toString n)} {pad 12 (fmtF (u w) 1)} {pad 7 (pct w.toFloat total.toFloat)}"
  let byBits := res.foldl (init := #[]) fun k g =>
    (List.range g.byBits.size).foldl (init := k) fun k i => addAt k i g.byBits[i]!
  IO.println s!"by bits left: leaves, width, share"
  for i in [0:byBits.size] do
    let (n, w) := byBits[i]!
    if n > 0 then
      IO.println s!"  {pad 3 (toString i)} {pad 9 (toString n)} {pad 12 (fmtF (u w) 1)} {pad 7 (pct w.toFloat total.toFloat)}"
  for L in prefixLens, li in [0:prefixLens.length] do
    let m := res.foldl (init := ({} : Std.HashMap (List Nat) Nat)) fun m g =>
      (g.byPrefix[li]!).fold (init := m) fun m p w => m.insert p (m.getD p 0 + w)
    let ps := m.toArray.qsort fun x y => x.2 > y.2
    IO.println s!"the {min top ps.size} of {ps.size} text prefixes of {L} symbols with the widest leaves below them: width, share, prefix"
    for (p, w) in ps.extract 0 top do
      IO.println s!"  {pad 10 (fmtF (u w) 1)} {pad 7 (pct w.toFloat total.toFloat)}  {textOf p.reverse}"
  let tops := (res.flatMap (·.top)).qsort fun x y => x.width > y.width
  IO.println s!"the {top} widest leaves: width, share, kind, bits left, lo, hi (units 2^-{R}), text [data bits]"
  for r in tops.extract 0 top do
    let d := if r.rdata.isEmpty then "" else s!" [{dataOf r.rdata}]"
    IO.println s!"  {pad 10 (fmtF (u r.width) 1)} {pad 6 (pct r.width.toFloat total.toFloat)} {pad 7 r.kind.tag} {pad 3 (toString r.bits)} {pad 10 (fmtF (u r.lo) 1)} {pad 10 (fmtF (u r.hi) 1)}  {textOf r.rpath}{d}"
  let rel := (res.flatMap (·.topRel)).qsort Rec.relGt
  IO.println s!"the {top} data leaves widest for their weight 2^bits: width / weight (units 1/{potD}), lower / weight, upper / weight (units 1), width (units 2^-{R} / {potD}), kind, stop, bits left, text [data bits]"
  for r in rel.extract 0 top do
    let f (x : Nat) := fmtF (x.toFloat / potD.toFloat) 6
    let (l, h) := r.perUnit
    IO.println s!"  {pad 10 (toString (h - l))} {pad 8 (f l)} {pad 8 (f h)} {pad 16 (toString r.width)} {pad 7 r.kind.tag} {pad 9 r.stop} {pad 3 (toString r.bits)}  {textOf r.rpath} [{dataOf r.rdata}]"
  let progs := (res.flatMap (·.progs)).qsort fun x y => x.2.1 > y.2.1
  let pw := progs.foldl (· + ·.2.1) 0
  IO.println s!"the {top} complete programs with the widest data leaves (of {fmtF (u pw) 1} / 2^{R} in data leaves and runs): width, share of the gap, leaves, text"
  for (p, w, n) in progs.extract 0 top do
    IO.println s!"  {pad 10 (fmtF (u w) 1)} {pad 6 (pct w.toFloat total.toFloat)} {pad 6 (toString n)}  {textOf p}"
  let byLen := res.foldl (init := #[]) fun k g =>
    (List.range g.progsByLen.size).foldl (init := k) fun k i => addAt k i g.progsByLen[i]!
  IO.println s!"the complete programs with a positive width by text length: bits, programs, width, share of the gap"
  for i in [0:byLen.size] do
    let (n, w) := byLen[i]!
    if n > 0 then
      IO.println s!"  {pad 3 (toString (4 * i))} {pad 9 (toString n)} {pad 12 (fmtF (u w) 1)} {pad 7 (pct w.toFloat total.toFloat)}"
  if keep then
    let h ← IO.FS.Handle.mk file .write
    h.putStrLn s!"# u2-gap {R} {t} {td}: lo, hi and width in units of 2^-{R} / {potD}; pot and lower: hi and lo per unit of weight 2^bits_left, in units of 1 / {potD}"
    h.putStrLn tsvHeader
    for g in res do
      for r in g.recs do h.putStrLn r.tsv
    h.flush
    IO.println s!"wrote {res.foldl (· + ·.recs.size) 0} leaves to {file}"
  return if okRun && okSum then 0 else 1

/-- The command of this module. -/
def command : Command :=
  { names := ["u2-gap"]
    params := [{ name := "R" }, { name := "t", dflt := "R" }, { name := "td", dflt := "0" },
      { name := "top", dflt := "30" }, { name := "file", kind := .str, dflt := "" }]
    flags := [{ name := "slices", dflt := "0" },
      { name := "cache", kind := .str, dflt := Run.defaultCache }]
    help := "the leaves of u2-run R t td (its frontier for --slices and --cache) by their width (their share of the gap), the top ones, by kind and by program, optionally all as TSV (untrusted)"
    run := fun a => gapCmd (a.nat 0) (a.nat 1) (a.nat 2) (a.nat 3) (a.str 4) (a.nat 5) (a.str 6) }

end Chaitin.U2.Gap
