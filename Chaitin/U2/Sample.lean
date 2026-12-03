module

public import Chaitin.Cli
public import Chaitin.U2.Count

/-!
# `omega u2-sample`: the halting mass of a program, by sampling its data

`sampleHalt P c n fuel maxReads seed` runs the program `P` from the configuration `c` on `n`
pseudo-random data streams (splitmix64), each read on demand: the bits still in `c.input`
first, then fair coin flips. It counts how each run ends, and gives the fraction that halts
with a 95% Wilson interval. It is the ground truth to set against the bounds that the data
charger (`Chaitin.U2.DataBound`) gives a data leaf: for a leaf `Ev.data ctx P …` of the
explorer, the run is `sampleHalt P (P.start ctx.rdata.reverse) …` (`sampleLeaf`). Untrusted: it
proves nothing and no proof uses it.

Between two reads a run is deterministic, and `runSeg` follows it with Brent's cycle detection
on `(pc, registers)`. A run ends as one of:
* halted: `%` with every bit of `c.input` read;
* looped: an exact repeat between two reads, so it never reads again and never halts;
* illegal: an illegal branch, or `%` with bits of `c.input` unread; it never halts;
* out of fuel: still going after `fuel` steps since its last read;
* out of reads: about to read data bit `maxReads + 1` past `c.input`.
The last two are undecided.
-/

@[expose] public section

namespace Chaitin.U2.Sample

open Chaitin.U2 Chaitin.Cli

/-- One step of splitmix64 (G. Steele, D. Lea, C. Flood, OOPSLA 2014): the output and the next
state. -/
def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), s)

/-- A stream of pseudo-random bits: the splitmix64 state and the unused bits of its last output. -/
structure BitGen where
  /-- The splitmix64 state. -/
  state : UInt64
  /-- The unused bits, lowest first. -/
  word : UInt64 := 0
  /-- How many bits of `word` are unused. -/
  left : Nat := 0

/-- The next bit and the stream after it. -/
def BitGen.next (g : BitGen) : Bool × BitGen :=
  if g.left == 0 then
    let (w, s) := splitmix g.state
    (w &&& 1 == 1, ⟨s, w >>> 1, 63⟩)
  else (g.word &&& 1 == 1, { g with word := g.word >>> 1, left := g.left - 1 })

/-- How a sampled run ends. -/
inductive SampleEnd where
  /-- At `%`, with all its data read. -/
  | halt
  /-- An exact repeat between two reads. -/
  | loops
  /-- An illegal branch, or `%` with data unread. -/
  | fatal
  /-- Still going after `fuel` steps since its last read. -/
  | fuel
  /-- Out of data bits. -/
  | reads
  deriving DecidableEq, Repr

/-- The run of `P` from `(pc, regs)` with the data bits `input` to read first, then the bits of
`g`; `budget` reads in all are allowed. -/
def sampleOne (P : Program) (fuel : Nat) :
    Nat → Nat → Array Nat → List Bool → BitGen → SampleEnd × BitGen
  | budget, pc, regs, input, g =>
    match runSeg P fuel pc regs pc regs 1 0 0 with
    | .halt _ => (if input.isEmpty then .halt else .fatal, g)
    | .fatal => (.fatal, g)
    | .loops => (.loops, g)
    | .unknown _ _ => (.fuel, g)
    | .read r pc' regs' _ =>
      match budget with
      | 0 => (.reads, g)
      | k + 1 =>
        let (b, rest, g') : Bool × List Bool × BitGen := match input with
          | b :: bs => (b, bs, g)
          | [] => let (b, g') := g.next; (b, [], g')
        sampleOne P fuel k (pc' + 1) (regs'.setIfInBounds r b.toNat) rest g'

/-- The counts of `sampleHalt`. -/
structure SampleResult where
  /-- The runs sampled. -/
  samples : Nat := 0
  /-- The runs that halted. -/
  halts : Nat := 0
  /-- The runs that looped between two reads. -/
  loops : Nat := 0
  /-- The runs that ended in an illegal branch or at `%` with data unread. -/
  fatal : Nat := 0
  /-- The runs still going after `fuel` steps since their last read. -/
  fuel : Nat := 0
  /-- The runs out of data bits. -/
  reads : Nat := 0
  deriving DecidableEq, Repr

/-- Count one run that ends as `e`. -/
def SampleResult.add (r : SampleResult) : SampleEnd → SampleResult
  | .halt => { r with samples := r.samples + 1, halts := r.halts + 1 }
  | .loops => { r with samples := r.samples + 1, loops := r.loops + 1 }
  | .fatal => { r with samples := r.samples + 1, fatal := r.fatal + 1 }
  | .fuel => { r with samples := r.samples + 1, fuel := r.fuel + 1 }
  | .reads => { r with samples := r.samples + 1, reads := r.reads + 1 }

/-- The runs left undecided: out of fuel or out of reads. -/
def SampleResult.undecided (r : SampleResult) : Nat := r.fuel + r.reads

/-- The fraction of the runs that halted (0 with no runs). -/
def SampleResult.frac (r : SampleResult) : Float :=
  if r.samples == 0 then 0 else r.halts.toFloat / r.samples.toFloat

/-- The Wilson score interval for `k` successes in `n` trials, at `z` standard deviations
(`1.96`: about 95%). -/
def wilson (k n : Nat) (z : Float := 1.96) : Float × Float :=
  if n == 0 then (0, 1)
  else
    let nf := n.toFloat
    let p := k.toFloat / nf
    let z2 := z * z
    let den := 1 + z2 / nf
    let c := (p + z2 / (2 * nf)) / den
    let h := z * Float.sqrt (p * (1 - p) / nf + z2 / (4 * nf * nf)) / den
    (max 0 (c - h), min 1 (c + h))

/-- About 95% confidence interval on the halting probability: the Wilson lower end for the runs
that halted, and the Wilson upper end with the undecided runs counted as halting. -/
def SampleResult.ci (r : SampleResult) : Float × Float :=
  ((wilson r.halts r.samples).1, (wilson (r.halts + r.undecided) r.samples).2)

/-- Run `P` from `c` on `n` pseudo-random data streams from `seed`: each reads the bits of
`c.input` first, then fair coin flips, at most `maxReads` of them, with at most `fuel` steps
between two reads. -/
def sampleHalt (P : Program) (c : Config) (n fuel maxReads : Nat) (seed : UInt64) :
    SampleResult := Id.run do
  let mut g : BitGen := { state := seed }
  let mut r : SampleResult := {}
  for _ in [0:n] do
    let (e, g') := sampleOne P fuel (maxReads + c.input.length) c.pc c.regs c.input g
    g := g'
    r := r.add e
  return r

/-- `sampleHalt` from the start of `P` with the data `d` read first. -/
def sampleProgram (P : Program) (d : List Bool) (n fuel maxReads : Nat) (seed : UInt64) :
    SampleResult :=
  sampleHalt P (P.start d) n fuel maxReads seed

/-- `sampleHalt` for a data leaf of the explorer: the program `P` with the data bits `rdata`
(last first, as in `Ctx.rdata`) read first. -/
def sampleLeaf (P : Program) (rdata : List Bool) (n fuel maxReads : Nat) (seed : UInt64) :
    SampleResult :=
  sampleProgram P rdata.reverse n fuel maxReads seed

/-- The program and data of a U2 text `s`: its symbols up to the first `%`, then data bits `0`
and `1`; or an error. -/
def parseWord (s : String) : Except String (Program × List Bool) := do
  let cs := s.toList
  if let some c := cs.find? (· ∉ symbols) then throw s!"'{c}' is not a U2 symbol"
  let some i := cs.idxOf? '%' | throw "no %: not a complete program"
  let text := cs.take (i + 1)
  let data := cs.drop (i + 1)
  if let some c := data.find? (fun c => c != '0' && c != '1') then
    throw s!"'{c}' after % is not a data bit"
  let w := Text.toBits (text.map Code.ofChar) ++ data.map (· == '1')
  match decode w with
  | some pd => pure pd
  | none => throw s!"{String.ofList text} is not a U2 program"

/-- The report of `u2-sample` on the text `s`. -/
def report (s : String) (n fuel maxReads seed : Nat) : Except String String := do
  let (P, d) ← parseWord s
  let r := sampleProgram P d n fuel maxReads seed.toUInt64
  let (lo, hi) := r.ci
  pure <| s!"u2-sample {s} fuel {fuel}: {n} samples of at most {maxReads} data bits past the " ++
    s!"{d.length} given, seed {seed}\n" ++
    s!"  halted {r.halts}, looped {r.loops}, illegal {r.fatal}, out of fuel {r.fuel}, out of reads {r.reads}\n" ++
    s!"  halting fraction {fmtF r.frac 4}, 95% interval [{fmtF lo 4}, {fmtF hi 4}] (Wilson; undecided runs counted as halting for the upper end)"

/-- `u2-sample`: prints the report, or the error with exit code 2. -/
def sampleCmd (s : String) (n fuel maxReads seed : Nat) : IO UInt32 :=
  match report s n fuel maxReads seed with
  | .ok out => do IO.println out; return 0
  | .error e => do IO.eprintln s!"u2-sample: {e}"; return exitUsage

/-- The command of this module. -/
def commands : List Command := [
  { names := ["u2-sample"], params := [req "TEXT" .str, opt "fuel" "1000"]
    flags := [opt "samples" "10000", opt "reads" "1000", opt "seed" "2026"]
    help := "halting fraction of a program text (data bits after % read first) on random data, sampled (untrusted)"
    run := fun a => sampleCmd (a.str 0) (a.nat 2) (a.nat 1) (a.nat 3) (a.nat 4) }]

end Chaitin.U2.Sample
