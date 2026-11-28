import Chaitin.Bounds

/-!
* `lake exe omega table [maxBits] [fuel]` enumerates every word of at most `maxBits` bits and
  prints, per length, how many halt and how many are still `unknown` after `fuel` steps.
* `lake exe omega table7 [maxChars] [fuel]` is the regression check for the program-text
  semantics. It counts with the old accounting of Calude–Dinneen–Shu, where each data bit was
  a 7-bit character `0`/`1`: a halting word with `k` program characters and `m` data bits counts
  as an old word of `k + m` characters. The counts are printed next to the paper's Table 1.
* `lake exe omega bounds [depth] [fuel]` runs `exploreS (Classifier.base fuel).f depth []
  BState.init`, which is the computation `omega_bounds` certifies, and prints the interval and
  the binary digits of Ω that it pins down.
-/

open Chaitin

def table1 : List (Nat × Nat) :=
  [(7, 1), (14, 1), (21, 3), (28, 8), (35, 50), (42, 311), (49, 1012), (56, 4382),
   (63, 19164), (70, 99785), (77, 515279), (84, 2559837)]

structure Counts where
  halts : Array Nat
  unknown : Array Nat
  samples : Array String

/-- Walk the words extending `rev.reverse` (parser state `s`). `size rev s` is the length a
word is counted under; words longer than `maxLen` are not visited. -/
partial def dfs (size : List Bool → BState → Nat) (maxLen fuel : Nat) (s : BState)
    (rev : List Bool) (acc : Counts) : Counts :=
  let len := size rev s
  match classifyState fuel s with
  | .halts => { acc with halts := acc.halts.modify len (· + 1) }
  | .dead => acc
  | .unknown =>
    { acc with unknown := acc.unknown.modify len (· + 1),
               samples := if acc.samples.size < 20
                 then acc.samples.push (Word.toString rev.reverse) else acc.samples }
  | .split =>
    [false, true].foldl (init := acc) fun acc b =>
      match s.feedBit b with
      | some s' => if size (b :: rev) s' ≤ maxLen then dfs size maxLen fuel s' (b :: rev) acc
                   else acc
      | none => acc

def dataLen (s : BState) : Nat :=
  match s.ps.mode with
  | .data bits => bits.length
  | _ => 0

/-- Bit length. -/
def bitSize (rev : List Bool) (_ : BState) : Nat := rev.length

/-- Length in the old accounting: program characters plus data bits, rounding a partial
character up. -/
def oldSize (rev : List Bool) (s : BState) : Nat :=
  let m := dataLen s
  (rev.length - m + 6) / 7 + m

def printSamples (r : Counts) : IO Unit :=
  unless r.samples.isEmpty do
    IO.println s!"unknown samples: {r.samples}"

def table (maxLen fuel : Nat) : IO Unit := do
  let z := Array.replicate (maxLen + 1) 0
  let r := dfs bitSize maxLen fuel BState.init [] ⟨z, z, #[]⟩
  IO.println s!"bits  halting  unknown(fuel {fuel})"
  for k in [1:maxLen + 1] do
    IO.println s!"{k}  {r.halts[k]!}  {r.unknown[k]!}"
  printSamples r

def table7 (maxLen fuel : Nat) : IO Unit := do
  let z := Array.replicate (maxLen + 1) 0
  let r := dfs oldSize maxLen fuel BState.init [] ⟨z, z, #[]⟩
  IO.println s!"chars  bits  halting  paper  unknown(fuel {fuel})"
  for k in [1:maxLen + 1] do
    let paper := (table1.lookup (7 * k)).map toString |>.getD "-"
    IO.println s!"{k}  {7 * k}  {r.halts[k]!}  {paper}  {r.unknown[k]!}"
  printSamples r

/-- The first `k` binary digits of `n / d`, for `n < d`. -/
def binDigits (n d k : Nat) : String :=
  String.ofList ((List.range k).map fun i => if (n * 2 ^ (i + 1) / d) % 2 = 1 then '1' else '0')

def bounds (depth fuel : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let (lo, hi) := exploreS (Classifier.base fuel).f depth [] BState.init
  let t1 ← IO.monoMsNow
  let d := 2 ^ depth
  IO.println s!"{lo} / 2^{depth} ≤ Ω ≤ {hi} / 2^{depth}   ({t1 - t0} ms)"
  let agree := (List.range (depth + 1)).takeWhile fun k =>
    lo * 2 ^ k / d = hi * 2 ^ k / d
  let k := agree.length - 1
  IO.println s!"lower: 0.{binDigits lo d depth}"
  IO.println s!"upper: 0.{binDigits hi d depth}"
  IO.println s!"the endpoints share {k} leading bits: 0.{binDigits lo d k}"

def main (args : List String) : IO Unit := do
  let num (i : Nat) (dflt : Nat) := (args[i]? >>= String.toNat?).getD dflt
  match args[0]? with
  | some "bounds" => bounds (num 1 28) (num 2 100)
  | some "table" => table (num 1 42) (num 2 100)
  | some "table7" => table7 (num 1 6) (num 2 100)
  | _ =>
    IO.println "usage: omega (table [maxBits] [fuel] | table7 [maxChars] [fuel] | bounds [depth] [fuel])"
