import Chaitin.Deciders

/-!
* `lake exe omega table [maxBits] [fuel]` enumerates every word of at most `maxBits` bits and
  prints, per length, how many halt and how many are still `unknown` after `fuel` steps.
* `lake exe omega bounds [depth] [fuel]` runs `exploreS (Classifier.base fuel).f depth []
  BState.init`, which is the computation `omega_bounds` certifies, and prints the interval and
  the binary digits of Ω that it pins down.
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
  | _ =>
    IO.println "usage: omega (table [maxBits] [fuel] | bounds [depth] [fuel])"
