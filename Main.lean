import Chaitin.Deciders
import Chaitin.Potential

/-!
* `lake exe omega table [maxBits] [fuel]` enumerates every word of at most `maxBits` bits and
  prints, per length, how many halt and how many are still `unknown` after `fuel` steps.
* `lake exe omega bounds [depth] [fuel]` runs `tailBoundsC (baseVerdict fuel) false depth`, the
  per-character explorer, which is the computation `omega_bounds_base` certifies, and prints the
  interval and the binary digits of Ω that it pins down.
* `lake exe omega compare [depth] [fuel]` also runs `tailBounds`, the per-bit explorer that
  `omega_bounds` certifies, and `plainBounds`, the bound that counts the full weight of every
  open prefix (`omega_bounds_plain`).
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

/-- Print an interval `lo / 2^depth ≤ Ω ≤ hi / (den · 2^depth)` and the bits it fixes. -/
def report (name : String) (depth lo hi den ms : Nat) : IO Unit := do
  let d := den * 2 ^ depth
  let lo := lo * den
  let agree := (List.range (depth + 1)).takeWhile fun k =>
    lo * 2 ^ k / d = hi * 2 ^ k / d
  let k := agree.length - 1
  IO.println s!"{name}: {lo / den} / 2^{depth} ≤ Ω ≤ {hi} / ({den}·2^{depth})   ({ms} ms)"
  IO.println s!"  gap {(hi - lo).toFloat / den.toFloat} / 2^{depth}; the endpoints share {k} leading bits: 0.{binDigits lo d k}"

def bounds (depth fuel : Nat) (plain : Bool) : IO Unit := do
  let t0 ← IO.monoMsNow
  let (lo, hi) := tailBoundsC (baseVerdict fuel) false depth
  let t1 ← IO.monoMsNow
  report "tail bound" depth lo hi tailE (t1 - t0)
  if plain then
    let t0 ← IO.monoMsNow
    let (lo, hi) := tailBounds (Classifier.base fuel).f depth
    let t1 ← IO.monoMsNow
    report "per-bit tail bound" depth lo hi tailE (t1 - t0)
    let t0 ← IO.monoMsNow
    let (lo, hi) := plainBounds (Classifier.base fuel).f depth
    let t1 ← IO.monoMsNow
    report "plain bound" depth lo hi 1 (t1 - t0)

def main (args : List String) : IO Unit := do
  let num (i : Nat) (dflt : Nat) := (args[i]? >>= String.toNat?).getD dflt
  match args[0]? with
  | some "bounds" => bounds (num 1 28) (num 2 100) false
  | some "compare" => bounds (num 1 28) (num 2 100) true
  | some "table" => table (num 1 42) (num 2 100)
  | _ =>
    IO.println "usage: omega (table [maxBits] [fuel] | bounds [depth] [fuel] | compare [depth] [fuel])"
