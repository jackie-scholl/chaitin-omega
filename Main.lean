import Chaitin.Bounds

/-!
* `lake exe omega table [maxChars] [fuel]` enumerates every word of at most `maxChars`
  characters (7 bits each) and prints, per length, how many halt and how many are still
  `unknown` after `fuel` steps, next to Calude–Dinneen–Shu Table 1.
* `lake exe omega bounds [depth] [fuel]` runs `exploreS (Classifier.base fuel).f depth []
  PState.init`, which is the computation `omega_bounds` certifies, and prints the interval and the binary digits of Ω
  that it pins down.
-/

open Chaitin

def table1 : List (Nat × Nat) :=
  [(7, 1), (14, 1), (21, 3), (28, 8), (35, 50), (42, 311), (49, 1012), (56, 4382),
   (63, 19164), (70, 99785), (77, 515279), (84, 2559837)]

structure Counts where
  halts : Array Nat
  unknown : Array Nat
  samples : Array String

partial def dfs (maxLen fuel : Nat) (s : PState) (rev : List Code) (acc : Counts) : Counts :=
  let len := rev.length
  match classifyState fuel s with
  | .halts => { acc with halts := acc.halts.modify len (· + 1) }
  | .dead => acc
  | .unknown =>
    { acc with unknown := acc.unknown.modify len (· + 1),
               samples := if acc.samples.size < 20
                 then acc.samples.push (Word.toString rev.reverse) else acc.samples }
  | .split =>
    if len ≥ maxLen then acc
    else
      alphabet.foldl (init := acc) fun acc c =>
        match feed s c with
        | some s' => dfs maxLen fuel s' (c :: rev) acc
        | none => acc

def table (maxLen fuel : Nat) : IO Unit := do
  let z := Array.replicate (maxLen + 1) 0
  let r := dfs maxLen fuel PState.init [] ⟨z, z, #[]⟩
  IO.println s!"chars  bits  halting  paper  unknown(fuel {fuel})"
  for k in [1:maxLen + 1] do
    let paper := (table1.lookup (7 * k)).map toString |>.getD "-"
    IO.println s!"{k}  {7 * k}  {r.halts[k]!}  {paper}  {r.unknown[k]!}"
  unless r.samples.isEmpty do
    IO.println s!"unknown samples: {r.samples}"

/-- The first `k` binary digits of `n / d`, for `n < d`. -/
def binDigits (n d k : Nat) : String :=
  String.ofList ((List.range k).map fun i => if (n * 2 ^ (i + 1) / d) % 2 = 1 then '1' else '0')

def bounds (depth fuel : Nat) : IO Unit := do
  let (lo, hi) := exploreS (Classifier.base fuel).f depth [] PState.init
  let d := 128 ^ depth
  IO.println s!"{lo} / 128^{depth} ≤ Ω ≤ {hi} / 128^{depth}"
  let agree := (List.range (7 * depth + 1)).takeWhile fun k =>
    lo * 2 ^ k / d = hi * 2 ^ k / d
  let k := agree.length - 1
  IO.println s!"lower: 0.{binDigits lo d (7 * depth)}"
  IO.println s!"upper: 0.{binDigits hi d (7 * depth)}"
  IO.println s!"the endpoints share {k} leading bits: 0.{binDigits lo d k}"

def main (args : List String) : IO Unit := do
  let num (i : Nat) (dflt : Nat) := (args[i]? >>= String.toNat?).getD dflt
  match args[0]? with
  | some "bounds" => bounds (num 1 4) (num 2 100)
  | some "table" => table (num 1 6) (num 2 100)
  | _ => IO.println "usage: omega (table [maxChars] [fuel] | bounds [depth] [fuel])"
