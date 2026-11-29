import Chaitin.U.Decide

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# Counting halting words

`countWords maxLen fuel` classifies every word of at most `maxLen` bits with `stateVerdict`, and
counts the halting and unknown ones per bit length; `haltingWords` lists the halting words of one
length. `lake exe omega u table` prints the counts.
-/

namespace Chaitin.U

/-! ## Counting halting words -/

structure Counts where
  /-- `halts[k]`: words of `k` bits that halt within the fuel. -/
  halts : Array Nat
  /-- `unknown[k]`: words of `k` bits that `stateVerdict` can't settle. -/
  unknown : Array Nat
  /-- The first 20 unknown words, rendered by `Word.toString`. -/
  samples : Array String

def Counts.add (acc : Counts) (v : Verdict) (rev : List Bool) : Counts :=
  match v with
  | .halts => { acc with halts := acc.halts.modify rev.length (· + 1) }
  | .unknown =>
    { acc with unknown := acc.unknown.modify rev.length (· + 1),
               samples := if acc.samples.size < 20
                 then acc.samples.push (Word.toString rev.reverse) else acc.samples }
  | _ => acc

/-- Classify every word extending `rev.reverse` (parser state `s`) with at most `budget` more
bits, adding the halting and unknown ones to `acc`. -/
def countFrom (fuel : Nat) : Nat → List Bool → BState → Counts → Counts
  | budget, rev, s, acc =>
    let v := stateVerdict fuel s
    match v, budget with
    | .split, b + 1 =>
      let acc := match s.feedBit false with
        | some s' => countFrom fuel b (false :: rev) s' acc
        | none => acc
      match s.feedBit true with
      | some s' => countFrom fuel b (true :: rev) s' acc
      | none => acc
    | _, _ => acc.add v rev

/-- Halting and unknown counts for every bit length up to `maxLen`, with `fuel` steps per run. -/
def countWords (maxLen fuel : Nat) : Counts :=
  let z := Array.replicate (maxLen + 1) 0
  countFrom fuel maxLen [] BState.init ⟨z, z, #[]⟩

/-- The halting words of exactly `len` bits, rendered by `Word.toString`. -/
def haltingWords (len fuel : Nat) : List String :=
  go len [] BState.init
where
  go : Nat → List Bool → BState → List String
    | budget, rev, s =>
      match stateVerdict fuel s, budget with
      | .halts, 0 => [Word.toString rev.reverse]
      | .split, b + 1 =>
        ((s.feedBit false).map (go b (false :: rev))).getD [] ++
          ((s.feedBit true).map (go b (true :: rev))).getD []
      | _, _ => []

end Chaitin.U
