import Chaitin.U2.Bench

/-!
Tests of `u2-bench` and `u2-compare-units` (`Chaitin.U2.Bench`) that need no store: their
arguments, the estimated times, the systematic sample with probability proportional to size, the
descent's choice of a child on fixed times, the units file, and that `u2-compare-units` under
`default` values a unit as `u2-deepen` does.
-/

namespace Chaitin.U2.BenchTests

open Chaitin.Cli Chaitin.U2 Chaitin.U2.Bench Chaitin.U2.Deepen Chaitin.U2.Sched

/-! ### Arguments -/

def cmd (name : String) : Command :=
  (Bench.commands.find? (·.names.contains name)).getD
    { names := [], params := [], help := "", run := fun _ => pure 1 }

def parsed (name : String) (args : List String) : Option (List String) :=
  (parseArgs (cmd name) args).toOption.map (·.vals.toList)

#guard parsed "u2-bench" ["92"] ==
  some ["92", ".lake/omega-store", "12", "2026", "20", "0", "0", "none", "none"]
#guard parsed "u2-bench" ["100", "--units", "6", "--target", "5", "--run", "1", "--store", "s"] ==
  some ["100", "s", "6", "2026", "5", "0", "1", "none", "none"]
#guard parsed "u2-bench" ["--load", "u.txt", "--run", "1", "--threads", "4"] ==
  some ["0", ".lake/omega-store", "12", "2026", "20", "4", "1", "none", "u.txt"]
#guard parsed "u2-bench" ["92", "--save=u.txt", "--seed", "7"] ==
  some ["92", ".lake/omega-store", "12", "7", "20", "0", "0", "u.txt", "none"]
#guard parsed "u2-bench" ["92", "--units", "x"] == none
#guard parsed "u2-bench" ["92", "--run"] == none
#guard parsed "u2-bench" ["92", "8"] == none
#guard parsed "u2-compare-units" ["u.txt", "default", "nolow"] ==
  some ["u.txt", "default", "nolow", "0"]
#guard parsed "u2-compare-units" ["u.txt", "default", "nolow", "--threads", "8"] ==
  some ["u.txt", "default", "nolow", "8"]
#guard parsed "u2-compare-units" ["u.txt", "default"] == none

/-! ### Estimated times -/

/-- Whether `a` is within `1e-9` of `b`. -/
def near (a b : Float) : Bool := (a - b).abs < 1e-9

#guard (cellGrowth #[(88, 1000000000), (92, 4000000000)]).map (near 4) == some true
#guard (cellGrowth #[(84, 1000000000), (92, 16000000000)]).map (near 4) == some true
-- Too short a time, or a single depth, gives no growth.
#guard cellGrowth #[(88, 1000), (92, 4000000000)] == none
#guard cellGrowth #[(92, 4000000000)] == none
#guard median #[3, 1, 2] == some 2 && median #[4, 1, 3, 2] == some 3 && median #[] == none
#guard (fitGrowth ((({} : Timings).add "a" 88 1000000000).add "a" 92 2000000000 |>.add "b" 92 5)).2 == 1
-- A time at the depth itself, or else the deepest scaled by the growth per 4 bits.
#guard estNs 4 92 #[(84, 1000000000), (92, 3000000000)] == some 3000000000
#guard estNs 4 92 #[(80, 7), (84, 1000000000)] == some 16000000000
#guard estNs 4 92 #[] == none
#guard ((({} : Timings).add "a" 92 5).add "a" 88 3 |>.add "a" 92 6).getD "a" #[] == #[(88, 3), (92, 6)]

/-! ### The sample

The positions `(s + i) / n` of the total fall in the item whose range holds them; an item of weight 0
is never drawn. -/

#guard (ppsDraws #[1, 0, 3] 4 0.5).map (·.1) == #[0, 2, 2, 2]
#guard (ppsDraws #[1, 0, 3] 4 0.5)[0]!.2 == 0.5 && (ppsDraws #[1, 0, 3] 4 0.5)[2]!.2 == 0.5
#guard (ppsDraws #[1, 0, 3] 4 0).map (·.1) == #[0, 2, 2, 2]
#guard (ppsDraws #[5, 1, 1, 1] 4 0.1).map (·.1) == #[0, 0, 0, 2]
#guard ppsDraws #[0, 0] 3 0.5 == #[] && ppsDraws #[] 3 0.5 == #[]
#guard (ppsDraws #[2, 2] 2 0.99).map (·.1) == #[0, 1]
#guard let s := startOf 2026; 0 ≤ s && s < 1
#guard startOf 1 != startOf 2

/-! ### The descent

The child whose range of the cumulative times holds the draw's position, with its share and the
position within it. -/

#guard childAt #[0, 2, 0, 6] 0.5 == some (3, 0.75, 1 / 3)
#guard childAt #[0, 2, 0, 6] 0.2 == some (1, 0.25, 0.8)
#guard childAt #[0, 0, 0] 0.5 == none

#guard
  let d : Draw := { cell := ⟨[1]⟩, est := 100, pos := 0.5, chain := #["1 0.10 s"] }
  let ts := (Array.range 16).map fun i => if i == 10 then 3 else if i == 2 then 1 else 0
  let e := d.step ts 80
  (e.cell.key, e.est, e.pos, e.chain, e.stuck) ==
    ("1a", 75, 1 / 3, #["1 0.10 s", "+a 75.0% at 80"], false)
#guard (({ cell := ⟨[1]⟩, est := 100, pos := 0.5, chain := #[] } : Draw).step
  ((Array.range 16).map fun _ => 0) 80).stuck
#guard children ⟨[1, 2]⟩ == (Array.range 16).map fun d => ⟨[1, 2, d]⟩

-- The cell should take at most 2 s at `R − 4j`: 128 s at growth 4 needs 3 steps; at least one.
#guard shallowDepth 4 128e9 2e9 100 68 == 88
#guard shallowDepth 4 1e9 2e9 100 68 == 96
#guard shallowDepth 4 1e15 2e9 100 68 == 68
#guard shallowDepth 4 1e15 2e9 60 68 == 60

/-! ### Estimates and the units file -/

#guard (ppsEst 10 #[1, 1] #[2, 2]).val == 20 && (ppsEst 10 #[1, 1] #[2, 2]).var == 0
#guard (ppsEst 10 #[1, 2] #[1, 4]).val == 15 && (ppsEst 10 #[1, 2] #[1, 4]).var == 25
#guard (ppsEst 10 #[] #[]).val == 0

#guard
  let us : Array BenchUnit := #[{ key := "8091", est := 1.5e9, chain := "809 3.00 s, +1 50.0% at 84" },
    { key := "-", est := 2e6, chain := "-" }]
  (parseUnits (unitsText 92 7.25e12 us)).toOption == some (92, 7.25e12, us)
#guard (parseUnits "u2-bench units\nR\t92\n").toOption.isNone
#guard (parseUnits "u2-bench units\nR\t92\ntotal_us\t1\nunit\t0A\t1\tx\n").toOption.isNone
#guard (parseUnits "other\n").toOption.isNone

/-! ### `u2-compare-units` under `default` is `u2-deepen`'s value -/

#guard ((unitVariant 92 "nolow").toOption.map fun c => (c.td, c.low)) == some (92, false)
#guard ((unitVariant 92 "td=0").toOption.map (·.td)) == some 0
#guard (unitVariant 92 "nolo").toOption.isNone

example : (["809", "a09", "c0c1", "b091"].filterMap Cell.ofKey?).map
      (fun c => (c.job (settingsAt 1000 40)).map
        (((unitVariant 40 "default").toOption.getD {}).val 40)) =
    (["809", "a09", "c0c1", "b091"].filterMap Cell.ofKey?).map
      (fun c => (c.job (settingsAt 1000 40)).map (settingsAt 1000 40).jobVal) := by
  native_decide

end Chaitin.U2.BenchTests
