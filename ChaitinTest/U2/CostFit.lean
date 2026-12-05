import Chaitin.U2.CostFit

/-!
# Tests of `omega u2-cost-fit`

The fit with weights at least `0` gives back the weights of exact data, puts `0` on a term that
the data do not need and on one that is `0` on every row, and `R²` is `1` on an exact fit. A
`cell` line of `u2-deepen` gives the fit's terms: `1` and the counts of each kind.
-/

namespace Chaitin.U2.CostFitTests

open Chaitin.U2.CostFit Chaitin.U2.LeafSample Chaitin.U2.Sched

/-- Rows of three terms, the last `0` everywhere. -/
def xs : Array (Array Float) :=
  (Array.range 20).map fun i => #[1, i.toFloat, (i * i % 7).toFloat, 0]

/-- `5 + 3 · x₁ + 0.5 · x₂`. -/
def ys : Array Float := xs.map fun (x : Array Float) => x[1]! * (3 : Float) + x[2]! * (0.5 : Float) + (5 : Float)

def close (a b : Array Float) : Bool := a.size == b.size && (a.zip b).all fun (x, y) => (x - y).abs < 1e-6

#guard close (fitNonneg xs ys (ys.map fun _ => 1) 4) #[5, 3, 0.5, 0]
#guard close (fitNonneg xs ys (ys.map fun y => 1 / (y * y)) 4) #[5, 3, 0.5, 0]
#guard (rSquared ys (xs.map (predict #[5, 3, 0.5, 0])) - 1).abs < 1e-9

/- Data that a negative weight would fit best get `0` for it, and the rest fit without it. -/
def ys' : Array Float := xs.map fun (x : Array Float) => x[1]! * (3 : Float) - x[2]! * (0.5 : Float) + (2 : Float)
#guard
  let w := fitNonneg xs ys' (ys'.map fun _ => 1) 4
  w.all (· ≥ 0) && w[2]! == 0 && w[3]! == 0 && (w[1]! - 3).abs < 0.5

/- The solver: `2x + y = 5, x − y = 1`. -/
#guard close (solve #[#[2, 1], #[1, -1]] #[5, 1]) #[2, 1]

#guard quantile #[1, 2, 3, 4, 5] 0.5 == 3 && quantile #[1, 2, 3, 4, 5] 1 == 5 &&
  quantile #[1, 2, 3, 4, 5] 0 == 1

/- The terms of a `cell` line. -/
def c : CellCost :=
  { key := "1", R := 60, est := 0, ns := 9, worker := 0, start := 0,
    totals := #[1, 2, 3, 4, 5, 6, 7, 8, 9], children := [] }

#guard termsOf c == #[1, 1, 2, 3, 4, 5, 6, 7, 8, 9] && (termsOf c).size == termNames.size

end Chaitin.U2.CostFitTests
