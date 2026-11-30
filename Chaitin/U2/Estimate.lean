module

/-!
The sampling estimators of `omega u2-estimate-best` (`Chaitin.U2.Cli`) and `omega u2-compare`
(`Chaitin.U2.Compare`): stratified totals with their variances and a seeded shuffle. Untrusted:
nothing here is a proof.
-/

@[expose] public section

namespace Chaitin.U2.Estimate

/-- An estimated total and its variance. -/
structure Est where
  /-- The estimated total. -/
  val : Float
  /-- Its variance. -/
  var : Float
  deriving Inhabited

instance : Add Est := ⟨fun a b => ⟨a.val + b.val, a.var + b.var⟩⟩

instance : Zero Est := ⟨⟨0, 0⟩⟩

/-- The sum of the floats. -/
def sumF (a : Array Float) : Float := a.foldl (· + ·) 0

/-- A stratum's total of `y` from a sample of `n` of its `N` jobs: `R·X + N·mean(y − R·x)` with
`R = Σy/Σx` when `ratio` (else 0) and `X` the stratum's total of `x`, and variance
`N²(1 − n/N)/n · s²(y − R·x)`. An empty sample uses `fallback` as `R` (or as the mean of `y`);
an empty or single sample counts as 100% uncertain. -/
def stratumEst (N : Nat) (X : Float) (ys xs : Array Float) (ratio : Bool) (fallback : Float) :
    Est :=
  let n := ys.size
  if n == 0 then
    let v := if ratio then fallback * X else fallback * N.toFloat
    ⟨v, v * v⟩
  else
    let sx := sumF xs
    let R := if ratio && sx > 0 then sumF ys / sx else 0
    let ds := (ys.zip xs).map fun (y, x) => y - R * x
    let md := sumF ds / n.toFloat
    let v := R * X + N.toFloat * md
    if n ≥ N then ⟨v, 0⟩
    else if n < 2 then ⟨v, v * v⟩
    else
      let s2 := ds.foldl (fun a d => a + (d - md) * (d - md)) 0 / (n - 1).toFloat
      ⟨v, N.toFloat * N.toFloat * (1 - n.toFloat / N.toFloat) * s2 / n.toFloat⟩

/-- A uniformly random permutation of `a` (Fisher–Yates), and the generator after it. -/
def shuffle (a : Array Nat) (g : StdGen) : Array Nat × StdGen := Id.run do
  let mut a := a
  let mut g := g
  for t in [0:a.size] do
    let i := a.size - 1 - t
    if i == 0 then break
    let (j, g') := randNat g 0 i
    a := a.swapIfInBounds i j
    g := g'
  return (a, g)

end Chaitin.U2.Estimate
