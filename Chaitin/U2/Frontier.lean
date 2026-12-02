module

public import Chaitin.U2.ParRun
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# The frontier of the chunked certificates

The jobs (`Chaitin.U2.Jobs`) that `omega u2-chunks-best` and `omega u2-run` value: `u2ChunkSplits`
splits the text tree uniformly, then refines it where the work is (`refineFrontier`, which splits
the jobs whose `proxyCost`, their cost measured `chunkShift R` text bits short, is a large share of
the total), then uniformly again to `chunkFine` jobs (`refineUniform`). Deterministic: the
frontier is a function of its settings, and so is its cut into a given number of slices (only the
number of slices that `u2-run` picks with `slices = 0` comes from a timed prediction,
`Chaitin.U2.Run.planSlices`). Any splits give sound bounds (`Ω_U2_bounds_jobs`), so nothing here
needs a proof.
-/

@[expose] public section

namespace Chaitin.U2

/-- The text bits that the frontier of the chunked certificates drops from a job to measure its
cost cheaply: the cost then is about a percent of the job's. -/
def chunkShift (R : Nat) : Nat := min 20 R

/-- The cost of a job measured `shift` text bits short: the nodes its value visits. Deterministic,
so the frontier and its cut into a given number of slices are too. -/
def proxyCost (fuel E Ed shift : Nat) (j : Job) : Nat :=
  let x := u2JobVal fuel E Ed (freshJob (j.dropBits shift))
  x.tnodes + x.dnodes

/-- The frontier at depth `depth`: split uniformly until there are at least 256 jobs, then
measure every new job (`measure` gives a cost and a payload per job, or `none` when it was cut
short) and split the jobs that cost more than `1 / (4 · share)` of the total, while `more round`
holds. A round that is cut short is dropped, so the result is `none` only when the first one is.
-/
def refineFrontier {m : Type → Type} [Monad m] {α : Type} [Inhabited α] (depth share : Nat)
    (measure : Array Job → m (Option (Array (Nat × α)))) (more : Nat → m Bool)
    (report : Nat → Nat → Nat → m Unit) :
    m (Option (List (List Nat) × Array Job × Array (Nat × α))) := do
  let mut splits : List (List Nat) := []
  let mut split : Std.HashSet (List Nat) := {}
  for _ in [0:12] do
    let jobs := u2Jobs splits depth
    if jobs.length ≥ 256 then break
    let new := (jobs.filter fun j =>
      j.bits ≥ 4 && j.state.finish.isNone && !split.contains j.path).map (·.path)
    splits := splits ++ new
    split := split.insertMany new
  let mut known : Std.HashMap (List Nat) (Nat × α) := {}
  let mut best := none
  let mut round := 0
  repeat
    let jobs := (u2Jobs splits depth).toArray
    let todo := jobs.filter fun j => !known.contains j.path
    let some c ← measure todo | break
    for j in todo, x in c do
      known := known.insert j.path x
    let px := jobs.map fun j => known.getD j.path default
    best := some (splits, jobs, px)
    let total := px.foldl (· + ·.1) 0
    let big := (jobs.zip px).filter fun (j, (x, _)) =>
      4 * share * x > total && j.bits ≥ 4 && j.state.finish.isNone
    report jobs.size total big.size
    round := round + 1
    if big.isEmpty || !(← more round) then break
    splits := splits ++ big.toList.map (·.1.path)
  return best

/-- The jobs that the frontier of the chunked certificates ends with at least, so that `u2-run`
keeps every thread busy to the end. -/
def chunkFine : Nat := 4096

/-- `splits` refined level by level, splitting every unfinished job with at least 8 text bits
left, until there are at least `fine` jobs. Any splits give sound bounds (`Ω_U2_bounds_jobs`);
the tests use `refineUniform R n []`, a uniform frontier of the root. -/
def refineUniform (depth fine : Nat) (splits : List (List Nat)) : List (List Nat) := Id.run do
  let mut splits := splits
  for _ in [0:depth / 4] do
    let jobs := u2Jobs splits depth
    if jobs.length ≥ fine then break
    let more := jobs.filter fun j => j.bits ≥ 8 && j.state.finish.isNone
    if more.isEmpty then break
    splits := splits ++ more.map (·.path)
  return splits

/-- The `refineFrontier` of `u2ChunkSplits`, with every job's `proxyCost` measured in parallel:
its splits, the jobs it measured last and their costs. -/
def u2ChunkFrontier (fuel R t td share : Nat) :
    Option (List (List Nat) × Array Job × Array (Nat × Unit)) :=
  let cost := proxyCost fuel (u2Thresh R t) (u2Thresh R td) (chunkShift R)
  let measure (todo : Array Job) : Id (Option (Array (Nat × Unit))) :=
    some (parMap (fun j => (cost j, ())) todo.toList).toArray
  Id.run (refineFrontier R share measure (fun _ => pure true) fun _ _ _ => pure ())

/-- The splits of a `u2ChunkFrontier`, refined uniformly to `chunkFine` jobs. -/
def u2ChunkSplitsOf (R : Nat) :
    Option (List (List Nat) × Array Job × Array (Nat × Unit)) → List (List Nat)
  | some (splits, _, _) => refineUniform R chunkFine splits
  | none => []

/-- The frontier of the chunked certificates of `u2-chunks-best R t td` (and of `u2-run`) for
`share` slices: `refineFrontier` with every job's `proxyCost` `chunkShift R` bits short, measured
in parallel, then `refineUniform` to `chunkFine` jobs. Any splits give sound bounds
(`Ω_U2_bounds_jobs`). -/
def u2ChunkSplits (fuel R t td share : Nat) : List (List Nat) :=
  u2ChunkSplitsOf R (u2ChunkFrontier fuel R t td share)

end Chaitin.U2
