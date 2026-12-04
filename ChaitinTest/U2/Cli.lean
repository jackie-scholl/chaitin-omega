import Chaitin.U2.Cli
import Chaitin.U2.Compare
import Chaitin.U2.BestSound
import ChaitinTest.Chunks.B32T32D0.Total
import Certificates.Run40

/-!
Tests of `omega`'s argument parser and of the certificate text of `u2-chunks-best`: the parsers
read back what the templates write, and the test certificate `ChaitinTest.Chunks.B32T32D0`
(written by `omega u2-chunks-best 32 --slices 3 --module ChaitinTest.Chunks`, built by
`ChaitinTest`) is what `ChunkGen`'s templates write, with the bounds of `omega u2-run 32`. Also the
bounds that `omega u2-run 40` prints (`Ω_U2_bounds_run_40`, in `Certificates/Run40.lean`), and runs
of `u2-run` with its cache.
-/

open scoped ENNReal

namespace Chaitin.U2.CliTests

open Chaitin.Cli Chaitin.U2.ChunkGen Chaitin.U2.Cli Chaitin.U2.Run

/-! ### Arguments -/

def cmd (name : String) : Command :=
  (commands.find? (·.names.contains name)).getD
    { names := [], params := [], help := "", run := fun _ => pure 1 }

def parsed (name : String) (args : List String) : Option (List String) :=
  (parseArgs (cmd name) args).toOption.map (·.vals.toList)

#guard parsed "u2-run" ["76"] ==
  some ["76", "76", "0", "1000", "0", ".lake/omega-cache", "none"]
#guard parsed "u2-run" ["76", "70", "4"] ==
  some ["76", "70", "4", "1000", "0", ".lake/omega-cache", "none"]
#guard parsed "u2-run" ["76", "--cache", "d"] == some ["76", "76", "0", "1000", "0", "d", "none"]
#guard parsed "u2-run" ["--cache=d=e", "76", "70"] ==
  some ["76", "70", "0", "1000", "0", "d=e", "none"]
#guard parsed "u2-run" ["76", "--seconds", "60"] ==
  some ["76", "76", "0", "1000", "0", ".lake/omega-cache", "60"]
#guard parsed "u2-run" ["76", "--cache"] == none
#guard parsed "u2-run" ["76", "--threads", "4"] == none
#guard parsed "u2-run" ["76x"] == none
#guard parsed "u2-run" [] == none
#guard parsed "u2-run" ["76", "--slices", "3"] ==
  some ["76", "76", "0", "1000", "3", ".lake/omega-cache", "none"]
#guard parsed "u2-run" ["76", "--slices", "x"] == none
-- The old positional `slices` is an error, not a silent change.
#guard parsed "u2-run" ["32", "32", "0", "1000", "3"] == none
#guard parsed "u2-run" ["1", "2", "3", "4", "5", "6"] == none
#guard parsed "u2-best" ["48"] == some ["48", "48", "0", "1000"]
#guard parsed "u2-chunks-best" ["32"] ==
  some ["32", "32", "0", "1000", "0", ".lake/omega-cache", ".", "Certificates.Chunks"]
#guard parsed "u2-chunks-best" ["32", "--slices", "3", "--module", "ChaitinTest.Chunks"] ==
  some ["32", "32", "0", "1000", "3", ".lake/omega-cache", ".", "ChaitinTest.Chunks"]
-- The old form `R t td root slices fuel module` is an error.
#guard parsed "u2-chunks-best" ["32", "32", "0", "."] == none
#guard parsed "u2-chunks-best" ["32", "32", "0", ".", "3", "1000", "ChaitinTest.Chunks"] == none
#guard parsed "u2-chunks-best" [] == none
#guard parsed "u2-table" [] == some ["50", "10000"]
#guard parsed "u2-cache-gc" [] == some [".lake/omega-cache", "no"]
#guard parsed "u2-cache-gc" ["--delete=yes", "--cache", "d"] == some ["d", "yes"]
#guard parsed "u2-cache-gc" ["d"] == none

/-! ### Certificate text -/

#guard numsOf "a12 b3,4" == [12, 3, 4]
#guard numsOf "" == []

def mode : ChunkCert := ⟨"ChaitinTest.Chunks", 1000, 32, 32, 0, 3⟩

#guard parseJobs mode (jobsFile mode [[], [3, 12]] #[(0, 5), (5, 7)]) ==
  some ([[], [3, 12]], #[(0, 5), (5, 7)])
#guard parseJobs mode (jobsFile mode [] #[(0, 1)]) == some ([], #[(0, 1)])
-- Other settings do not resume.
#guard parseJobs { mode with slices := 4 }
  (jobsFile mode [[]] #[(0, 1)]) == none

-- Every generated line fits in 100 columns.
#guard ((sliceFile mode "C000" 0 3 1000000 2000000).splitOn "\n").all (·.length ≤ 100)
#guard ((topFile mode (sliceNames 300) 300).splitOn "\n").all (·.length ≤ 100)
#guard ((jobsFile mode ((List.range 200).map fun i => [i % 16, 15, 15, 15, 15, 15])
  ((Array.range 300).map fun i => (1000 * i, 1000))).splitOn "\n").all (·.length ≤ 100)

-- The test certificate is what the templates write from its frontier and cuts.
open Lean Elab Command in
run_cmd do
  let root ← repoRoot (← getFileName)
  let rd (p : System.FilePath) : CommandElabM String := IO.FS.readFile (root / p)
  let some (splits, cuts) := parseJobs mode (← rd (mode.dir / "Jobs.lean"))
    | throwError "cannot read the frontier of {mode.full}"
  for (p, s) in certFiles mode splits cuts do
    unless (← rd p) == s do
      throwError "{p} differs from what \
        `omega u2-chunks-best 32 --slices 3 --module ChaitinTest.Chunks` writes"

-- Its frontier is `u2ChunkSplits` for the share 3.
#guard ChaitinTest.Chunks.B32T32D0.splits == u2ChunkSplits 1000 32 32 0 3

-- Its bounds are those that `omega u2-best 32` and `omega u2-run 32` print.
example : (269526896 : ℝ≥0∞) / 2 ^ 32 ≤ Ω_U2 ∧ Ω_U2 ≤ 269526898 / 2 ^ 32 :=
  ChaitinTest.Chunks.Ω_U2_bounds_B32T32D0

/-! ### `u2-compare` -/

section Compare

open Chaitin.U2.Compare

def cfg (s : String) : Option Compare.Variant := (parseVariant s).toOption

#guard (cfg "default").isSome
#guard ((cfg "nolow").map (·.low)) == some false
#guard ((cfg "notext,tcap=4").map fun c => (c.text, c.tcap)) == some (false, 4)
#guard ((cfg "dbbudget=500,nodata").map fun c => (c.db.budget, c.data)) == some (500, false)
#guard ((cfg "t=70").map (·.t)) == some (some 70)
#guard ((cfg "default").map fun c => (c.eq.depth, c.eq.min)) == some (4, 3)
#guard ((cfg "eqlook=2,eqmin=5").map fun c => (c.eq.depth, c.eq.min)) == some (2, 5)
#guard ((cfg "noeq").map (·.eq.depth)) == some 0
#guard ((cfg "default").map fun c => (c.potLook, c.sure, c.sgate)) == some (3, some 0, 32)
#guard ((cfg "noeqclose").map (·.potLook)) == some 0
#guard ((cfg "nosure").map fun c => (c.potLook, c.sure)) == some (3, none)
#guard ((cfg "noeqclose,nosure").map fun c => (c.potLook, c.sure)) == some (0, none)
#guard ((cfg "eqclose=4").map (·.potLook)) == some 4
#guard (cfg "eqmode=1").isNone
#guard (cfg "nolo").isNone
#guard (cfg "dcap=x").isNone
#guard (cfg "dcap=1=2").isNone
#guard allocate #[100, 100, 100, 100] 40 == #[10, 10, 10, 10]
#guard allocate #[1, 3, 100, 100] 40 == #[1, 3, 18, 18]
#guard allocate #[1, 2, 3] 40 == #[1, 2, 3]
#guard allocate #[50, 50, 50] 3 == #[2, 2, 2]

-- `default` is the job value of the certificates.
example : (u2Jobs (refineUniform 36 100 []) 36).map (({} : Compare.Variant).val 36) =
    (u2Jobs (refineUniform 36 100 []) 36).map
      (u2JobVal 1000 (u2Thresh 36 36) (u2Thresh 36 0)) := by
  native_decide

example : (u2Jobs (refineUniform 40 300 []) 40).map (({} : Compare.Variant).val 40) =
    (u2Jobs (refineUniform 40 300 []) 40).map
      (u2JobVal 1000 (u2Thresh 40 40) (u2Thresh 40 0)) := by
  native_decide

-- `noeqclose,nosure` is the job value with the potential `u2Pot` and the charger `u2Charger`.
example : (u2Jobs (refineUniform 36 100 []) 36).map
      (((parseVariant "noeqclose,nosure").toOption.getD {}).val 36) =
    (u2Jobs (refineUniform 36 100 []) 36).map
      (jobValS { u2Parts 36 with pot := u2Pot, ch := u2Charger } slTable dbDefault eqDefault 1000
        (u2Thresh 36 36) (u2Thresh 36 0)) := by
  native_decide

-- The lower bound inside `=` only raises `lo`: `noeq` has the same `hi`.
example : let a := ((u2Jobs (refineUniform 40 300 []) 40).map
      ((({ eq := { eqDefault with depth := 0 } } : Compare.Variant).val 40))).sum
    let b := ((u2Jobs (refineUniform 40 300 []) 40).map
      (u2JobVal 1000 (u2Thresh 40 40) (u2Thresh 40 0))).sum
    ((a.lo potD, a.hi potD), (b.lo potD, b.hi potD)) =
      ((68998885614, 68998885630), (68998885625, 68998885630)) := by
  native_decide

-- The knobs `t`, `td` and `fuel` reach the job value as its arguments.
example : (u2Jobs (refineUniform 36 100 []) 36).map
      (({ t := some 30, td := 34, fuel := 500 } : Compare.Variant).val 36) =
    (u2Jobs (refineUniform 36 100 []) 36).map
      (u2JobVal 500 (u2Thresh 36 30) (u2Thresh 36 34)) := by
  native_decide
end Compare

/-! ### `u2-run` -/

-- The bounds that `omega u2-run 40` prints, proved on its call in `Certificates/Run40.lean`.
example : (68998885624 : ℝ≥0∞) / 2 ^ 40 ≤ Ω_U2 ∧ Ω_U2 ≤ 68998885642 / 2 ^ 40 :=
  Ω_U2_bounds_run_40

/- The cache's key covers the sources of `Chaitin.U2.Run` and of every module it imports, and no
others: an edit to `Study`, `Compare`, `Gap` or the command tables keeps the cache. It is stable:
the same sources give the same key, and a change to any of them changes it. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let imps (m : Name) : List Name := match env.getModuleIdx? m with
    | some i => (env.header.moduleData[i.toNat]!.imports.map (·.module)).toList
    | none => []
  let mut todo := [`Chaitin.U2.Run]
  let mut mods : List Name := []
  for _ in [0:10000] do
    let m :: rest := todo | break
    todo := rest
    unless mods.contains m do
      mods := m :: mods
      todo := imps m ++ todo
  let ours := (mods.filter (·.getRoot == `Chaitin)).map toString
  unless ours.length == codeModules.length && ours.all codeModules.contains do
    throwError "the key covers {codeModules}, not the modules of Chaitin.U2.Run, {ours}"
  for m in ["Chaitin.U2.Run", "Chaitin.U2.ParRun", "Chaitin.U2.Frontier", "Chaitin.U2.Best",
      "Chaitin.U2.Machine", "Chaitin.U2.ChunkGen", "Chaitin.Cli"] do
    unless codeModules.contains m do throwError "the key does not cover {m}"
  for m in ["Chaitin.U2.Study", "Chaitin.U2.Compare", "Chaitin.U2.Gap", "Chaitin.U2.Cli",
      "Chaitin.U2.Estimate", "Chaitin.U2.Commands"] do
    if codeModules.contains m then throwError "the key covers {m}"
  let root ← repoRoot (← getFileName)
  let srcs ← codeModules.mapM fun m => do
    return (m, ← IO.FS.readFile ((root / System.mkFilePath (m.splitOn ".")).addExtension "lean"))
  unless codeKeyOf srcs == codeKey do throwError "the same sources give another key"
  unless codeKey.startsWith s!"lean-{Lean.versionString}-" do throwError "the key is {codeKey}"
  for (m, _) in srcs do
    let edited := srcs.map fun (n, s) => (n, if n == m then s ++ "\n" else s)
    if codeKeyOf edited == codeKey then throwError "an edit to {m} keeps the key"

/-! A cache file is whole only with its check line: one cut short or changed is damaged. -/

#guard parseKeyed "k" (keyedText "k" "1 2\n") matches .ok "1 2\n"
#guard parseKeyed "k" (keyedText "j" "1 2\n") matches .other
#guard parseKeyed "k" ((keyedText "k" "1 2\n").replace "1 2" "1 3") matches .damaged
#guard parseKeyed "k" ((keyedText "k" "1\n2\n").replace "2\n" "") matches .damaged
#guard parseKeyed "k" "k\n1 2\n" matches .damaged
#guard natsOf "1 22 3" == some [1, 22, 3] && natsOf "1 x2" == none && natsOf "1  2" == none

/- With a cache, `u2-run 32 --slices 3` has the plan of the test certificate, whose value is
`u2RunSliced` with no cached slice, and a rerun with every slice in the cache, or with one missing
(an interrupted run), gives the same tally, whose weights are `u2JobsFrom … 0` and whose bounds are
the certificate's. A run with a spent budget computes one slice and stops, and the rerun finishes.
The plan is kept in the cache, and read back the same. A slice file whose value was changed, a plan
cut short, and a plan whose frontier, costs or cut do not fit are each treated as missing and
computed again. A slice or plan that another run claimed is awaited, and a stale claim is taken
over. -/
open Lean Elab Command in
run_cmd do
  let root ← repoRoot (← getFileName)
  let some (splits, cuts) := parseJobs mode (← IO.FS.readFile (root / mode.dir / "Jobs.lean"))
    | throwError "cannot read the frontier of {mode.full}"
  let dir ← IO.FS.createTempDir
  try
    let c ← openCache dir.toString "test"
    let m : ChunkCert := { mode with pkg := "" }
    let (some p, false) ← obtainPlan m c false | throwError "no plan"
    unless p.splits == splits && p.cuts == cuts && p.share == 3 do
      throwError "the plan of u2-run differs from the frontier and cuts of {mode.full}"
    let (some q, true) ← obtainPlan m c false | throwError "the plan is not in the cache"
    unless q.splits == p.splits && q.cuts == p.cuts && q.share == p.share && q.costs == p.costs do
      throwError "the plan from the cache differs"
    let k := RunCall.of m p
    unless k.text == "u2JobsFrom 1000 (u2Thresh 32 32) (u2Thresh 32 0) 32 \
        (u2ChunkSplits 1000 32 32 0 3) 0" do
      throwError "u2-run 32 prints the call {k.text}"
    let (.done x, 0, 3) ← runSlices k c false | throwError "a slice came from an empty cache"
    unless some x == u2RunSliced 1000 (u2Thresh 32 32) (u2Thresh 32 0) 32 splits cuts.toList
          (fun _ _ => none) &&
        x.weights == u2JobsFrom 1000 (u2Thresh 32 32) (u2Thresh 32 0) 32 splits 0 &&
        (x.lo potD, x.hi potD) == (269526896, 269526898) do
      throwError "u2-run 32 gives {repr x}"
    let (.done y, 3, 0) ← runSlices k c false | throwError "not every slice came from the cache"
    let some c := c | throwError "no cache"
    let njobs := (u2Jobs splits 32).length
    let rm (i : Nat) :=
      IO.FS.removeFile (slicePath c 32 (sliceKey m splits njobs cuts[i]!.1 cuts[i]!.2))
    rm 1
    let (.done z, 2, 1) ← runSlices k c false | throwError "not two slices from the cache"
    rm 0
    rm 2
    let (.stopped 2 3, 1, 1) ← runSlices k c false (some 0)
      | throwError "the budget did not stop the run"
    let (.done w, 2, 1) ← runSlices k c false (some 0) | throwError "the rerun did not finish"
    -- With every slice missing, a spent budget still computes one, and the rerun the other two.
    for i in [0:3] do rm i
    let (.stopped 1 3, 0, 1) ← runSlices k c false (some 0)
      | throwError "the budget did not stop the run"
    let (.done v, 1, 2) ← runSlices k c false | throwError "the rerun did not finish"
    unless v == x do throwError "the budgeted runs give {repr v}"
    unless y == x && z == x && w == x do
      throwError "the cached runs give {repr y}, {repr z}, {repr w}"
    -- A slice file with 1000 added to its `halt` is damaged: the slice is computed again.
    let p1 := slicePath c 32 (sliceKey m splits njobs cuts[1]!.1 cuts[1]!.2)
    let t1 ← IO.FS.readFile p1
    let some (v :: _) := (t1.splitOn "\n").tail? | throwError "no value line in {p1}"
    let some (h :: r) := natsOf v | throwError "no tally in {p1}"
    IO.FS.writeFile p1 (t1.replace v (" ".intercalate (((h + 1000) :: r).map toString)))
    let (.done z, 2, 1) ← runSlices k c false | throwError "the changed slice was used"
    unless z == x && (← IO.FS.readFile p1) == t1 do throwError "the changed slice gives {repr z}"
    -- A slice that cannot be stored (its file is a directory) fails the run, but only after the
    -- slices running with it are done and stored.
    for i in [0:3] do rm i
    IO.FS.createDirAll (p1 / "x")
    unless (← (runSlices k c false).toBaseIO) matches .error _ do
      throwError "a slice that was not stored did not fail the run"
    IO.FS.removeDirAll p1
    let (.done z, 2, 1) ← runSlices k c false | throwError "the slices done were not stored"
    unless z == x do throwError "the run after a failed store gives {repr z}"
    -- The runs leave no claim behind.
    let claims := (← c.dir.readDir).filter (·.fileName.endsWith ".claim")
    unless claims.isEmpty do throwError "claims left: {claims.map (·.fileName)}"
    -- A slice claimed by another run is skipped, and its value taken from the cache once that
    -- run stores it: here a changed value, which shows that it was not computed here. The claims
    -- of this run beat every 10 ms meanwhile.
    let key (i : Nat) := sliceKey m splits njobs cuts[i]!.1 cuts[i]!.2
    let fast : Claims := { pollMs := 10, beatMs := 10, staleMs := 60000 }
    let some v1 ← readSlice c 32 (key 1) | throwError "slice 1 is not in the cache"
    for i in [0:3] do rm i
    let q1 := claimPath (slicePath c 32 (key 1))
    unless ← tryClaim q1 do throwError "cannot claim {q1}"
    let other ← IO.asTask do
      for _ in [0:20000] do
        if (← (slicePath c 32 (key 0)).pathExists) && (← (slicePath c 32 (key 2)).pathExists) then
          writeSlice c 32 (key 1) { v1 with halt := v1.halt + 1000 }
          release q1
          return
        IO.sleep 1
    let (.done y1, 1, 2) ← runSlices k c false none fast
      | throwError "the claimed slice was not taken from the cache"
    discard <| IO.wait other
    unless y1 == { x with halt := x.halt + 1000 } do throwError "the awaited run gives {repr y1}"
    -- A claim that does not change for `staleMs` is taken over: the slice is computed here.
    rm 1
    unless ← tryClaim q1 do throwError "cannot claim {q1}"
    let (.done y2, 2, 1) ← runSlices k c false none { fast with staleMs := 0 }
      | throwError "the stale claim was not taken over"
    unless y2 == x && !(← q1.pathExists) do throwError "the run after the takeover gives {repr y2}"
    -- A claim's beat rewrites it.
    let qb := c.dir / "beat.claim"
    let b ← startBeat qb fast
    IO.sleep 200
    b.finish
    let some sb ← claimOf qb | throwError "the beat did not write {qb}"
    if sb == (← claimText 0) then throwError "the beat did not change {qb}"
    release qb
    -- A plan cut short (a split line dropped, with or without a new check line), or with a cut
    -- past the last job, is computed again.
    let pp := planPath c m
    let plan ← IO.FS.readFile pp
    let ls := plan.splitOn "\n"
    let some sl := ls.find? (·.startsWith "split ") | throwError "no split line in {pp}"
    let cut := ls.filter (· != sl)
    let body (l : List String) := String.join ((l.drop 1).dropLast.dropLast.map (· ++ "\n"))
    let past := cuts.toList.dropLast ++ [(cuts.back!.1, cuts.back!.2 + 5)]
    let cuts' := s!"cuts {" ".intercalate ((past.flatMap fun (a, n) => [a, n]).map toString)}"
    for bad in ["\n".intercalate cut, keyedText (planKey m) (body cut),
        keyedText (planKey m) (body (ls.map fun l => if l.startsWith "cuts " then cuts' else l))] do
      IO.FS.writeFile pp bad
      let (some q, false) ← obtainPlan m c false | throwError "the bad plan was used"
      unless q.splits == p.splits && q.cuts == p.cuts && (← IO.FS.readFile pp) == plan do
        throwError "the plan computed again differs"
    let m0 := { m with slices := 0 }
    let (some p0, false) ← obtainPlan m0 c false | throwError "no plan"
    let (some p1, true) ← obtainPlan m0 c false | throwError "the plan is not in the cache"
    unless p0.splits == p1.splits && p0.cuts == p1.cuts && p0.share == p1.share do
      throwError "the plan from the cache differs"
    -- With `slices = 0`, the frontier does not depend on the timing: the share is always 32.
    unless p0.share == 32 && p0.splits == u2ChunkSplits 1000 32 32 0 32 do
      throwError "the plan for slices = 0 has the share {p0.share}"
    -- A plan claimed by another run is awaited until that run stores it, and a stale claim on a
    -- plan is taken over.
    let pq := claimPath pp
    IO.FS.removeFile pp
    unless ← tryClaim pq do throwError "cannot claim {pq}"
    let other ← IO.asTask do
      IO.sleep 100
      writeKeyed pp (planKey m) (planText p)
      release pq
    let (some q, true) ← obtainPlan m c false fast | throwError "the claimed plan was not awaited"
    discard <| IO.wait other
    IO.FS.removeFile pp
    unless ← tryClaim pq do throwError "cannot claim {pq}"
    let (some q', false) ← obtainPlan m c false { fast with staleMs := 0 }
      | throwError "the stale plan claim was not taken over"
    unless q.cuts == p.cuts && q'.cuts == p.cuts && !(← pq.pathExists) &&
        (← IO.FS.readFile pp) == plan do
      throwError "the plans after a claim differ"
  finally
    IO.FS.removeDirAll dir

/-- The run's sum of slice values, each its `u2SliceValue`, is the call of `Ω_U2_bounds_sliced`. -/
example (fuel E Ed R : Nat) (splits : List (List Nat)) (cuts : List (Nat × Nat)) :
    u2RunSlicedOf (u2Jobs splits R) cuts
        (cuts.map fun c => u2SliceValue fuel E Ed R splits c.1 c.2) =
      u2RunSliced fuel E Ed R splits cuts (fun _ _ => none) :=
  u2RunSlicedOf_computed (by simp) (by simp)

/-- A slice value given by the cache takes the place of its `u2SliceValue`. -/
example (fuel E Ed R : Nat) (splits : List (List Nat)) (y : Tally) :
    u2RunSlicedOf (u2Jobs splits R) [(0, 2), (2, 3)] [y, u2SliceValue fuel E Ed R splits 2 3] =
      u2RunSliced fuel E Ed R splits [(0, 2), (2, 3)]
        (fun a _ => if a = 0 then some y else none) :=
  u2RunSlicedOf_eq rfl fun i _ hc => by
    match i, hc with
    | 0, _ | 1, _ => rfl

/- The exit codes of `omega`: 2 for bad arguments, 3 for `u2-run` stopped by its budget, which a
rerun finishes with 0. -/
open Lean Elab Command in
run_cmd do
  let dir ← IO.FS.createTempDir
  try
    let run (args : List String) : IO UInt32 := dispatch "omega" commands args
    let args := ["u2-run", "32", "32", "0", "1000", "--slices", "3", s!"--cache={dir}"]
    unless (← run ["u2-run"]) == 2 && (← run ["u2-run", "32", "--seconds"]) == 2 &&
        (← run ["u2-run", "32", "32", "0", "1000", "3"]) == 2 do
      throwError "bad arguments do not exit with 2"
    unless (← run (args ++ ["--seconds=0"])) == 3 do
      throwError "u2-run stopped by its budget does not exit with 3"
    unless (← run (args ++ ["--seconds=1000"])) == 0 do throwError "the rerun does not exit with 0"
  finally
    IO.FS.removeDirAll dir

/- `u2-cache-gc` keeps this code's files and removes the directories of other code, except one in
use (with a young claim), and in this code's directory the temporary and claim files left over;
without `--delete yes` it removes nothing. -/
open Lean Elab Command in
run_cmd do
  let dir ← IO.FS.createTempDir
  try
    let mine := dir / codeKey
    for d in ["lean-old", "lean-busy", "keep", codeKey] do IO.FS.createDirAll (dir / d)
    for f in ["lean-old/slice-R1-0.txt", "lean-busy/plan.txt", "lean-busy/slice-R1-0.claim",
        "keep/x.txt", s!"{codeKey}/slice-R1-0.txt", s!"{codeKey}/slice-R1-1.claim",
        s!"{codeKey}/slice-R1-0.txt.1-2.tmp"] do
      IO.FS.writeFile (dir / f) ""
    let gc ← gcCache dir codeKey 1000 false
    unless gc.remove.map (·.1) == #[dir / "lean-old"] && gc.busy == #[dir / "lean-busy"] do
      throwError "u2-cache-gc would remove {gc.remove.map (·.1)}, keeping {gc.busy}"
    let gc ← gcCache dir codeKey 0 false
    let names := (gc.remove.map (·.1.toString)).qsort (· < ·)
    let want := #[dir / "lean-busy", dir / "lean-old", mine / "slice-R1-0.txt.1-2.tmp",
      mine / "slice-R1-1.claim"].map toString
    unless names == want.qsort (· < ·) do throwError "u2-cache-gc with no age would remove {names}"
    unless (← (dir / "lean-old").pathExists) && (← (mine / "slice-R1-1.claim").pathExists) do
      throwError "the dry run removed files"
    unless (← dispatch "omega" commands ["u2-cache-gc", s!"--cache={dir}", "--delete=yes"]) == 0 do
      throwError "u2-cache-gc --delete=yes failed"
    let left := ((← dir.readDir).map (·.fileName)).qsort (· < ·)
    unless left == #[codeKey, "keep", "lean-busy"].qsort (· < ·) &&
        (← (mine / "slice-R1-0.txt").pathExists) && (← (mine / "slice-R1-1.claim").pathExists) do
      throwError "u2-cache-gc --delete=yes left {left}"
    unless (← dispatch "omega" commands ["u2-cache-gc", s!"--cache={dir}", "--delete=y"]) == 2 do
      throwError "u2-cache-gc --delete=y does not exit with 2"
  finally
    IO.FS.removeDirAll dir

/-- Without the bound inside `=`, any splits give the bounds of the unsplit explorer: the frontier
drops the children on which the text check holds, as the explorer does. -/
example :
    let off : EqLook := { eqDefault with depth := 0 }
    let t := ((u2Jobs (refineUniform 40 300 []) 40).map
      (jobValS (u2Parts 40) slTable (dbAt 40) off 1000 (u2Thresh 40 40) (u2Thresh 40 0))).sum
    let u := exploreTextS (u2Parts 40) 1000 slTable (dbAt 40) off (u2Thresh 40 40)
      (u2Thresh 40 0) 40 ([], qOf (dbAt 40) []) (xOf true (dbAt 40) [])
      (Thunk.mk fun _ => eqGraph (dbAt 40) []) PState.init
    (t.lo potD, t.hi potD) = (u.lo potD, u.hi potD) := by
  native_decide

/-- With it, they give the same `hi` and may change `lo`: a split leaf inside `=` gets the bounds
of its children, which look one symbol further. -/
example :
    let t := u2JobsFrom 1000 (u2Thresh 40 40) (u2Thresh 40 0) 40 (refineUniform 40 300 []) 0
    ((t.lo potD, t.hi potD), u2Bounds 1000 40 (u2Thresh 40 40) (u2Thresh 40 0)) =
      ((68998885625, 68998885630), (68998885623, 68998885630)) := by
  native_decide

end Chaitin.U2.CliTests
