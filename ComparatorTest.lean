import Lean.Elab.Command

/-!
# Tests of the comparator

`lake build ComparatorTest` runs `lake comparator` on exports of the challenge and the project,
and on deliberately wrong challenges and solutions (`ComparatorCases/`), which it must reject.
Lake builds the modules first (`needs` in `lakefile.toml`); this module exports them with the
toolchain's `leanexport` and passes the exports to `lake comparator` (`--challenge-from-export`,
`--solution-from-export`), which then builds nothing. The sandbox is off
(`--inadvisably-no-sandbox`): it is the project itself that is checked here, already built. Each
case prints the comparator's exit code and its verdict, pinned below.
-/

open Lean Elab Command System

namespace ComparatorTest

/-- The constants that `lake comparator` exports besides the theorems, axioms and definitions of
its configuration: Lean's core definitions that the kernel knows (`primitiveTargets` and
`builtinTargets` of `Lake.Check`), which it compares between the two exports. -/
def builtins : List String :=
  ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow",
    "Nat.gcd", "Nat.div", "Nat.mod", "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor",
    "Nat.shiftLeft", "Nat.shiftRight", "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat",
    "String", "String.mk", "Char", "optParam", "autoParam", "semiOutParam", "outParam"]

/-- The root of the project: the directory of this file. -/
def root : CommandElabM FilePath := do
  let some d := (FilePath.mk (← getFileName)).parent | throwError "no directory"
  IO.FS.realPath d

/-- Runs a tool of the toolchain (`lake`, `leanexport`), next to the running `lean`, in `cwd`. -/
def tool (cwd : FilePath) (name : String) (args : Array String) : IO IO.Process.Output := do
  IO.Process.output { cmd := ((← IO.appDir) / name).toString, args, cwd }

/-- The names a configuration makes the comparator look up in both exports. -/
def names (cfg : Json) : Except String (List String) := do
  let field (k : String) : Except String (List String) :=
    match cfg.getObjVal? k with
    | .ok v => do (← v.getArr?).toList.mapM (·.getStr?)
    | .error _ => pure []
  return builtins ++ (← field "theorem_names") ++ (← field "permitted_axioms") ++
    (← field "definition_names")

/-- Exports `mod` with `names` and everything they use to `file`. -/
def exportTo (cwd : FilePath) (mod : String) (names : List String) (file : FilePath) : IO Unit := do
  let out ← tool cwd "leanexport" (#[mod, "--"] ++ names.toArray)
  unless out.exitCode == 0 do throw <| .userError s!"leanexport {mod} failed:\n{out.stderr}"
  IO.FS.writeFile file out.stdout

/-- Runs the comparator on the configuration `cfg`, named `case`, and logs its exit code and its
verdict: its first error, or else the last line it prints. -/
def check (case : String) (cfg : Json) : CommandElabM Unit := do
  let r ← root
  let d := r / ".lake" / "comparator-test"
  IO.FS.createDirAll d
  let cfgFile := d / s!"{case}.json"
  IO.FS.writeFile cfgFile cfg.pretty
  let ns ← IO.ofExcept (names cfg)
  let mod (k : String) : IO String := IO.ofExcept (cfg.getObjValAs? String k)
  exportTo r (← mod "challenge_module") ns (d / s!"{case}.challenge.ndjson")
  exportTo r (← mod "solution_module") ns (d / s!"{case}.solution.ndjson")
  let out ← tool r "lake" #["comparator", "--inadvisably-no-sandbox", "--config", cfgFile.toString,
    "--challenge-from-export", (d / s!"{case}.challenge.ndjson").toString,
    "--solution-from-export", (d / s!"{case}.solution.ndjson").toString]
  let errors := out.stderr.splitOn "\n" |>.filter (·.startsWith "error:")
  let verdict := errors.headD ((out.stdout.splitOn "\n").filter (· ≠ "") |>.getLastD "")
  logInfo m!"{case}: exit {out.exitCode}: {verdict}"

/-- A configuration that checks `Ω_U2_bounds_56` alone. -/
def bounds56 (challenge solution : String) (axioms : List String) : Json :=
  Json.mkObj [("challenge_module", Json.str challenge), ("solution_module", Json.str solution),
    ("theorem_names", Json.arr #[Json.str "Chaitin.U2.Ω_U2_bounds_56"]),
    ("permitted_axioms", Json.arr ((["propext", "Quot.sound", "Classical.choice"] ++ axioms).map
      Json.str).toArray)]

end ComparatorTest

open ComparatorTest

-- The project proves the challenge: `comparator.json` as it is.
/-- info: project: exit 0: Your solution is okay! -/
#guard_msgs in
#eval show CommandElabM Unit from do
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile ((← root) / "comparator.json")))
  check "project" cfg

-- A different bound is a different statement.
/--
info: wrong-bound: exit 1: error: Challenge and solution theorem statement do not match: 'Chaitin.U2.Ω_U2_bounds_56'
-/
#guard_msgs in
#eval show CommandElabM Unit from check "wrong-bound" (bounds56 "ComparatorCases.WrongBound" "Certificates.Examples" [])

-- The same statement about a different `Ω_U2` is rejected for the definition.
/--
info: wrong-omega: exit 1: error: Const does not match between challenge and target 'Chaitin.U2.Ω_U2'
-/
#guard_msgs in
#eval show CommandElabM Unit from check "wrong-omega" (bounds56 "ComparatorCases.WrongOmega" "Certificates.Examples" [])

-- An axiom with the name of the permitted `native_decide` axiom but another statement.
/--
info: forged: exit 1: error: Challenge and solution theorem statement do not match: 'Chaitin.U2.Ω_U2_bounds_56._native.native_decide.ax_1_1'
-/
#guard_msgs in
#eval show CommandElabM Unit from check "forged" (bounds56 "Challenge" "ComparatorCases.Forged"
  ["Chaitin.U2.Ω_U2_bounds_56._native.native_decide.ax_1_1"])

-- An axiom that is not permitted.
/-- info: unlisted: exit 1: error: Illegal axiom detected: 'Chaitin.U2.Ω_U2_bounds_56_by_fiat' -/
#guard_msgs in
#eval show CommandElabM Unit from check "unlisted" (bounds56 "Challenge" "ComparatorCases.Unlisted" [])
