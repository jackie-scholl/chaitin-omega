import Lean
import Chaitin.U2.Syntax
import Chaitin.U2.Machine
import Chaitin.U2.ClosedSearch
import Chaitin.U2.Count
import Chaitin.U2.RelDead
import Chaitin.U2.Dead
import Chaitin.U2.DeadFast
import Chaitin.U2.Tally
import Chaitin.U2.Explore
import Chaitin.U2.Potential
import Chaitin.U2.Jobs
import Chaitin.U2.TextDead
import Chaitin.U2.DataBound
import Chaitin.U2.LowPot
import Chaitin.U2.Best
import Chaitin.U2.SureHalt
import Chaitin.U2.EqClose
import Chaitin.U2.Asm
import Chaitin.U2.Debug
import Chaitin.Computability.Bits
import Chaitin.Cli
import Chaitin.U2.ChunkGen
import Chaitin.U2.Run
import Chaitin.U2.ParRun
import Chaitin.U2.Frontier
import Chaitin.U2.Cli

/-!
The computational core `ChaitinCore` stays free of Mathlib: this module imports every root of
`ChaitinCore` and fails if any module they import is outside Lean's own `Init`, `Std` and `Lean`
and the project's `Chaitin`. It reads the roots from `lakefile.toml` while it is built (the
library `ChaitinCoreTests` depends on it) and fails unless its imports from `Chaitin`, other
than the modules of `omega`'s run path (`runModules`), are those roots. It also checks that the
compiled code of the core and of the run path is the code of its definitions, and that the
`@[csimp]` lemmas of `DeadFast` reach every core module that runs the dead check.
-/

open Lean in
run_cmd do
  let ok := [`Init, `Std, `Lean, `Chaitin]
  let ms := (← getEnv).header.moduleNames.filter fun m => !ok.contains m.getRoot
  unless ms.isEmpty do
    throwError "ChaitinCore imports modules outside {ok}: {ms.toList.take 5}"

namespace Chaitin.U2.CoreTests

open Lean

/-- The modules that `omega u2-run` runs besides the core: the commands, their helpers, the
settings of a run (`ChunkGen.ChunkCert`) and the parallel run of the proved bounds function. -/
def runModules : List Name :=
  [`Chaitin.Computability.Bits, `Chaitin.Cli, `Chaitin.U2.ChunkGen, `Chaitin.U2.Run,
    `Chaitin.U2.ParRun, `Chaitin.U2.Frontier, `Chaitin.U2.Cli]

/-- The modules of `ChaitinCore`: the imports of this module from `Chaitin`, other than
`runModules`. -/
def coreModules (env : Environment) : List Name :=
  (env.header.imports.map (·.module)).toList.filter fun m =>
    (`Chaitin).isPrefixOf m && !runModules.contains m

/-- The `roots` of the library `name` in the text of `lakefile.toml`. -/
def libRoots (toml name : String) : Option (List Name) := do
  let lib ← (toml.splitOn "[[").find? fun s =>
    s.startsWith "lean_lib]]" && (s.splitOn s!"name = \"{name}\"").length > 1
  let roots ← ((lib.splitOn "roots = [")[1]?).bind fun s => (s.splitOn "]").head?
  let parts := roots.splitOn "\""
  return (List.range (parts.length / 2)).map fun i => parts[2 * i + 1]!.toName

-- The roots of `ChaitinCore` in `lakefile.toml` are the core imports of this module.
run_cmd do
  let toml ← IO.FS.readFile ((← Chaitin.Cli.repoRoot (← getFileName)) / "lakefile.toml")
  let some roots := libRoots toml "ChaitinCore"
    | throwError "lakefile.toml has no roots for ChaitinCore"
  let imps := coreModules (← getEnv)
  unless roots.length ≥ 10 && roots.length == imps.length && roots.all imps.contains do
    throwError "the roots of ChaitinCore in lakefile.toml, {roots}, are not the core imports of \
      ChaitinFileTest.Core, {imps}"

/-- The declarations of the modules `mods`, with the module of each. -/
def declsIn (env : Environment) (mods : List Name) : Array (Name × Name × ConstantInfo) :=
  env.constants.fold (init := #[]) fun acc n ci =>
    match env.getModuleIdxFor? n with
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      if mods.contains m then acc.push (m, n, ci) else acc
    | none => acc

/-- The declarations of the core modules, with the module of each. -/
def coreDecls (env : Environment) : Array (Name × Name × ConstantInfo) :=
  declsIn env (coreModules env)

/-! The compiled code of the core and of the run path is the code of its definitions: no
declaration is `partial`, `opaque` or `unsafe`, and none has `implemented_by` or `extern`. -/

run_cmd do
  let env ← getEnv
  let decls := coreDecls env
  unless decls.size > 1000 do throwError "only {decls.size} core declarations"
  for m in runModules do
    let k := (declsIn env [m]).size
    unless k > 10 do throwError "only {k} declarations in {m}"
  let decls := decls ++ declsIn env runModules
  let mut bads : Array String := #[]
  for (m, n, ci) in decls do
    -- Lean's own: `f._unsafe_rec`, the compiled code of a recursive `f`, and `T.ctorIdx`,
    -- implemented by `T.ctorIdx._impl`.
    if n.isInternal then continue
    if n.componentsRev.head? == some `ctorIdx &&
        Compiler.getImplementedBy? env n == some (n ++ `_impl) then continue
    let bad := if ci.isUnsafe then some "unsafe"
      else if ci.isPartial then some "partial"
      else if ci matches .opaqueInfo _ then some "opaque"
      else if (Compiler.getImplementedBy? env n).isSome then
        some s!"implemented_by {Compiler.getImplementedBy? env n}"
      else if isExtern env n then some "extern"
      else none
    if let some b := bad then bads := bads.push s!"{n} (in {m}) is {b}"
  unless bads.isEmpty do throwError "{bads.size}: {bads.toList.take 60}"

/-! A `@[csimp]` lemma applies only to code compiled after it: `closedFrom_eq_fast` and
`deadFrom_eq_fast` (`DeadFast`) replace `closedFrom` and `deadFrom` only in modules that import
`DeadFast`. Every core module whose definitions call them, other than `Dead` and `DeadFast`
themselves, must have `DeadFast` in its import closure. The modules that call them are listed, so
that the check cannot pass vacuously. -/

/-- The modules that `m` imports, directly or not. -/
partial def closure (env : Environment) (m : Name) : NameSet :=
  let imps (m : Name) : Array Name := match env.getModuleIdx? m with
    | some i => env.header.moduleData[i.toNat]!.imports.map (·.module)
    | none => #[]
  let rec go (todo : List Name) (seen : NameSet) : NameSet :=
    match todo with
    | [] => seen
    | m :: ms => if seen.contains m then go ms seen else go ((imps m).toList ++ ms) (seen.insert m)
  go (imps m).toList {}

/-- info: [Chaitin.U2.Explore, Chaitin.U2.TextDead, Chaitin.U2.Best] -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  let slow := [``closedFrom, ``deadFrom]
  let mut users : List Name := []
  for (m, n, ci) in coreDecls env do
    if m == `Chaitin.U2.Dead || m == `Chaitin.U2.DeadFast then continue
    let some v := ci.value? | continue
    unless ci matches .defnInfo _ do continue
    if v.getUsedConstants.any slow.contains then
      unless (closure env m).contains `Chaitin.U2.DeadFast do
        throwError "{n} (in {m}) calls closedFrom or deadFrom, but {m} does not import \
          Chaitin.U2.DeadFast, so its compiled code runs the slow search"
      unless users.contains m do users := users ++ [m]
  logInfo m!"{(coreModules env).filter users.contains}"

end Chaitin.U2.CoreTests
