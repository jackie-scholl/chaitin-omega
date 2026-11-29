import Lean
import Chaitin.U2.Syntax
import Chaitin.U2.Machine
import Chaitin.U2.Count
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

/-!
The computational core `ChaitinCore` stays free of Mathlib: this module imports every root of
`ChaitinCore` in `lakefile.toml` (keep the two lists the same) and fails
if any module they import is part of Mathlib. It also checks that the compiled code of the core is
the code of its definitions, and that the `@[csimp]` lemmas of `DeadFast` reach every core module
that runs the dead check.
-/

open Lean in
run_cmd do
  let ms := (← getEnv).header.moduleNames.filter (`Mathlib).isPrefixOf
  unless ms.isEmpty do
    throwError "ChaitinCore imports Mathlib: {ms.toList.take 5}"

namespace Chaitin.U2.CoreTests

open Lean

/-- The modules of `ChaitinCore`: the imports of this module from `Chaitin`. -/
def coreModules (env : Environment) : List Name :=
  (env.header.imports.map (·.module)).toList.filter (`Chaitin).isPrefixOf

/-- The declarations of the core modules, with the module of each. -/
def coreDecls (env : Environment) : Array (Name × Name × ConstantInfo) :=
  let core := coreModules env
  env.constants.fold (init := #[]) fun acc n ci =>
    match env.getModuleIdxFor? n with
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      if core.contains m then acc.push (m, n, ci) else acc
    | none => acc

/-! The compiled code of the core is the code of its definitions: no declaration is `partial`,
`opaque` or `unsafe`, and none has `implemented_by` or `extern`. -/

run_cmd do
  let env ← getEnv
  let decls := coreDecls env
  unless decls.size > 1000 do throwError "only {decls.size} core declarations"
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

/-- info: [Chaitin.U2.Explore, Chaitin.U2.Jobs, Chaitin.U2.TextDead] -/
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
