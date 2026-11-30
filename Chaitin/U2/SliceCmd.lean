module

public meta import Lean.Elab.Command
public meta import Lean.Compiler.Options
public import Chaitin.U2.Best
public meta import Chaitin.U2.Best

/-!
The command of the slices of the chunked certificates (`omega u2-chunks-best`), which computes
each slice once; `u2_total%` (`Chaitin.U2.TotalCmd`) adds them up. Both are in the library
`ChaitinCert`, outside `Chaitin`.

`u2_slice% chunk : u2ChunkSum fuel E Ed R splits a n` elaborates the term (closed, with literals
`a` and `n`, the shape that `u2_total%` reads; any other term is rejected), compiles it as an
auxiliary definition, evaluates it once with `evalConst` and adds the theorem
`chunk : term = v`, where `v` is the value as `Weights.mk` of five `Nat` literals. Its proof is
an auxiliary axiom `chunk._native.u2_slice.ax_<k>` of exactly that statement, added the way
`native_decide` adds its own (`Lean.Meta.nativeEqTrue`, which this follows step by step), so
`#print axioms` lists it as it lists `native_decide`'s. The value comes from the evaluation only:
the command takes no numbers.

What is trusted, beyond the kernel: for each slice, what `native_decide` trusts (the compiler, the
interpreter and the native code of `ChaitinCore`, through `evalConst`), and the conversion of the
evaluated `Weights` to an `Expr` (the `ToExpr Weights` instance below, `Weights.mk` applied to
`toExpr` of each `Nat` field, Lean's `mkNatLit`).
-/

public meta section

namespace Chaitin.U2.SliceCmd

open Lean Meta Elab Command

instance : ToExpr Weights where
  toExpr t := mkAppN (mkConst ``Weights.mk) #[toExpr t.halt, toExpr t.undec, toExpr t.text,
    toExpr t.dlo, toExpr t.dhi]
  toTypeExpr := mkConst ``Weights

/-- The value of a closed `e : ty`, compiled and evaluated once, as `nativeEqTrue` does for a
`Bool` (`tac` names the auxiliary definition, `cmd` the command in errors). Copied from
`Lean.Meta.nativeEqTrue` (`src/lean/Lean/Meta/Native.lean`) of Lean 4.36.0: the build fails on
another version until it is compared again (`evalWeightsCheckedOn`). -/
unsafe def evalNative (α : Type) (tac : Name) (cmd : String) (ty e : Expr) : MetaM α := do
  withoutModifyingEnv do
    let auxDeclName ← mkAuxDeclName <| `_native ++ tac ++ `decl
    let decl := Declaration.defnDecl {
      name := auxDeclName
      levelParams := []
      type := ty
      value := e
      hints := .abbrev
      safety := .safe
    }
    modifyEnv (markMeta · auxDeclName)
    try
      withOptions (Elab.async.set · false) do
      withOptions (Compiler.compiler.postponeCompile.set · false) do
      withOptions (Compiler.compiler.relaxedMetaCheck.set · true) do
        addAndCompile decl
    catch ex =>
      throwError m!"`{cmd}` failed. Error: {ex.toMessageData}"
    try
      evalConst α auxDeclName
    catch ex =>
      throwError m!"`{cmd}` failed: could not evaluate the term. Error: {ex.toMessageData}"

/-- The value of a closed `e : Weights`, compiled and evaluated once (`evalNative`). -/
unsafe def evalWeights (e : Expr) : MetaM Weights :=
  evalNative Weights `u2_slice "u2_slice%" (mkConst ``Weights) e

/-- The Lean version whose `Lean.Meta.nativeEqTrue` `evalWeights` was last compared with. -/
def evalWeightsCheckedOn : String := "4.36.0"

run_cmd unless Lean.versionString == evalWeightsCheckedOn do
  throwError m!"Lean is {Lean.versionString}, but `evalWeights` was compared with \
    `Lean.Meta.nativeEqTrue` of Lean {evalWeightsCheckedOn}: diff it against `nativeEqTrue` \
    (`src/lean/Lean/Meta/Native.lean`) of this version, follow any change, then set \
    `evalWeightsCheckedOn` to {Lean.versionString}"

/-- Fails unless `e` is a slice that `u2_slice%` takes: closed, `u2ChunkSum fuel E Ed R splits a n`
with literals `a` and `n`. -/
def checkSlice (e : Expr) : MetaM Unit := do
  if e.hasFVar || e.hasMVar || e.hasLevelParam || e.hasSorry then
    throwError m!"`u2_slice%` needs a closed term:{indentExpr e}"
  let args := e.getAppArgs
  unless e.isAppOfArity ``u2ChunkSum 7 && args[5]!.nat?.isSome && args[6]!.nat?.isSome do
    throwError m!"`u2_slice%` needs `u2ChunkSum fuel E Ed R splits a n` with literals `a`, `n`:\
      {indentExpr e}"

/-- The statement `e = v` that `u2_slice%` adds for the slice `e` of value `v`. -/
def sliceStmt (e : Expr) (v : Weights) : Expr :=
  mkApp3 (mkConst ``Eq [1]) (mkConst ``Weights) e (toExpr v)

/-- `u2_slice% chunk : u2ChunkSum fuel E Ed R splits a n` evaluates the slice once and adds
`chunk : u2ChunkSum … a n = v` (see the module docstring). -/
syntax (name := u2Slice) "u2_slice% " ident " : " term : command

/-- The elaborator of `u2_slice%`. -/
@[command_elab u2Slice] unsafe def elabU2Slice : CommandElab := fun stx => do
  let `(u2_slice% $id : $t) := stx | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ id.getId
  liftTermElabM <| withDeclNameForAuxNaming name do
    let e ← Term.withoutErrToSorry do
      let e ← Term.elabTermEnsuringType t (mkConst ``Weights)
      Term.synthesizeSyntheticMVarsNoPostponing
      pure e
    let e ← instantiateMVars e
    checkSlice e
    let v ← evalWeights e
    let stmt := sliceStmt e v
    let auxAxiomName ← mkAuxDeclName <| `_native ++ `u2_slice ++ `ax
    addDecl <| Declaration.axiomDecl {
      name := auxAxiomName
      levelParams := []
      type := stmt
      isUnsafe := false
    }
    addDeclarationRangesFromSyntax auxAxiomName stx
    addDecl <| Declaration.thmDecl {
      name
      levelParams := []
      type := stmt
      value := mkConst auxAxiomName
    }
    addDeclarationRangesFromSyntax name stx id
    Term.addTermInfo' id (mkConst name) (isBinder := true)

/-- Whether `n` has the form of the names of `u2_slice%`'s axioms, `…._native.u2_slice.ax_<k>`. -/
def isSliceAxiomName : Name → Bool
  | .str (.str (.str _ "_native") "u2_slice") s => s.startsWith "ax_"
  | _ => false

/-- Fails unless the axiom `ax` states what `u2_slice%` would state for its slice: an axiom with
no universe parameters whose statement is `sliceStmt e v`, for a slice `e` that `checkSlice`
accepts and `v` the value of `e` evaluated again by `evalWeights`. -/
unsafe def recheckSlice (ax : Name) : MetaM Unit := do
  let .axiomInfo info ← getConstInfo ax | throwError m!"{ax} is not an axiom"
  let ty := info.type
  let bad {α : Type} : MetaM α :=
    throwError m!"{ax} does not state `u2ChunkSum … a n = ⟨…⟩` as `u2_slice%` does:{indentExpr ty}"
  unless info.levelParams.isEmpty && !info.isUnsafe do bad
  unless ty.isAppOfArity ``Eq 3 && ty.getAppFn == mkConst ``Eq [1] &&
    ty.appFn!.appFn!.appArg! == mkConst ``Weights do bad
  let e := ty.appFn!.appArg!
  checkSlice e
  let v ← evalWeights e
  unless ty == sliceStmt e v do
    throwError m!"{ax} states the wrong value:{indentExpr ty}\nThe slice evaluates to\
      {indentExpr (toExpr v)}"

/-- Whether `n` has the form of the names of `native_decide`'s axioms,
`…._native.native_decide.ax_<k>`. -/
def isNativeAxiomName : Name → Bool
  | .str (.str (.str _ "_native") "native_decide") s => s.startsWith "ax_"
  | _ => false

/-- Fails unless the axiom `ax` states what `native_decide` states of a term that evaluates to
`true`: an axiom with no universe parameters whose statement is `e = true`
(`Lean.Meta.nativeEqTrue`) for a closed `e : Bool` that evaluates to `true` when compiled again
(`evalNative`). -/
unsafe def recheckNative (ax : Name) : MetaM Unit := do
  let .axiomInfo info ← getConstInfo ax | throwError m!"{ax} is not an axiom"
  let ty := info.type
  let bad {α : Type} : MetaM α :=
    throwError m!"{ax} does not state `e = true` of a closed `e` as `native_decide` does:\
      {indentExpr ty}"
  unless info.levelParams.isEmpty && !info.isUnsafe do bad
  unless ty.isAppOfArity ``Eq 3 && ty.getAppFn == mkConst ``Eq [1] &&
    ty.appFn!.appFn!.appArg! == mkConst ``Bool && ty.appArg! == mkConst ``Bool.true do bad
  let e := ty.appFn!.appArg!
  if e.hasFVar || e.hasMVar || e.hasLevelParam || e.hasSorry || e.hasLooseBVars then bad
  unless ← evalNative Bool `native_decide "native_decide" (mkConst ``Bool) e do
    throwError m!"{ax} states `e = true`, but `e` evaluates to `false`:{indentExpr e}"

/-- `#u2_recheck thm` evaluates again the slice of every axiom of `u2_slice%` (named as
`isSliceAxiomName` says) that `thm` depends on, and fails unless each states exactly what
`u2_slice%` would state for it (`recheckSlice`); and it evaluates again the term of every axiom
of `native_decide` (named as `isNativeAxiomName` says), and fails unless each states `e = true`
of a closed `e` that evaluates to `true` (`recheckNative`). It lists the other axioms, which it
does not check. -/
syntax (name := u2Recheck) "#u2_recheck " ident : command

/-- The elaborator of `#u2_recheck`. -/
@[command_elab u2Recheck] unsafe def elabU2Recheck : CommandElab := fun stx => do
  let `(#u2_recheck $id) := stx | throwUnsupportedSyntax
  liftTermElabM do
    let c ← realizeGlobalConstNoOverloadWithInfo id
    let axs := (← collectAxioms c).qsort Name.lt
    let (slices, others) := axs.partition isSliceAxiomName
    let (natives, others) := others.partition isNativeAxiomName
    for ax in slices do
      withDeclNameForAuxNaming ax (recheckSlice ax)
    for ax in natives do
      withDeclNameForAuxNaming ax (recheckNative ax)
    logInfo m!"{c}: rechecked {slices.size} axioms of `u2_slice%`: {slices.toList}\n\
      rechecked {natives.size} axioms of `native_decide`: {natives.toList}\n\
      other axioms, not rechecked: {others.toList}"

end Chaitin.U2.SliceCmd
