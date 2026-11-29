import Lean.Elab.Command
import Lean.Compiler.Options
import Chaitin.U2.Best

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

namespace Chaitin.U2.SliceCmd

open Lean Meta Elab Command

instance : ToExpr Weights where
  toExpr t := mkAppN (mkConst ``Weights.mk) #[toExpr t.halt, toExpr t.undec, toExpr t.text,
    toExpr t.dlo, toExpr t.dhi]
  toTypeExpr := mkConst ``Weights

/-- The value of a closed `e : Weights`, compiled and evaluated once, as `nativeEqTrue` does for a
`Bool`. Copied from `Lean.Meta.nativeEqTrue` (`src/lean/Lean/Meta/Native.lean`) of Lean 4.36.0:
recheck the steps against it when the toolchain changes. -/
unsafe def evalWeights (e : Expr) : MetaM Weights := do
  withoutModifyingEnv do
    let auxDeclName ← mkAuxDeclName <| `_native ++ `u2_slice ++ `decl
    let decl := Declaration.defnDecl {
      name := auxDeclName
      levelParams := []
      type := mkConst ``Weights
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
      throwError m!"`u2_slice%` failed. Error: {ex.toMessageData}"
    try
      evalConst Weights auxDeclName
    catch ex =>
      throwError m!"`u2_slice%` failed: could not evaluate the term. Error: {ex.toMessageData}"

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
    if e.hasFVar || e.hasMVar || e.hasLevelParam || e.hasSorry then
      throwError m!"`u2_slice%` needs a closed term:{indentExpr e}"
    let args := e.getAppArgs
    unless e.isAppOfArity ``u2ChunkSum 7 && args[5]!.nat?.isSome && args[6]!.nat?.isSome do
      throwError m!"`u2_slice%` needs `u2ChunkSum fuel E Ed R splits a n` with literals `a`, `n`:\
        {indentExpr e}"
    let v ← evalWeights e
    let stmt := mkApp3 (mkConst ``Eq [1]) (mkConst ``Weights) e (toExpr v)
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

end Chaitin.U2.SliceCmd
