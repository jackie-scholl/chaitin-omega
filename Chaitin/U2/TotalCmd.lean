module

public import Chaitin.U2.SliceCmd
public import Chaitin.U2.BestSound
public meta import Chaitin.U2.Best

/-!
The command that adds up the slices of a chunked certificate (`omega u2-chunks-best`) into
bounds on `Ω_U2`.

`u2_total% total, bounds from length c₀ c₁ …` reads the statements
`u2ChunkSum fuel E Ed R splits aᵢ nᵢ = vᵢ` of the slice theorems `cᵢ` (`u2_slice%`,
`Chaitin.U2.SliceCmd`) and `(u2Jobs splits R).length = N` of `length`, checks that the slices are
contiguous from 0 to `N` with the same arguments, adds the values up (as `Nat`s, while
elaborating) and adds `total : u2JobsFrom fuel E Ed R splits 0 = Σ vᵢ`, proved by
`u2JobsFrom_step` from the slices and `u2JobsFrom_of_length`, and `bounds`, the statement of
`Ω_U2_bounds_jobs` on `total` with the literals `lo` and `hi`, proved by `rfl`, and prints the
latter. The kernel checks both proofs; `u2_total%` adds no axiom.
-/

public meta section

namespace Chaitin.U2.SliceCmd

open Lean Meta Elab Command

/-- The arguments `fuel E Ed R splits`, `a`, `n` and the value of a slice theorem's statement
`u2ChunkSum fuel E Ed R splits a n = v`. -/
def readSlice (c : Name) : MetaM (Array Expr × Nat × Nat × Weights) := do
  let ty := (← getConstInfo c).type
  let bad {α : Type} : MetaM α :=
    throwError m!"{c} does not state `u2ChunkSum … a n = ⟨…⟩` with literals:{indentExpr ty}"
  let some (_, lhs, rhs) := ty.eq? | bad
  unless lhs.isAppOfArity ``u2ChunkSum 7 && rhs.isAppOfArity ``Weights.mk 5 do bad
  let args := lhs.getAppArgs
  let some a := args[5]!.nat? | bad
  let some n := args[6]!.nat? | bad
  let some fs := rhs.getAppArgs.mapM Expr.nat? | bad
  return (args.extract 0 5, a, n, ⟨fs[0]!, fs[1]!, fs[2]!, fs[3]!, fs[4]!⟩)

/-- `u2_total% total, bounds from length c₀ c₁ …` adds up the slice theorems `cᵢ` into `total`
and the bounds on `Ω_U2` into `bounds` (see the module docstring). -/
syntax (name := u2Total) "u2_total% " ident ", " ident " from " ident (ppSpace ident)+ : command

/-- The elaborator of `u2_total%`. -/
@[command_elab u2Total] def elabU2Total : CommandElab := fun stx => do
  let `(u2_total% $tot, $bnd from $len $ids*) := stx | throwUnsupportedSyntax
  let ns ← getCurrNamespace
  let totName := ns ++ tot.getId
  let bndName := ns ++ bnd.getId
  liftTermElabM do
    let lenC ← realizeGlobalConstNoOverloadWithInfo len
    let cs ← ids.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
    let slices : Array (Array Expr × Nat × Nat × Weights) ← cs.mapM fun c => readSlice c
    let args := slices[0]!.1
    let mut b := 0
    for c in cs, s in slices do
      unless s.1 == args do throwError m!"{c} has other arguments than {cs[0]!}"
      unless s.2.1 == b do throwError m!"{c} starts at job {s.2.1}, not {b}"
      b := s.2.1 + s.2.2.1
    let lenTy := (← getConstInfo lenC).type
    let some (_, lenLhs, lenRhs) := lenTy.eq?
      | throwError m!"{lenC} does not state `(u2Jobs splits R).length = N`"
    unless lenLhs.isAppOfArity ``List.length 2 &&
        lenLhs.appArg! == mkApp2 (mkConst ``u2Jobs) args[4]! args[3]! && lenRhs.nat? == some b do
      throwError m!"{lenC} does not state `(u2Jobs splits R).length = {b}`:{indentExpr lenTy}"
    let fn (a : Nat) := mkAppN (mkConst ``u2JobsFrom) (args.push (mkNatLit a))
    let mut prf := mkAppN (mkConst ``u2JobsFrom_of_length) (args ++
      #[mkNatLit b, mkApp3 (mkConst ``Nat.le_of_eq) lenLhs lenRhs (mkConst lenC)])
    let mut val := (0 : Weights)
    for c in cs.reverse, s in slices.reverse do
      let (_, a, n, v) := s
      let ty ← inferType prf
      let some (_, _, y) := ty.eq? | throwError "unexpected {ty}"
      prf := mkAppN (mkConst ``u2JobsFrom_step) (args ++ #[mkNatLit a, mkNatLit n,
        mkNatLit (a + n), toExpr v, y, mkConst c, prf, ← mkEqRefl (mkNatLit (a + n))])
      val := v + val
    let totTy := mkApp3 (mkConst ``Eq [1]) (mkConst ``Weights) (fn 0) (toExpr val)
    addDecl <| Declaration.thmDecl
      { name := totName, levelParams := [], type := totTy, value := prf }
    addDeclarationRangesFromSyntax totName stx tot
    let lo := mkNatLit (val.lo potD)
    let hi := mkNatLit (val.hi potD)
    let bprf := mkAppN (mkConst ``Ω_U2_bounds_jobs) (args ++
      #[toExpr val, lo, hi, mkConst totName, ← mkEqRefl lo, ← mkEqRefl hi])
    let bty ← instantiateMVars (← inferType bprf)
    addDecl <| Declaration.thmDecl
      { name := bndName, levelParams := [], type := bty, value := bprf }
    addDeclarationRangesFromSyntax bndName stx bnd
    logInfo m!"{bndName} :{indentExpr bty}"

end Chaitin.U2.SliceCmd
