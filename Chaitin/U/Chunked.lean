import Lean
import Chaitin.U.Explore

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# Chunked certificates

A deep certificate split over many modules, so that Lake checks the pieces in parallel
(as many at once as `LEAN_NUM_THREADS`, by default the number of cores), caches each one, and
resumes an interrupted build where it stopped.

`omega u chunks <depth> <chars> <root> [slices] [fuel]` writes them for
`tailBounds (baseVerdict fuel) false depth`: the jobs `baseJobs fuel chars depth` (the subtrees
below the first `chars` characters) are cut into about `slices` slices of similar cost,
and slice `i` goes to the module `Chaitin.U.Chunks.D<depth>.C<i>`, which holds only

    theorem chunk : Chaitin.U.chunkSum fuel chars depth a n = (h, q) := by native_decide

with the value `(h, q)` of the jobs `a, …, a + n - 1` that the generator computed, so the build
evaluates each slice once. The generator first writes every slice as

    chunk_cert chunk : fuel chars depth a n

which evaluates `chunkSum fuel chars depth a n` to some `(h, q)` and then proves the same
statement by `native_decide`, doing the work twice; it replaces each one with the literal form
when its value is done. Running it again with the same arguments resumes: it keeps the cuts and
the values already written. The module `Chaitin.U.Chunks.D<depth>` imports every slice and holds

    chunked_bounds omega_bounds_<depth> : fuel chars depth [C000.chunk, C001.chunk, …]

which reads the values off the slices' statements, chains them with `jobsFrom_step` (each slice
must start where the previous one ended), proves `omega_bounds_<depth>_length`, that the last
slice ends at the length of `baseJobs fuel chars depth`, by `native_decide`, and states
`omega_bounds_chunked` with the resulting `lo` and `hi`, which it prints. `#print axioms` lists
one native axiom per slice, plus one for the length.

Build one depth with `LEAN_NUM_THREADS=N lake build Chaitin.U.Chunks.D<depth>`, or every depth
written so far with `lake build ChaitinUChunks`. A slice is rebuilt only when its file, a module
it imports (`Chaitin.U.Chunked`, `Chaitin.U.Explore` and the core below it) or the toolchain
changes. The cuts come from timing the jobs at a smaller depth; the generator cuts again (which
rebuilds every slice whose cut moved) only when the slices on disk were written by different
arguments. After a change to the core, delete `Chaitin/U/Chunks/D<depth>/` before regenerating,
since the values on disk would be stale.
-/

namespace Chaitin.U

open Lean Elab Command Meta

private def natPairType : Expr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)

private def natPair (h q : Nat) : Expr :=
  mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkNatLit h) (mkNatLit q)

/-- `chunk_cert c : fuel d r a n` proves `c : chunkSum fuel d r a n = (h, q)` by
`native_decide`, for the value `(h, q)` that it computes first. -/
elab "chunk_cert " id:ident " : " fuel:num d:num r:num a:num n:num : command => do
  let v ← liftTermElabM do
    let e ← Term.elabTerm (← `(Chaitin.U.chunkSum $fuel $d $r $a $n)) (some natPairType)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    unsafe evalExpr (Nat × Nat) natPairType e
  elabCommand (← `(command|
    theorem $id : Chaitin.U.chunkSum $fuel $d $r $a $n = ($(quote v.1), $(quote v.2)) := by
      native_decide))

private def natArg (e : Expr) : MetaM Nat := do
  match (← instantiateMVars e).nat? with
  | some n => return n
  | none => throwError "expected a numeral, got{indentExpr e}"

/-- The `(a, n, h, q)` of a theorem `chunkSum fuel d r a n = (h, q)`, after checking `fuel d r`. -/
private def chunkInfo (fuel d r : Nat) (c : Name) : MetaM (Nat × Nat × Nat × Nat) := do
  let ty ← inferType (mkConst c)
  let_expr Eq _ lhs rhs := ty | throwError "{c} is not an equation"
  let_expr Chaitin.U.chunkSum f dd rr a n := lhs | throwError "{c} is not about `chunkSum`"
  let_expr Prod.mk _ _ h q := rhs | throwError "{c} does not give a pair"
  unless (← natArg f) == fuel && (← natArg dd) == d && (← natArg rr) == r do
    throwError "{c} is about another certificate"
  return (← natArg a, ← natArg n, ← natArg h, ← natArg q)

/-- `chunked_bounds thm : fuel d r [c₀, …, cₖ]` proves `thm`, the bounds on `Ω` from
`omega_bounds_chunked fuel d r`, from the slices `cᵢ : chunkSum fuel d r aᵢ nᵢ = (hᵢ, qᵢ)`,
which must cover `baseJobs fuel d r` in order. -/
elab "chunked_bounds " id:ident " : " fuel:num d:num r:num " [" cs:ident,* "]" : command => do
  let (f, dd, rr) := (fuel.getNat, d.getNat, r.getNat)
  let name := (← getCurrNamespace) ++ id.getId
  let lenId := mkIdent (id.getId.appendAfter "_length")
  let cs ← liftCoreM <| cs.getElems.mapM fun c => realizeGlobalConstNoOverload c
  let infos ← liftTermElabM <| cs.mapM fun c => chunkInfo f dd rr c
  let last := infos.foldl (fun _ (a, n, _) => a + n) 0
  elabCommand (← `(command|
    theorem $lenId : (Chaitin.U.baseJobs $fuel $d $r).length = $(quote last) := by native_decide))
  liftTermElabM do
    let fdr := #[mkNatLit f, mkNatLit dd, mkNatLit rr]
    let jobsFrom (a : Nat) := mkAppN (mkConst ``jobsFrom) (fdr.push (mkNatLit a))
    -- Walk the slices from the last: `acc : jobsFrom fuel d r b = (H, Q)`.
    let hlen ← mkAppM ``Nat.le_of_eq #[mkConst ((← getCurrNamespace) ++ lenId.getId)]
    let mut acc ← mkAppM ``jobsFrom_of_length #[hlen]
    let mut b := last
    let mut H := 0
    let mut Q := 0
    for c in cs.reverse, (a, n, h, q) in infos.reverse do
      unless a + n == b do throwError "{c} ends at {a + n}, but the next slice starts at {b}"
      let step ← mkAppM ``jobsFrom_step #[mkConst c, ← mkEqRefl (mkNatLit b), acc]
      let mid := mkAppN (mkConst ``addPair) #[natPair h q, natPair H Q]
      H := h + H
      Q := q + Q
      acc := mkApp6 (mkConst ``Eq.trans [1]) natPairType (jobsFrom a) mid (natPair H Q) step
        (← mkEqRefl (natPair H Q))
      b := a
    unless b == 0 do throwError "the first slice starts at {b}, not 0"
    let tailE ← unsafe evalExpr Nat (mkConst ``Nat) (mkConst ``tailE)
    let hi := H * tailE + Q
    let pf := mkAppN (mkConst `Chaitin.U.omega_bounds_chunked)
      (fdr ++ #[mkNatLit H, mkNatLit Q, mkNatLit hi, acc, ← mkEqRefl (mkNatLit hi)])
    let ty ← inferType pf
    addDecl <| .thmDecl { name, levelParams := [], type := ty, value := pf }
    logInfo m!"{name} : {ty}"

end Chaitin.U
