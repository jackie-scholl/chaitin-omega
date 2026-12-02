import Lean
import Chaitin.U2.Syntax
import Chaitin.U2.Machine
import Chaitin.U2.Tally
import Chaitin.U2.Count
import Chaitin.U2.Jobs
import Chaitin.U2.ParRun
import Chaitin.U2.Paper
import Chaitin.Cli
import Chaitin.Computability.Bits

/-!
# The challenge's copies of the machine and the paper's data

`Challenge/Core.lean` copies the machine (`Chaitin/U2/Syntax.lean`, `Machine.lean`) and the types
of the computed results (`Tally`, `Count`, `Jobs`, `ParRun`), `Challenge/Paper.lean` copies
`Chaitin/U2/Paper.lean`, and `Challenge/Bits.lean` copies `Chaitin/Computability/Bits.lean`. They
import nothing. This module elaborates each copy from its text in a
fresh environment while it is built (the library `ChaitinChallengeCopies` depends on these files)
and checks every declaration of the copy against the project's declaration of the same name: the
same kind, type and universe parameters, the same value for a definition (with the same
reducibility hints), and the same constructors for an inductive type. A theorem's proof is not
compared. Names that Lean generates with a private or hygienic prefix are compared without it.

`lake comparator` (`lake build ComparatorTest`) checks the same and more, but it is outside
`lake test`; this check makes `lake test` fail as soon as a copy drifts from the project.
-/

namespace Chaitin.U2.ChallengeTests

open Lean Elab

/-- The environment of the module `mod` elaborated from the file `path`, which must elaborate
without errors. It elaborates as `lean` does on the command line (`Elab.async`,
`internal.cmdlineSnapshots`), which numbers the auxiliary `_proof_<k>` declarations as the build
of the project does. -/
unsafe def elabFile (path : System.FilePath) (mod : Name) : IO Environment := do
  enableInitializersExecution
  let input ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext input path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let opts := (Elab.async.set {} true).insert `internal.cmdlineSnapshots true
  let (env, messages) ← processHeader header opts messages inputCtx (mainModule := mod)
  let s ← IO.processCommands inputCtx parserState (Command.mkState env messages opts)
  for m in s.commandState.messages.toList do
    if m.severity == .error then throw <| .userError s!"{path}: {← m.toString}"
  return s.commandState.env

/-- A name without its private prefix and macro scopes, which name the module it is made in. -/
def norm (n : Name) : Name := (privateToUserName n).eraseMacroScopes

/-- `e` with the names of its constants normalized. -/
def normExpr (e : Expr) : Expr :=
  e.replace fun
    | .const n us => some (.const (norm n) us)
    | _ => none

/-- How the declarations `a` (of the copy) and `b` (of the project) differ, if they do. The
universe parameters of `b` are renamed to those of `a`. -/
def diff (a b : ConstantInfo) : Option String :=
  let kind : ConstantInfo → String
    | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
  let us := a.levelParams.map Level.param
  let inst (e : Expr) := normExpr (e.instantiateLevelParams b.levelParams us)
  if kind a != kind b then some s!"a {kind a} in the copy, a {kind b} in the project"
  else if a.levelParams.length != b.levelParams.length then some "other universe parameters"
  else if normExpr a.type != inst b.type then some "another type"
  else match a, b with
    | .defnInfo x, .defnInfo y =>
      if normExpr x.value != inst y.value then some "another value"
      else if (x.hints matches .abbrev) != (y.hints matches .abbrev) then
        some "another reducibility"
      else none
    | .inductInfo x, .inductInfo y =>
      if x.ctors.map norm != y.ctors.map norm then some "other constructors"
      else if x.numParams != y.numParams || x.numIndices != y.numIndices then
        some "other parameters"
      else none
    | _, _ => none

/-- The declarations of the copy at `rel` (module `mod`) that are not the project's in `env`. The
names that must be among the copy's are `expected`, so that the check cannot pass vacuously. -/
unsafe def check (env : Environment) (root rel : System.FilePath) (mod : Name)
    (expected : List Name) : IO (Array String) := do
  let copy ← elabFile (root / rel) mod
  let mine := env.constants.fold (init := ({} : Std.HashMap Name ConstantInfo)) fun m n ci =>
    if (`Chaitin).isPrefixOf (norm n) then m.insert (norm n) ci else m
  let mut bad := #[]
  let mut seen : Array Name := #[]
  for (n, ci) in copy.constants.map₂.toList do
    let k := norm n
    seen := seen.push k
    match mine[k]? with
    | none => bad := bad.push s!"{rel}: {k} is not the project's"
    | some ci' => if let some d := diff ci ci' then bad := bad.push s!"{rel}: {k}: {d}"
  for n in expected do
    unless seen.contains n do bad := bad.push s!"{rel}: no {n}"
  return bad

end Chaitin.U2.ChallengeTests

open Lean Chaitin.U2.ChallengeTests in

run_cmd do
  let env ← getEnv
  let root ← Chaitin.Cli.repoRoot (← getFileName)
  let core ← unsafe check env root "Challenge/Core.lean" `Challenge.Core
    [``Chaitin.U2.feed, ``Chaitin.U2.decode, ``Chaitin.U2.exec, ``Chaitin.U2.run,
      ``Chaitin.U2.Halts, ``Chaitin.U2.Tally, ``Chaitin.U2.Weights.hi, ``Chaitin.U2.Counts,
      ``Chaitin.U2.Job, ``Chaitin.U2.Tiles]
  let paper ← unsafe check env root "Challenge/Paper.lean" `Challenge.Paper
    [``Chaitin.U2.u2Paper, ``Chaitin.U2.paperLines, ``Chaitin.U2.binValue]
  let bits ← unsafe check env root "Challenge/Bits.lean" `Challenge.Bits
    [``Chaitin.bitString, ``Chaitin.sharedBits, ``Chaitin.fixedBits]
  let bad := core ++ paper ++ bits
  unless bad.isEmpty do throwError "the challenge's copies differ:\n{"\n".intercalate bad.toList}"
