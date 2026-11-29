import Chaitin.U2.Syntax
import Chaitin.U2.Machine
import Chaitin.U2.Search
import Chaitin.U2.Count
import Chaitin.U2.Dead
import Chaitin.U2.DeadFast
import Chaitin.U2.Tally
import Chaitin.U2.Explore
import Chaitin.U2.DeadSound
import Chaitin.U2.RunFacts
import Chaitin.U2.ParseFacts
import Chaitin.U2.Render
import Chaitin.U2.Omega
import Chaitin.U2.Uf
import Chaitin.U2.Brackets
import Chaitin.U2.Bounds
import Chaitin.U2.HaltsAt
import Chaitin.U2.CountSound
import Chaitin.U2.CountCorrect
import Chaitin.U2.Potential
import Chaitin.U2.PotentialSound
import Chaitin.U2.Jobs
import Chaitin.U2.TextDead
import Chaitin.U2.TextDeadSound
import Chaitin.U2.FeedFacts
import Chaitin.U2.HaltMass
import Chaitin.U2.StraightLine
import Chaitin.Computability.Kraft
import Chaitin.Computability.Words
import Chaitin.Computability.Complexity
import Chaitin.Computability.Evaln
import Chaitin.Compile.TM2
import Chaitin.Compile.Sim
import Chaitin.Computability.Search
import Chaitin.Compile.PartrecTM2
import Chaitin.Computability.EncIn
import Chaitin.Computability.Machine
import Chaitin.U2.Universal.CodeAt
import Chaitin.U2.Universal.Macros
import Chaitin.U2.Universal.Layout
import Chaitin.U2.Universal.TM2Code
import Chaitin.U2.Universal.TM2
import Chaitin.U2.Universal.Partrec
import Chaitin.U2.Universal.AIT
import Chaitin.U2.Universal.Turing
import Chaitin.U2.Universal.Iff
import Chaitin.U2.Universal.Acceptable
import Chaitin.Computability.Random
import Chaitin.Computability.Binary
import Chaitin.Computability.Measure
import Chaitin.Computability.Primrec
import Chaitin.Computability.ChaitinBound
import Chaitin.Computability.KraftChaitin
import Chaitin.Computability.MartinLof
import Chaitin.Computability.LevinSchnorr
import Chaitin.Computability.RandomFacts
import Chaitin.U2.Random.Primcodable
import Chaitin.U2.Random.Copies
import Chaitin.U2.Random.MachinePrimrec
import Chaitin.U2.Random.ParserPrimrec
import Chaitin.U2.Random.Computable
import Chaitin.U2.Random.MartinLof
import Chaitin.U2.Random.Corollaries
import Chaitin.U2.Digits
import Chaitin.U2.DataBound
import Chaitin.U2.DataBoundSound
import Chaitin.U2.LowPot
import Chaitin.U2.LowPotSound
import Chaitin.U2.Best
import Chaitin.U2.BestSound
import Chaitin.U2.ParRun

/-!
# Chaitin's Ω in Lean

The library `Chaitin`: the machine U2 of Calude & Dinneen (2007) (`Chaitin/U2/`), its halting
probability `Ω_U2`, the explorers that bound it with their soundness proofs, its universality
(`Chaitin.U2.Universal.U2_turing_universal`, `Chaitin.U2.Universal.U2_ait_universal`) and randomness
(`Chaitin.U2.omega_mlRandom`); the theory that does not depend on the machine
(`Chaitin/Computability/`); and the pieces of the compilers from Mathlib's machines
(`Chaitin/Compile/`). Outside it (see `lakefile.toml` and the README): the commands of the
chunked certificates (`ChaitinCert`, with their `unsafe` elaborator) and the `omega` commands
(`Chaitin.U2.Cli`, `Chaitin.U2.Compare`), also in `Chaitin/`; the certificates
(`Certificates/`); the auditor's statements (`Statements.lean`); and the tests (`ChaitinTest/`
and `ChaitinFileTest/`, run by `lake test`).
-/
