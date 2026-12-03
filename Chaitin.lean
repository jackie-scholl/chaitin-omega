module

public import Chaitin.U2.Syntax
public import Chaitin.U2.Machine
public import Chaitin.U2.ClosedSearch
public import Chaitin.U2.Count
public import Chaitin.U2.RelDead
public import Chaitin.U2.Dead
public import Chaitin.U2.DeadFast
public import Chaitin.U2.Tally
public import Chaitin.U2.Explore
public import Chaitin.U2.DeadSound
public import Chaitin.U2.RunFacts
public import Chaitin.U2.ParseFacts
public import Chaitin.U2.Render
public import Chaitin.U2.Omega
public import Chaitin.U2.Uf
public import Chaitin.U2.ExploreSound
public import Chaitin.U2.HaltsAt
public import Chaitin.U2.RelDeadSound
public import Chaitin.U2.CountSound
public import Chaitin.U2.Paper
public import Chaitin.U2.Potential
public import Chaitin.U2.PotentialSound
public import Chaitin.U2.Jobs
public import Chaitin.U2.TextDead
public import Chaitin.U2.TextDeadSound
public import Chaitin.U2.FeedFacts
public import Chaitin.U2.HaltMass
public import Chaitin.U2.StraightLine
public import Chaitin.Computability.Kraft
public import Chaitin.Computability.Brackets
public import Chaitin.Computability.ListFacts
public import Chaitin.Computability.Words
public import Chaitin.Computability.Complexity
public import Chaitin.Computability.Evaln
public import Chaitin.Compile.TM2
public import Chaitin.Compile.Sim
public import Chaitin.Computability.Search
public import Chaitin.Compile.PartrecTM2
public import Chaitin.Computability.EncIn
public import Chaitin.Computability.Machine
public import Chaitin.U2.Universal.CodeAt
public import Chaitin.U2.Universal.Macros
public import Chaitin.U2.Universal.Layout
public import Chaitin.U2.Universal.TM2Code
public import Chaitin.U2.Universal.TM2
public import Chaitin.U2.Universal.Partrec
public import Chaitin.U2.Universal.AIT
public import Chaitin.U2.Universal.Turing
public import Chaitin.U2.Universal.Iff
public import Chaitin.U2.Universal.Acceptable
public import Chaitin.U2.Universal.Halting
public import Chaitin.Computability.Random
public import Chaitin.Computability.Binary
public import Chaitin.Computability.Bits
public import Chaitin.Computability.Measure
public import Chaitin.Computability.Primrec
public import Chaitin.Computability.ChaitinBound
public import Chaitin.Computability.KraftChaitin
public import Chaitin.Computability.MartinLof
public import Chaitin.Computability.LevinSchnorr
public import Chaitin.Computability.RandomFacts
public import Chaitin.U2.Random.Primcodable
public import Chaitin.U2.Random.Copies
public import Chaitin.U2.Random.MachinePrimrec
public import Chaitin.U2.Random.ParserPrimrec
public import Chaitin.U2.Random.Computable
public import Chaitin.U2.Random.MartinLof
public import Chaitin.U2.Random.Corollaries
public import Chaitin.U2.Digits
public import Chaitin.U2.FixedBits
public import Chaitin.U2.DataBound
public import Chaitin.U2.DataBoundSound
public import Chaitin.U2.LowPot
public import Chaitin.U2.LowPotSound
public import Chaitin.U2.Best
public import Chaitin.U2.BestSound
public import Chaitin.U2.EqClose
public import Chaitin.U2.EqCloseSound
public import Chaitin.U2.SureHalt
public import Chaitin.U2.SureHaltSound
public import Chaitin.U2.ParRun
public import Chaitin.U2.Cells
public import Chaitin.U2.CellsSound
public import Chaitin.U2.LowPotCheck
public import Chaitin.U2.LitTables
public import Chaitin.U2.LitTablesData
public import Chaitin.U2.Asm
public import Chaitin.U2.Debug

/-!
# Chaitin's Ω in Lean

The library `Chaitin`: the machine U2 of Calude & Dinneen (2007) (`Chaitin/U2/`), its halting
probability `Ω_U2`, the explorers that bound it with their soundness proofs, its universality
(`Chaitin.U2.Universal.turing_universal`, `Chaitin.U2.Universal.ait_universal`) and randomness
(`Chaitin.U2.mlRandom_binBit_Ω_U2`); the theory that does not depend on the machine
(`Chaitin/Computability/`); and the pieces of the compilers from Mathlib's machines
(`Chaitin/Compile/`). Outside it (see `lakefile.toml` and the README): the commands of the
chunked certificates (`ChaitinCert`, with their `unsafe` elaborator) and the `omega` commands
(`Chaitin.U2.Commands` and the modules it imports), also in `Chaitin/`; the certificates
(`Certificates/`); the auditor's statements (`Statements.lean`); and the tests (`ChaitinTest/`
and `ChaitinFileTest/`, run by `lake test`).
-/

@[expose] public section
