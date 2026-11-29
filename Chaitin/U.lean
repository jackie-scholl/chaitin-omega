import Chaitin.U.Syntax
import Chaitin.U.Machine
import Chaitin.U.Decide
import Chaitin.U.Potential
import Chaitin.U.Count
import Chaitin.U.Explore
import Chaitin.U.Run
import Chaitin.U.ParseFacts
import Chaitin.U.Omega
import Chaitin.U.Classifier
import Chaitin.U.Deciders
import Chaitin.U.Tail
import Chaitin.U.Fused
import Chaitin.U.CharStep
import Chaitin.U.Chunked
import Chaitin.U.Universal.Render
import Chaitin.U.Universal.Asm
import Chaitin.U.Universal.TM2
import Chaitin.U.Universal.Uf
import Chaitin.U.Universal.Partrec
import Chaitin.U.Universal.AIT
import Chaitin.U.Universal.Turing
import Chaitin.U.Random.Defs
import Chaitin.U.Random.Chaitin
import Chaitin.U.Random.Primcodable
import Chaitin.U.Random.MachinePrimrec
import Chaitin.U.Random.ParserPrimrec
import Chaitin.U.Random.Computable
import Chaitin.U.Random.KraftChaitin
import Chaitin.U.Random.MartinLof

/-!
# The machine `U` (deprecated)

The register machine of Calude, Dinneen & Shu (2002), with raw data bits: its syntax, its
halting probability `Ω`, the certified bounds on `Ω`, its universality and the randomness of `Ω`.

**Deprecated.** The project's machine is now U2 (Calude & Dinneen 2007, `Chaitin.U2`). `U` is kept
for reference: it still builds and its tests still run, but it is not being extended and may be
removed.
-/
