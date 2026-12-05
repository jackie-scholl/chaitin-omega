module

public import Chaitin.U2.Cli
public import Chaitin.U2.Estimate
public import Chaitin.U2.HaltFrac
public import Chaitin.U2.Gap
public import Chaitin.U2.Compare
public import Chaitin.U2.Study
public import Chaitin.U2.Sample
public import Chaitin.U2.Store
public import Chaitin.U2.Deepen
public import Chaitin.U2.CostFit
public import Chaitin.U2.AsmCmd
public import Chaitin.U2.DbgCmd
public import Chaitin.U2.TableProfile
public import Chaitin.U2.Bench

/-!
# The commands of `omega`

The command table of `omega` (`Main.lean`): the `commands` of each command module, joined. `lake
lint` reaches the command modules through this one (`lintDriverArgs` in `lakefile.toml`), so a new
command module goes in its imports and in `all`.

The arguments follow one scheme. A command that runs at a depth takes positionally `R`, then of
`[t=R] [td=0] [fuel=1000]` the ones it supports, in that order, and then only its required
operands (the configurations `A` and `B` of `u2-compare`); every other setting is an option
`--name value`, with the same name for the same setting (`--slices`, `--cache`, `--samples`,
`--seed`, `--every`), so that an old command line with more positional arguments fails with exit
code 2. A command that runs at no single depth (`u2-deepen`, `u2-seal`, the store commands,
`u2-sample`, `u2-asm` and `u2-dbg`) takes every setting as an option, `--fuel` included, and
only its operands positionally (the code key of `u2-store-purge`, the program text of
`u2-sample`, the source file of `u2-asm` and of `u2-dbg`, which may give its program by
`--text` or `--bits` instead).
-/

@[expose] public section

namespace Chaitin.U2.Commands

open Chaitin.Cli

/-- The command table of `omega`, whose usage text `omega help` prints. -/
def all : List Command :=
  Cli.commands ++ Gap.commands ++ Estimate.commands ++ HaltFrac.commands ++ Compare.commands ++
    Study.commands ++ Sample.commands ++ Deepen.commands ++ CostFit.commands ++ AsmCmd.commands ++
    DbgCmd.commands ++ TableProfile.commands ++ Bench.commands

end Chaitin.U2.Commands
