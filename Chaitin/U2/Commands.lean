module

public import Chaitin.U2.Cli
public import Chaitin.U2.Estimate
public import Chaitin.U2.HaltFrac
public import Chaitin.U2.Gap
public import Chaitin.U2.Compare
public import Chaitin.U2.Study

/-!
# The commands of `omega`

The command table of `omega` (`Main.lean`): the `commands` of each command module, joined. `lake
lint` reaches the command modules through this one (`lintDriverArgs` in `lakefile.toml`), so a new
command module goes in its imports and in `all`.
-/

@[expose] public section

namespace Chaitin.U2.Commands

open Chaitin.Cli

/-- The command table of `omega`, whose usage text `omega help` prints. -/
def all : List Command :=
  Cli.commands ++ Gap.commands ++ Estimate.commands ++ HaltFrac.commands ++ Compare.commands ++
    Study.commands

end Chaitin.U2.Commands
