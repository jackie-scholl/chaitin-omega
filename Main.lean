module

public import Chaitin.U2.Commands

/-! `lake exe omega COMMAND [ARGS]`: the commands of `Chaitin.U2.Commands`; `omega help` lists
them. -/

@[expose] public section

/-- The command table of `omega`, which `ChaitinFileTest/CommandLines.lean` checks the docs
against. -/
def omegaCommands : List Chaitin.Cli.Command := Chaitin.U2.Commands.all

def main (args : List String) : IO UInt32 :=
  Chaitin.Cli.dispatch "omega" omegaCommands args
