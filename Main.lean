module

public import Chaitin.U2.Study

/-! `lake exe omega COMMAND [ARGS]`: the commands of `Chaitin.U2.Cli`, `u2-compare`
(`Chaitin.U2.Compare`) and `u2-study` (`Chaitin.U2.Study`); `omega help` lists them. -/

@[expose] public section

open Chaitin.U2 in
/-- The command table of `omega`, which `ChaitinFileTest/Readme.lean` checks the docs against. -/
def omegaCommands : List Chaitin.Cli.Command := Cli.commands ++ Compare.commands ++ Study.commands

def main (args : List String) : IO UInt32 :=
  Chaitin.Cli.dispatch "omega" omegaCommands args
