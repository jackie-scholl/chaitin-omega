import Chaitin.U2.Compare

/-! `lake exe omega COMMAND [ARGS]`: the commands of `Chaitin.U2.Cli` and `u2-compare`
(`Chaitin.U2.Compare`); `omega help` lists them. -/

open Chaitin.U2 in
def main (args : List String) : IO UInt32 :=
  Chaitin.Cli.dispatch "omega" (Cli.commands ++ Compare.commands) args
