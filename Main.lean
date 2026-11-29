import Chaitin.U2.Cli

/-! `lake exe omega COMMAND [ARGS]`: the commands of `Chaitin.U2.Cli`; `omega help` lists them. -/

def main (args : List String) : IO UInt32 := Chaitin.U2.Cli.main args
