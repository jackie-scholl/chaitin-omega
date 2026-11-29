import Chaitin.U2.Compare

/-! `lake exe omega COMMAND [ARGS]`: the commands of `Chaitin.U2.Cli` and `u2-compare`
(`Chaitin.U2.Compare`); `omega help` lists them. -/

def main (args : List String) : IO UInt32 := Chaitin.U2.Compare.main args
