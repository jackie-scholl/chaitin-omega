module

public import Chaitin.Cli
public import Chaitin.U2.Asm

/-!
# `omega u2-asm`: assemble a U2 program

`omega u2-asm FILE` assembles the source in `FILE` (`Chaitin.U2.Asm`) and prints the text and
the data, the length of the word in bits with its share `2^-bits` of Ω, and a listing of the
labels with their source lines; with `--lean yes` also the word as a Lean term. An error prints
`FILE:line:col: why` and exits with 1. It does not run the program.
-/

@[expose] public section

namespace Chaitin.U2.AsmCmd

open Chaitin.Cli Chaitin.U2.Asm

/-- The bits as `0`s and `1`s. -/
def bitsStr (d : List Bool) : String := String.ofList (d.map fun b => if b then '1' else '0')

/-- The word as a Lean term: `u2!"…"`, then `++ […]` with the data if there is any. -/
def leanTerm (a : Assembled) : String :=
  let t := s!"u2!\"{Text.toString a.text}\""
  if a.data.isEmpty then t
  else t ++ " ++ [" ++ ", ".intercalate (a.data.map toString) ++ "]"

/-- What `u2-asm` prints for an assembled program; with `lean`, also the Lean term. -/
def report (a : Assembled) (lean : Bool) : String :=
  let w := a.labels.foldl (fun m l => max m l.text.length) 11
  let rows := a.labels.toList.zipIdx.map fun (l, i) =>
    let src := (l.source.splitOn "\n").map String.trimAscii |>.map (·.toString)
    s!"{pad 5 (toString i)}  {l.text}{String.ofList (List.replicate (w - l.text.length) ' ')}  \
      {pad 4 (toString l.pos.line)}  {" / ".intercalate src}"
  let lines := [
    s!"text: {Text.toString a.text}",
    s!"data: {if a.data.isEmpty then "(none)" else bitsStr a.data}",
    s!"{a.text.length} symbols, {a.data.length} data bits: 4·{a.text.length} + {a.data.length} = \
      {a.bits} bits, contributing 2^-{a.bits} to Ω",
    s!"label  instruction{String.ofList (List.replicate (w - 11) ' ')}  line  source"] ++ rows ++
    (if lean then [s!"lean: {leanTerm a}"] else [])
  "\n".intercalate lines

/-- `u2-asm`: assembles the file and prints the report, or the error. -/
def u2Asm (file lean : String) : IO UInt32 := do
  let src ← IO.FS.readFile file
  match assemble src with
  | .ok a =>
    IO.println (report a (lean == "yes"))
    return 0
  | .error e =>
    IO.eprintln s!"{file}:{e.message}"
    return 1

/-- The command of this module. -/
def commands : List Command := [
  { names := ["u2-asm"], params := [req "FILE" .str], flags := [opt "lean" "no" .str]
    help := "assemble a U2 source file (text, then data lines) and list its labels; --lean yes \
      also prints the word as a Lean term"
    run := fun a => u2Asm (a.str 0) (a.str 1) }]

end Chaitin.U2.AsmCmd
