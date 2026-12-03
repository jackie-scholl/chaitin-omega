module

public import Chaitin.Cli
public import Chaitin.U2.Debug

/-!
# `omega u2-dbg`: a debugger for U2

`omega u2-dbg FILE` assembles the source in `FILE` (`Chaitin.U2.Asm`) and runs it under the
debugger of `Chaitin.U2.Debug`, which reads commands from stdin (`h` lists them) until `q` or the
end of the input; there `r` reads and assembles the file again. Without a source, `--text` and
`--data` give the program text and the data bits, and `--bits` a whole word; both go through
`decode`. `--fuel N` bounds how many steps `c` runs at once, and `--trace yes` prints the whole run
(at most `--fuel` steps), a line per step, instead of reading commands. An error in the source or the
input prints the reason and exits with 1.
-/

@[expose] public section

namespace Chaitin.U2.DbgCmd

open Chaitin.Cli Chaitin.U2.Debug

/-- The session of the input: a source file, a text with its data, or a word. -/
def load (file text data bits : String) (fuel : Nat) : IO (Except String Session) := do
  match file.isEmpty, text.isEmpty, bits.isEmpty with
  | false, true, true =>
    if !data.isEmpty then return .error "--data goes with --text; a source file has data lines"
    let src ← IO.FS.readFile file
    return match Asm.assemble src with
      | .ok a => .ok (Session.ofAssembled a fuel)
      | .error e => .error s!"{file}:{e.message}"
  | true, false, true =>
    return (loadText text data).map fun (P, d) => Session.ofProgram P d fuel
  | true, true, false =>
    if !data.isEmpty then return .error "--data goes with --text; --bits is the whole word"
    return (loadBits bits).map fun (P, d) => Session.ofProgram P d fuel
  | _, _, _ => return .error "give exactly one of FILE, --text and --bits"

/-- `r` from the source file `file`: read it again and reload (`Session.reload`); if it cannot be
read, the old program stays. -/
def reload (s : Session) (file : String) : IO Reply := do
  match ← (IO.FS.readFile file).toBaseIO with
  | .ok src => return s.reload file src
  | .error e => return ⟨s, s!"{file}: {e}\nthe file cannot be read: the old program stays, as it \
      was", false⟩

/-- The prompt loop: a command per line of stdin, until `q` or the end of the input. With a
source file `file`, `r` reads and assembles it again. -/
def repl (file : String) (s : Session) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  IO.println s.banner
  IO.println s.state
  let mut s := s
  repeat
    stdout.putStr "(u2-dbg) "
    stdout.flush
    let line ← stdin.getLine
    if line.isEmpty then
      IO.println ""
      break
    let (s', ws) := s.resolve line
    let r ← if ws == ["r"] && !file.isEmpty then reload s' file else pure (s'.exec ws)
    unless r.out.isEmpty do IO.println r.out
    s := r.session
    if r.quit then break

/-- `u2-dbg`: loads the input, then traces the run or reads commands. -/
def u2Dbg (file text data bits : String) (fuel : Nat) (trace : String) : IO UInt32 := do
  match ← load file text data bits fuel with
  | .error e =>
    IO.eprintln s!"u2-dbg: {e}"
    return 1
  | .ok s =>
    if trace == "yes" then
      IO.println s.banner
      for l in s.trace do IO.println l
    else repl file s
    return 0

/-- The command of this module. -/
def commands : List Command := [
  { names := ["u2-dbg"], params := [opt "FILE" "" .str]
    flags := [opt "text" "" .str, opt "data" "" .str, opt "bits" "" .str, opt "fuel" "10000",
      opt "trace" "no" .str]
    help := "debug a U2 program: a source file, or --text with --data, or a whole word --bits; \
      reads commands from stdin (h lists them), and --fuel bounds the steps of c; --trace yes \
      prints a line per step instead"
    run := fun a => u2Dbg (a.str 0) (a.str 1) (a.str 2) (a.str 3) (a.nat 4) (a.str 5) }]

end Chaitin.U2.DbgCmd
