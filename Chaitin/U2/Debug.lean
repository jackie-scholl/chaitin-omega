module

public import Std.Data.HashMap
public import Chaitin.U2.Syntax
public import Chaitin.U2.Machine
public import Chaitin.U2.Asm

/-!
# A debugger for U2

The pure part of `omega u2-dbg` (`Chaitin.U2.DbgCmd`): a session holds a program, its data and
the run so far, and `Session.command` executes one command of the debugger's prompt and returns
what it prints. Every step is `Chaitin.U2.step` from `Chaitin/U2/Machine.lean`, from
`Program.start`, so the run shown is the run the proofs are about. `step` says only `fatal`, not
why; the reason shown (`Why`) is read off the configuration and the instruction at its `pc`, but
the outcome itself is always the one `step` gives.
-/

@[expose] public section

namespace Chaitin.U2.Debug

open Chaitin.U2.Asm (regName Assembled assemble)

/-! ## Text -/

/-- `n` in binary, as a U2 constant. -/
def bin (n : Nat) : String := String.ofList (Nat.toDigits 2 n)

/-- The bits as `0`s and `1`s. -/
def bitsStr (d : List Bool) : String := String.ofList (d.map fun b => if b then '1' else '0')

/-- The name of register `r`: `a` for 0, …, `h` for 7, `aa` for 8. -/
def reg (r : Nat) : String := regName (r + 1)

/-- An operand as U2 text. -/
def argText : Arg → String
  | .reg r => reg r
  | .const k => bin k

/-- An instruction as U2 text. -/
def instrText : Instr → String
  | .eq r x t => s!"={reg r},{argText x},{reg t}"
  | .set r x => s!"&{reg r},{argText x}"
  | .add r x => s!"+{reg r},{argText x}"
  | .read r => s!"!{reg r}"
  | .halt => "%"

/-- `s` padded on the left with spaces to `w` columns. -/
def padL (w : Nat) (s : String) : String := String.ofList (List.replicate (w - s.length) ' ') ++ s

/-- `s` padded on the right with spaces to `w` columns. -/
def padR (w : Nat) (s : String) : String := s ++ String.ofList (List.replicate (w - s.length) ' ')

/-- `n` and the noun, plural unless `n = 1`. -/
def plural (n : Nat) (noun : String) : String := s!"{n} {noun}{if n == 1 then "" else "s"}"

/-- The words of a line, split at whitespace. -/
def words (s : String) : List String :=
  (String.ofList (s.toList.map fun c => if c.isWhitespace then ' ' else c)).splitOn " " |>.filter
    (· != "")

/-! ## Outcomes -/

/-- Why a step is `fatal`, read off the configuration and the instruction at its `pc`. -/
inductive Why where
  /-- `%` with `left` data bits unread. -/
  | unread (left : Nat)
  /-- `=` whose third register `t` holds `target`, a label past the `%`. -/
  | badJump (t target : Nat)
  /-- No instruction at the `pc`. -/
  | badPc
  /-- None of the above (not expected to happen). -/
  | unknown
  deriving DecidableEq, Repr

/-- The final outcome of a run. -/
inductive Final where
  | halt
  | fatal (why : Why)
  | eof
  deriving DecidableEq, Repr

/-- Why `step P c` is `fatal`. -/
def why (P : Program) (c : Config) : Why :=
  match P.body[c.pc]? with
  | none => .badPc
  | some .halt => .unread c.input.length
  | some (.eq _ _ t) => .badJump t (c.get t)
  | some _ => .unknown

/-! ## Sessions -/

/-- A debugging session: the program, the run so far and the debugger's settings. -/
structure Session where
  /-- The program. -/
  prog : Program
  /-- The text of each label. -/
  texts : Array String
  /-- The source of each label, `line N: …`, when there is a source. -/
  sources : Array (Option String)
  /-- The data. -/
  data : List Bool
  /-- How many steps `c` runs at most. -/
  fuel : Nat
  /-- The current configuration: where the run is, or, once it has ended, the configuration of
  its last step. -/
  cur : Config
  /-- The earlier configurations, most recent first: `history[0]` is the one before `cur`. -/
  history : List Config
  /-- The number of steps executed, the final one included. -/
  steps : Nat
  /-- The final outcome, once the run has one. -/
  final : Option Final
  /-- The labels with a breakpoint, in increasing order. -/
  breaks : List Nat
  /-- The last nonempty command, which an empty line repeats. -/
  last : String
  /-- The names of each label (`loop:`), `""` for none, when the source names any. -/
  names : Array String := #[]

/-- The source of a label: `line N: …`, its lines joined by ` / ` and trimmed. -/
def labelSource (l : Asm.Label) : String :=
  let trim (s : String) : String :=
    String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse
  let src := " / ".intercalate ((l.source.splitOn "\n").map trim)
  if l.pos.line == l.endPos.line then s!"line {l.pos.line}: {src}"
  else s!"lines {l.pos.line}-{l.endPos.line}: {src}"

/-- A session at the start of the run of `P` on data `d`, with these label texts and sources. -/
def Session.mk' (P : Program) (d : List Bool) (fuel : Nat) (texts : Array String)
    (sources : Array (Option String)) : Session :=
  { prog := P, texts, sources, data := d, fuel, cur := P.start d, history := [], steps := 0,
    final := none, breaks := [], last := "" }

/-- A session for a program without source: the texts are rendered from the instructions. -/
def Session.ofProgram (P : Program) (d : List Bool) (fuel : Nat) : Session :=
  Session.mk' P d fuel (P.body.map instrText) (P.body.map fun _ => none)

/-- A session for an assembled source. -/
def Session.ofAssembled (a : Assembled) (fuel : Nat) : Session :=
  let s := Session.mk' a.program a.data fuel (a.labels.map (·.text))
    (a.labels.map (some ∘ labelSource))
  if a.labels.any (!·.names.isEmpty) then { s with names := a.labels.map (Asm.nameCol ·.names) }
  else s

/-- Back at the start of the run, keeping the breakpoints. -/
def Session.restart (s : Session) : Session :=
  { s with cur := s.prog.start s.data, history := [], steps := 0, final := none }

/-- The run has ended with `f` at `cur`. -/
def Session.finish (s : Session) (f : Final) : Session :=
  { s with final := some f, steps := s.steps + 1 }

/-- One step of `Chaitin.U2.step`; no change once the run has ended. -/
def Session.step1 (s : Session) : Session :=
  if s.final.isSome then s else
  match step s.prog s.cur with
  | .next c => { s with cur := c, history := s.cur :: s.history, steps := s.steps + 1 }
  | .halt => s.finish .halt
  | .eof => s.finish .eof
  | .fatal => s.finish (.fatal (why s.prog s.cur))

/-- Up to `n` steps, stopping at a final outcome. -/
def Session.stepN : Nat → Session → Session
  | 0, s => s
  | n + 1, s => if s.final.isSome then s else stepN n s.step1

/-- One step back, if the run is past its start. -/
def Session.back1 (s : Session) : Option Session :=
  if s.final.isSome then some { s with final := none, steps := s.steps - 1 }
  else match s.history with
    | [] => none
    | c :: cs => some { s with cur := c, history := cs, steps := s.steps - 1 }

/-- Up to `n` steps back, and how many were taken. -/
def Session.backN : Nat → Session → Session × Nat
  | 0, s => (s, 0)
  | n + 1, s => match s.back1 with
    | none => (s, 0)
    | some s' => let (s'', k) := backN n s'; (s'', k + 1)

/-- Why `c` (or the trace) stopped. -/
inductive Stop where
  /-- The run has a final outcome. -/
  | final
  /-- At a breakpoint. -/
  | brk
  /-- After `fuel` steps. -/
  | fuel
  /-- The configuration repeats the one after `k` steps. -/
  | cycle (k : Nat)
  deriving DecidableEq, Repr

/-- A configuration as a key of a hash map. -/
def key (c : Config) : Nat × List Nat × List Bool := (c.pc, c.regs.toList, c.input)

/-! ## Display -/

/-- The text of label `pc`. -/
def Session.textAt (s : Session) (pc : Nat) : String := s.texts.getD pc "(no instruction)"

/-- The labels, as `0..M`. -/
def Session.labelRange (s : Session) : String := s!"0..{s.prog.body.size - 1}"

/-- The final outcome, with the reason. -/
def Session.finalText (s : Session) (f : Final) : String :=
  let pc := s.cur.pc
  let ins := s.textAt pc
  let head := fun (k : String) => s!"{k} after {plural s.steps "step"}: "
  match f with
  | .halt => head "halt" ++ s!"% at label {pc} with every data bit read"
  | .eof => head "eof" ++ s!"{ins} at label {pc} reads past the end of the data"
  | .fatal (.unread k) => head "fatal" ++
    s!"% at label {pc} with {plural k "data bit"} unread ({bitsStr s.cur.input}): a halt must read \
      the data exactly"
  | .fatal (.badJump t target) => head "fatal" ++
    s!"{ins} at label {pc} jumps to label {target} (the value of {reg t}), but the program only \
      has labels {s.labelRange}: an illegal branch"
  | .fatal .badPc => head "fatal" ++
    s!"pc {pc} is outside the program, which has labels {s.labelRange}"
  | .fatal .unknown => head "fatal" ++ s!"{ins} at label {pc} (no reason found)"

/-- The registers in one line, `a=0 b=3`. -/
def Session.regsCompact (s : Session) : String :=
  if s.cur.regs.isEmpty then "-" else
  " ".intercalate (s.cur.regs.toList.zipIdx.map fun (v, r) => s!"{reg r}={v}")

/-- The width of the instruction column. -/
def Session.textWidth (s : Session) : Nat := s.texts.foldl (fun m t => max m t.length) 11

/-- The header of the trace. -/
def Session.traceHead (s : Session) : String :=
  s!" step    pc  {padR s.textWidth "instruction"}  registers  unread data"

/-- One line of the trace: step, pc, instruction, registers, unread data. -/
def Session.traceLine (s : Session) : String :=
  let d := if s.cur.input.isEmpty then "-" else bitsStr s.cur.input
  s!"{padL 5 (toString s.steps)} {padL 5 (toString s.cur.pc)}  \
    {padR s.textWidth (s.textAt s.cur.pc)}  {padR 9 s.regsCompact}  {d}"

/-- The lines of the listing, with `>` at the pc and `*` at each breakpoint: a header, then a row
per label. -/
def Session.listingLines (s : Session) : List String :=
  let w := s.textWidth
  let nw := s.names.foldl (fun m n => max m n.length) 4
  let nameCell (n : String) : String := if s.names.isEmpty then "" else padR nw n ++ "  "
  let rows := (List.range s.prog.body.size).map fun i =>
    let m := (if i == s.cur.pc then ">" else " ") ++ (if s.breaks.contains i then "*" else " ")
    let ins := match s.sources[i]? with
      | some (some l) => padR w (s.textAt i) ++ "  " ++ l
      | _ => s.textAt i
    s!"{m} {padL 5 (toString i)}  {nameCell (s.names.getD i "")}{ins}"
  let head := if s.sources.any Option.isSome then
      s!"   label  {nameCell "name"}{padR w "instruction"}  source"
    else "   label  instruction"
  head :: rows

/-- The listing, with `>` at the pc and `*` at each breakpoint. -/
def Session.listing (s : Session) : String := "\n".intercalate s.listingLines

/-- The registers, one per line (name, value, and value in binary), then the unread data. -/
def Session.sideLines (s : Session) : List String :=
  let regs := if s.cur.regs.isEmpty then ["registers: none"] else
    s.cur.regs.toList.zipIdx.map fun (v, r) => s!"{reg r} = {v} (binary {bin v})"
  let d := match s.cur.input with
    | [] => "unread data: none"
    | d => s!"unread data: {bitsStr d} ({plural d.length "bit"})"
  regs ++ [d]

/-- The state: the step count, the pc and its instruction; the listing, with the registers and
the unread data beside it from the row of label 0 on; and the final outcome once there is one. -/
def Session.state (s : Session) : String :=
  let pc := s.cur.pc
  let head := s!"step {s.steps}  pc {pc}  {s.textAt pc}"
  let rows := s.listingLines
  let w := rows.foldl (fun m r => max m r.length) 0
  let side := "" :: s.sideLines
  let n := max rows.length side.length
  let body := (List.range n).map fun i =>
    match side.getD i "" with
    | "" => rows.getD i ""
    | r => padR w (rows.getD i "") ++ "  |  " ++ r
  let fin := match s.final with
    | some f => [s.finalText f]
    | none => []
  "\n".intercalate ([head] ++ body ++ fin)

/-- The program and its data, `program: … (3 labels, 1 register); data: 001`. -/
def Session.summary (s : Session) : String :=
  let d := if s.data.isEmpty then "none" else bitsStr s.data
  s!"program: {String.join s.texts.toList} ({plural s.prog.body.size "label"}, \
    {plural s.prog.nregs "register"}); data: {d}"

/-- The line that opens a session: the program, its data and the hint. -/
def Session.banner (s : Session) : String := s.summary ++ "; h lists the commands"

/-! ## Running -/

/-- Run from `s` for at most `n` steps: until a final outcome, a breakpoint (with `brk`), or a
configuration seen before in this run (`seen` maps each to its step count). With `trace`, the
trace lines of the configurations after the first are added to `out`. -/
def Session.runFrom (brk trace : Bool) :
    Nat → Session → Std.HashMap (Nat × List Nat × List Bool) Nat → Array String →
      Session × Stop × Array String
  | 0, s, _, out => (s, .fuel, out)
  | n + 1, s, seen, out =>
    let s := s.step1
    if s.final.isSome then (s, .final, out) else
    let out := if trace then out.push s.traceLine else out
    if brk && s.breaks.contains s.cur.pc then (s, .brk, out) else
    match seen[key s.cur]? with
    | some k => (s, .cycle k, out)
    | none => runFrom brk trace n s (seen.insert (key s.cur) s.steps) out

/-- Run with `c`: at most `fuel` steps, stopping at breakpoints. -/
def Session.cont (s : Session) : Session × Stop :=
  let (s', st, _) := Session.runFrom true false s.fuel s
    (({} : Std.HashMap _ _).insert (key s.cur) s.steps) #[]
  (s', st)

/-- Why the run stopped after `n` more steps, if it has no final outcome. -/
def Session.stopText (s : Session) (n : Nat) : Stop → String
  | .final => ""
  | .brk => s!"breakpoint at label {s.cur.pc}"
  | .fuel => s!"stopped after {plural n "step"}, the limit (--fuel {s.fuel}), without a final \
      outcome"
  | .cycle k => s!"stopped: the configuration at step {s.steps} repeats the one at step {k}, so \
      the run cycles and never halts"

/-- The trace of the whole run (at most `fuel` steps): the header, a line per configuration, and
how it ended. -/
def Session.trace (s : Session) : List String :=
  let s0 := s.restart
  let (s1, st, out) := Session.runFrom false true s.fuel s0
    (({} : Std.HashMap _ _).insert (key s0.cur) 0) #[]
  let last := match s1.final with
    | some f => s1.finalText f
    | none => s1.stopText s.fuel st
  [s0.traceHead, s0.traceLine] ++ out.toList ++ [last]

/-! ## Commands -/

/-- The help text. -/
def help : String := "\n".intercalate [
  "s [n]     step n instructions (default 1)",
  "back [n]  step back n instructions (default 1)",
  "c         continue until a breakpoint, a final outcome, a repeated configuration or --fuel steps",
  "b N       toggle a breakpoint at label N; b alone lists them",
  "p         show the state: the listing (> at the pc, * at breakpoints), registers and data",
  "l         list the program, > at the pc and * at breakpoints",
  "r         restart the run (the breakpoints stay); from a source file, first read and assemble",
  "          the file again, keeping the old program if it does not assemble",
  "h         this help",
  "q         quit",
  "An empty line repeats the last command."]

/-- What a command does: the new session, what it prints, and whether to quit. -/
structure Reply where
  /-- The session after the command. -/
  session : Session
  /-- What it prints. -/
  out : String
  /-- Whether to quit. -/
  quit : Bool := false

/-- The count of `s n` or `back n`: `1` by default. -/
def countArg (cmd : String) : List String → Except String Nat
  | [] => .ok 1
  | [n] => match n.toNat? with
    | some k => .ok k
    | none => .error s!"{cmd} takes a number of steps, not '{n}'"
  | _ => .error s!"{cmd} takes at most one number"

/-- Execute one command line. -/
def Session.exec (s : Session) : List String → Reply
  | "s" :: args => match countArg "s" args with
    | .error e => ⟨s, e, false⟩
    | .ok n =>
      if s.final.isSome then ⟨s, s!"the run has ended; back steps back, r restarts\n{s.state}", false⟩
      else let s := s.stepN n; ⟨s, s.state, false⟩
  | "back" :: args => match countArg "back" args with
    | .error e => ⟨s, e, false⟩
    | .ok n =>
      let (s', k) := s.backN n
      if k == 0 && n > 0 then ⟨s, s!"at step 0: nothing to step back to\n{s.state}", false⟩
      else ⟨s', s'.state, false⟩
  | ["c"] =>
    if s.final.isSome then ⟨s, s!"the run has ended; back steps back, r restarts\n{s.state}", false⟩
    else
      let (s', st) := s.cont
      let why := s'.stopText (s'.steps - s.steps) st
      ⟨s', (if why.isEmpty then "" else why ++ "\n") ++ s'.state, false⟩
  | ["b"] =>
    if s.breaks.isEmpty then ⟨s, "no breakpoints", false⟩
    else ⟨s, "breakpoints: " ++ ", ".intercalate (s.breaks.map fun i => s!"{i} ({s.textAt i})"),
      false⟩
  | ["b", n] => match n.toNat? with
    | none => ⟨s, s!"b takes a label, not '{n}'", false⟩
    | some i =>
      if s.prog.body.size ≤ i then
        ⟨s, s!"no label {i}: the program has labels {s.labelRange}", false⟩
      else if s.breaks.contains i then
        ⟨{ s with breaks := s.breaks.erase i }, s!"breakpoint at label {i} removed", false⟩
      else
        ⟨{ s with breaks := (i :: s.breaks).mergeSort }, s!"breakpoint at label {i}: {s.textAt i}",
          false⟩
  | ["p"] => ⟨s, s.state, false⟩
  | ["l"] => ⟨s, s.listing, false⟩
  | ["r"] => let s := s.restart; ⟨s, s!"restarted\n{s.state}", false⟩
  | ["h"] => ⟨s, help, false⟩
  | ["q"] => ⟨s, "", true⟩
  | [] => ⟨s, "", false⟩
  | ws => ⟨s, s!"unknown command '{" ".intercalate ws}'; h lists the commands", false⟩

/-- The words of the command of a line typed at the prompt, and the session that remembers it:
an empty line repeats the last command. -/
def Session.resolve (s : Session) (line : String) : Session × List String :=
  let ws := words line
  if ws.isEmpty then (s, words s.last) else ({ s with last := line }, ws)

/-- Execute a line typed at the prompt; an empty line repeats the last command. -/
def Session.command (s : Session) (line : String) : Reply :=
  let (s, ws) := s.resolve line
  s.exec ws

/-- The session of a new assembled program: at its start, with the fuel, the last command and the
breakpoints of `s` that are still labels; and the breakpoints dropped. -/
def Session.reloaded (s : Session) (a : Assembled) : Session × List Nat :=
  let s' := Session.ofAssembled a s.fuel
  let (keep, drop) := s.breaks.partition (· < s'.prog.body.size)
  ({ s' with breaks := keep, last := s.last }, drop)

/-- `r` for a session from the source file `name`, whose text is now `src`: the run restarts on
the program it assembles to, or, if it does not assemble, the old program stays and the error is
shown. -/
def Session.reload (s : Session) (name src : String) : Reply :=
  match assemble src with
  | .error e => ⟨s, s!"{name}:{e.message}\nthe file does not assemble: the old program stays, \
      as it was", false⟩
  | .ok a =>
    let (s', drop) := s.reloaded a
    let dropped := if drop.isEmpty then [] else
      [s!"breakpoints dropped, past the last label {s'.prog.body.size - 1}: \
        {", ".intercalate (drop.map toString)}"]
    ⟨s', "\n".intercalate ([s!"reloaded {name}", s'.summary] ++ dropped ++ ["restarted", s'.state]),
      false⟩

/-- The output of a script of commands, each output after `> command`, stopping at `q`. -/
def Session.script (s : Session) : List String → List String
  | [] => []
  | l :: ls =>
    let r := s.command l
    let o := s!"> {l}" :: (if r.out.isEmpty then [] else [r.out])
    if r.quit then o else o ++ r.session.script ls

/-! ## Loading -/

/-- The bits of a string of `0`s and `1`s. -/
def parseBits (what s : String) : Except String (List Bool) :=
  s.toList.mapM fun c =>
    if c == '0' then .ok false else if c == '1' then .ok true
    else .error s!"{what}: '{c}' is not a bit (only 0 and 1)"

/-- The program and data of a raw text and data, through `decode`; an error explains, from the
assembler, why the text is not a program. -/
def loadText (text data : String) : Except String (Program × List Bool) := do
  let d ← parseBits "--data" data
  if let some c := text.toList.find? (!symbols.contains ·) then
    throw s!"--text: '{c}' is not a U2 symbol (the symbols are abcdefgh+,=&!%01)"
  match decode (Text.toBits (Text.ofString text) ++ d) with
  | some pd => return pd
  | none =>
    match assemble text with
    | .error e => throw s!"--text:{e.message}"
    | .ok _ => throw "--text: decode rejects the text and data"

/-- The number of bits of `w` that `parse` reads before it fails, if it fails. -/
def failBit (w : Word) : Option Nat :=
  let rec /-- The failing bit of the rest, from parser state `s` after `k` bits. -/
    go : List Bool → BState → Nat → Option Nat
    | [], _, _ => none
    | b :: bs, s, k => match s.feedBit b with
      | none => some k
      | some s' => go bs s' (k + 1)
  go w BState.init 0

/-- The text of the complete symbols at the start of `w`. -/
def textOfBits (w : Word) (k : Nat) : String :=
  Text.toString ((List.range k).map fun i =>
    let v := (w.drop (4 * i)).take 4 |>.foldl (fun a b => 2 * a + b.toNat) 0
    (⟨v % 16, Nat.mod_lt _ (by decide)⟩ : Code))

/-- The program and data of a whole word, through `decode`; an error says where `parse` fails. -/
def loadBits (bits : String) : Except String (Program × List Bool) := do
  let w ← parseBits "--bits" bits
  match decode w with
  | some pd => return pd
  | none =>
    match failBit w with
    | some k =>
      let sym := k / 4
      let pre := textOfBits w sym
      let why := if 4 * (sym + 1) ≤ w.length then
          match assemble (textOfBits w (sym + 1)) with
          | .error e => s!": {e.kind.message}"
          | .ok _ => ""
        else ""
      throw s!"--bits: no word starting with the first {plural (k + 1) "bit"} is a program: bit \
        {k + 1} is in symbol {sym + 1} of the text, after '{pre}'{why}"
    | none =>
      throw s!"--bits: the bits end inside the program text, before its %: the text so far is \
        '{textOfBits w (w.length / 4)}'"

end Chaitin.U2.Debug
