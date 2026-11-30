import Certificates.Examples
import Certificates.Paper
import Chaitin.U2.ParRun
import Chaitin.U2.CountCorrect
import Chaitin.U2.Universal.Iff
import Chaitin.U2.Universal.Acceptable
import Chaitin.U2.Random.MartinLof
import Chaitin.U2.Random.Corollaries
import Chaitin.Computability.Measure

/-!
# The headline results, for an auditor

This module restates what the project proves, for someone who wants to check the claims without
reading the proofs. It defines nothing and proves nothing new: each `example` repeats the
statement of a headline theorem with the project's definitions unfolded as far as is practical,
and Lean checks that the theorem proves it. Each definition the statements use is printed by
`#print`, pinned by `#guard_msgs`, so the text below is what Lean elaborates. Each theorem's
axioms are pinned too: the standard three (`propext`, `Classical.choice`, `Quot.sound`), plus,
for a computed certificate, the one axiom that its `native_decide` call adds.

What remains to be trusted is the definition of the machine in `Chaitin/U2/Syntax.lean` and
`Chaitin/U2/Machine.lean`, against Calude and Dinneen's description, all printed below under
"The machine": the parser `decode` (`parse`, `BState.feedBit`, `BState.feedProg`, `viable`,
`feed`, `PState.start`, `opOf`, `Op.slots`, `finishTok`, `PState.close`, `Op.build`,
`PState.finish`), the run `run` (`Program.start`, `step`, `exec`, `Config.get`, `Config.put`,
`Config.val`, `Config.adv`) and their types; and Mathlib's definitions of `tsum`, `Partrec`,
`REPred` and the measure.
-/

open scoped ENNReal

namespace Chaitin.Statements

open Chaitin Chaitin.AIT Chaitin.Random Chaitin.U2 Chaitin.U2.Universal Chaitin.Compile

/-! ## Ω_U2 -/

/--
info: def Chaitin.U2.Ω_U2 : ℝ≥0∞ :=
tailOf Halts []
-/
#guard_msgs in
#print Ω_U2

/--
info: def Chaitin.tailOf : (List Bool → Prop) → List Bool → ℝ≥0∞ :=
fun S p ↦ ∑' (u : List Bool), if S (p ++ u) then weight (p ++ u) else 0
-/
#guard_msgs in
#print tailOf

/--
info: def Chaitin.weight : List Bool → ℝ≥0∞ :=
fun w ↦ 2⁻¹ ^ w.length
-/
#guard_msgs in
#print weight

/--
info: def Chaitin.U2.Halts : Word → Prop :=
fun w ↦ ∃ P d, decode w = some (P, d) ∧ ∃ n, run P n (P.start d) = Result.halt
-/
#guard_msgs in
#print Halts

/-! ### The machine

The definitions that `Halts` depends on, from `Chaitin/U2/Syntax.lean` and
`Chaitin/U2/Machine.lean`: the types, the parser `decode` and the run `run`. -/

/--
info: @[reducible] def Chaitin.U2.Word : Type :=
List Bool
-/
#guard_msgs in
#print Word

/--
info: @[reducible] def Chaitin.U2.Code : Type :=
Fin 16
-/
#guard_msgs in
#print Code

/--
info: inductive Chaitin.U2.Tok : Type
number of parameters: 0
constructors:
Chaitin.U2.Tok.none : Tok
Chaitin.U2.Tok.name : ℕ → Tok
Chaitin.U2.Tok.num : ℕ → Bool → Tok
-/
#guard_msgs in
#print Tok

/--
info: inductive Chaitin.U2.Op : Type
number of parameters: 0
constructors:
Chaitin.U2.Op.eq : Op
Chaitin.U2.Op.set : Op
Chaitin.U2.Op.add : Op
Chaitin.U2.Op.read : Op
-/
#guard_msgs in
#print Op

/--
info: inductive Chaitin.U2.Arg : Type
number of parameters: 0
constructors:
Chaitin.U2.Arg.reg : ℕ → Arg
Chaitin.U2.Arg.const : ℕ → Arg
-/
#guard_msgs in
#print Arg

/--
info: inductive Chaitin.U2.Instr : Type
number of parameters: 0
constructors:
Chaitin.U2.Instr.eq : ℕ → Arg → ℕ → Instr
Chaitin.U2.Instr.set : ℕ → Arg → Instr
Chaitin.U2.Instr.add : ℕ → Arg → Instr
Chaitin.U2.Instr.read : ℕ → Instr
Chaitin.U2.Instr.halt : Instr
-/
#guard_msgs in
#print Instr

/--
info: inductive Chaitin.U2.Mode : Type
number of parameters: 0
constructors:
Chaitin.U2.Mode.idle : Mode
Chaitin.U2.Mode.ops : Op → List Arg → Tok → Mode
Chaitin.U2.Mode.data : List Bool → Mode
-/
#guard_msgs in
#print Mode

/--
info: structure Chaitin.U2.PState : Type
number of parameters: 0
fields:
  Chaitin.U2.PState.done : List Instr
  Chaitin.U2.PState.nregs : ℕ
  Chaitin.U2.PState.mode : Mode
constructor:
  Chaitin.U2.PState.mk (done : List Instr) (nregs : ℕ) (mode : Mode) : PState
-/
#guard_msgs in
#print PState

/--
info: structure Chaitin.U2.BState : Type
number of parameters: 0
fields:
  Chaitin.U2.BState.ps : PState
  Chaitin.U2.BState.n : ℕ
  Chaitin.U2.BState.acc : ℕ
constructor:
  Chaitin.U2.BState.mk (ps : PState) (n acc : ℕ) : BState
-/
#guard_msgs in
#print BState

/--
info: structure Chaitin.U2.Program : Type
number of parameters: 0
fields:
  Chaitin.U2.Program.body : Array Instr
  Chaitin.U2.Program.nregs : ℕ
constructor:
  Chaitin.U2.Program.mk (body : Array Instr) (nregs : ℕ) : Program
-/
#guard_msgs in
#print Program

/--
info: structure Chaitin.U2.Config : Type
number of parameters: 0
fields:
  Chaitin.U2.Config.pc : ℕ
  Chaitin.U2.Config.regs : Array ℕ
  Chaitin.U2.Config.input : List Bool
constructor:
  Chaitin.U2.Config.mk (pc : ℕ) (regs : Array ℕ) (input : List Bool) : Config
-/
#guard_msgs in
#print Config

/--
info: inductive Chaitin.U2.Result : Type
number of parameters: 0
constructors:
Chaitin.U2.Result.next : Config → Result
Chaitin.U2.Result.halt : Result
Chaitin.U2.Result.fatal : Result
Chaitin.U2.Result.eof : Result
-/
#guard_msgs in
#print Result

/-! The parser: `decode` feeds the bits four at a time (`BState`) to the parser of symbols
(`feed`), and the data bits after `%` as they come. -/

/--
info: def Chaitin.U2.decode : Word → Option (Program × List Bool) :=
fun w ↦ (parse w).bind fun x ↦ x.ps.finish
-/
#guard_msgs in
#print decode

/--
info: def Chaitin.U2.parse : Word → Option BState :=
fun w ↦ List.foldlM BState.feedBit BState.init w
-/
#guard_msgs in
#print parse

/--
info: def Chaitin.U2.BState.init : BState :=
{ ps := PState.init, n := 0, acc := 0 }
-/
#guard_msgs in
#print BState.init

/--
info: def Chaitin.U2.BState.feedBit : BState → Bool → Option BState :=
fun s b ↦
  match s.ps.mode with
  | Mode.data bits =>
    some
      {
        ps :=
          have __src := s.ps;
          { done := __src.done, nregs := __src.nregs, mode := Mode.data (bits ++ [b]) },
        n := s.n, acc := s.acc }
  | x => s.feedProg b
-/
#guard_msgs in
#print BState.feedBit

/--
info: def Chaitin.U2.BState.feedProg : BState → Bool → Option BState :=
fun s b ↦
  if s.n + 1 < 4 then
    if viable s.ps (s.n + 1) (2 * s.acc + b.toNat) = true then
      some { ps := s.ps, n := s.n + 1, acc := 2 * s.acc + b.toNat }
    else none
  else
    if h : 2 * s.acc + b.toNat < 16 then
      Option.map (fun x ↦ { ps := x, n := 0, acc := 0 }) (feed s.ps ⟨2 * s.acc + b.toNat, h⟩)
    else none
-/
#guard_msgs in
#print BState.feedProg

/--
info: def Chaitin.U2.viable : PState → ℕ → ℕ → Bool :=
fun s n acc ↦ (List.finRange 16).any fun c ↦ ↑c >>> (4 - n) == acc && (feed s c).isSome
-/
#guard_msgs in
#print viable

/--
info: def Chaitin.U2.feed : PState → Code → Option PState :=
fun s c ↦
  match s.mode with
  | Mode.data bits => none
  | Mode.idle => s.start c
  | Mode.ops op args tok =>
    have constOk := op.slots[args.length]?.getD false;
    if ↑c < 8 then
      have v :=
        match tok with
        | Tok.none => some (↑c + 1)
        | Tok.name v => some (8 * v + ↑c + 1)
        | Tok.num n zero => none;
      match v with
      | some v =>
        if v ≤ s.nregs + 1 then some { done := s.done, nregs := s.nregs, mode := Mode.ops op args (Tok.name v) }
        else none
      | none => none
    else
      if ↑c = 14 ∨ ↑c = 15 then
        have d := ↑c - 14;
        if (!constOk) = true then none
        else
          match tok with
          | Tok.none => some { done := s.done, nregs := s.nregs, mode := Mode.ops op args (Tok.num d (d == 0)) }
          | Tok.num n z =>
            if z = true then none
            else some { done := s.done, nregs := s.nregs, mode := Mode.ops op args (Tok.num (2 * n + d) false) }
          | Tok.name v => none
      else
        if ↑c = 9 then
          match finishTok s.nregs tok with
          | some (a, n) =>
            if args.length + 1 < op.slots.length then
              some { done := s.done, nregs := n, mode := Mode.ops op (args ++ [a]) Tok.none }
            else none
          | none => none
        else do
          let s' ← s.close
          s'.start c
-/
#guard_msgs in
#print feed

/--
info: def Chaitin.U2.PState.init : PState :=
{ done := [], nregs := 0, mode := Mode.idle }
-/
#guard_msgs in
#print PState.init

/--
info: def Chaitin.U2.PState.start : PState → Code → Option PState :=
fun s c ↦
  if ↑c = 13 then some { done := Instr.halt :: s.done, nregs := s.nregs, mode := Mode.data [] }
  else Option.map (fun op ↦ { done := s.done, nregs := s.nregs, mode := Mode.ops op [] Tok.none }) (opOf c)
-/
#guard_msgs in
#print PState.start

/--
info: def Chaitin.U2.opOf : Code → Option Op :=
fun c ↦
  match ↑c with
  | 10 => some Op.eq
  | 11 => some Op.set
  | 8 => some Op.add
  | 12 => some Op.read
  | x => none
-/
#guard_msgs in
#print opOf

/--
info: def Chaitin.U2.Op.slots : Op → List Bool :=
fun x ↦
  match x with
  | Op.eq => [false, true, false]
  | Op.set => [false, true]
  | Op.add => [false, true]
  | Op.read => [false]
-/
#guard_msgs in
#print Op.slots

/--
info: def Chaitin.U2.finishTok : ℕ → Tok → Option (Arg × ℕ) :=
fun nregs x ↦
  match x with
  | Tok.none => none
  | Tok.name v => some (Arg.reg (v - 1), if v = nregs + 1 then nregs + 1 else nregs)
  | Tok.num n zero => some (Arg.const n, nregs)
-/
#guard_msgs in
#print finishTok

/--
info: def Chaitin.U2.PState.close : PState → Option PState :=
fun s ↦
  match s.mode with
  | Mode.ops op args tok => do
    let __x ← finishTok s.nregs tok
    match __x with
      | (a, n) => do
        let i ← op.build (args ++ [a])
        some { done := i :: s.done, nregs := n, mode := Mode.idle }
  | x => none
-/
#guard_msgs in
#print PState.close

/--
info: def Chaitin.U2.Op.build : Op → List Arg → Option Instr :=
fun x x_1 ↦
  match x, x_1 with
  | Op.eq, [Arg.reg r, x, Arg.reg t] => some (Instr.eq r x t)
  | Op.set, [Arg.reg r, x] => some (Instr.set r x)
  | Op.add, [Arg.reg r, x] => some (Instr.add r x)
  | Op.read, [Arg.reg r] => some (Instr.read r)
  | x, x_2 => none
-/
#guard_msgs in
#print Op.build

/--
info: def Chaitin.U2.PState.finish : PState → Option (Program × List Bool) :=
fun s ↦
  match s.mode with
  | Mode.data bits => some ({ body := s.done.reverse.toArray, nregs := s.nregs }, bits)
  | x => none
-/
#guard_msgs in
#print PState.finish

/-! The run: `run P n` makes at most `n` steps of `step`. -/

example (P : Program) (c : Config) : run P 0 c = .next c := rfl

example (P : Program) (n : ℕ) (c : Config) :
    run P (n + 1) c = match step P c with
      | .next c' => run P n c'
      | r => r := rfl

/--
info: def Chaitin.U2.Program.start : Program → List Bool → Config :=
fun P d ↦ { pc := 0, regs := Array.replicate P.nregs 0, input := d }
-/
#guard_msgs in
#print Program.start

/--
info: def Chaitin.U2.step : Program → Config → Result :=
fun P c ↦
  match P.body[c.pc]? with
  | none => Result.fatal
  | some i => exec P i c
-/
#guard_msgs in
#print step

/--
info: def Chaitin.U2.exec : Program → Instr → Config → Result :=
fun P i c ↦
  match i with
  | Instr.eq r x t =>
    if c.get r = c.val x then
      if c.get t < P.body.size then Result.next { pc := c.get t, regs := c.regs, input := c.input } else Result.fatal
    else Result.next c.adv
  | Instr.set r x => Result.next (c.put r (c.val x)).adv
  | Instr.add r x => Result.next (c.put r (c.get r + c.val x)).adv
  | Instr.read r =>
    match c.input with
    | [] => Result.eof
    | b :: bs =>
      Result.next
        (have __src := (c.put r b.toNat).adv;
        { pc := __src.pc, regs := __src.regs, input := bs })
  | Instr.halt => if c.input = [] then Result.halt else Result.fatal
-/
#guard_msgs in
#print exec

/--
info: def Chaitin.U2.Config.get : Config → ℕ → ℕ :=
fun c r ↦ c.regs.getD r 0
-/
#guard_msgs in
#print Config.get

/--
info: def Chaitin.U2.Config.put : Config → ℕ → ℕ → Config :=
fun c r v ↦ { pc := c.pc, regs := c.regs.setIfInBounds r v, input := c.input }
-/
#guard_msgs in
#print Config.put

/--
info: def Chaitin.U2.Config.val : Config → Arg → ℕ :=
fun c x ↦
  match x with
  | Arg.reg r => c.get r
  | Arg.const k => k
-/
#guard_msgs in
#print Config.val

/--
info: def Chaitin.U2.Config.adv : Config → Config :=
fun c ↦ { pc := c.pc + 1, regs := c.regs, input := c.input }
-/
#guard_msgs in
#print Config.adv

open Classical in
/-- `Ω_U2` is the sum of `2^{-|w|}` over the words `w` on which U2 halts. -/
example : Ω_U2 = ∑' w : List Bool, if Halts w then (2⁻¹ : ℝ≥0∞) ^ w.length else 0 := rfl

/-! ### Table 2 of the paper, on `Halts`

The number of words of each length from 0 to 32 bits on which U2 halts is the one Table 2 of
Calude & Dinneen (2007) gives, and the halting words of 20, 24 and 28 bits are exactly the 8, 4
and 10 listed. `u2!"…"` is the bit string of the text spelled by the string,
`Text.toBits (Text.ofString "…")`, 4 bits per symbol. -/

/--
info: def Chaitin.U2.Text.toBits : Text → Word :=
fun t ↦ List.flatMap Code.toBits t
-/
#guard_msgs in
#print Text.toBits

/--
info: def Chaitin.U2.Code.toBits : Code → Word :=
fun c ↦ List.map (fun i ↦ (↑c).testBit i) (List.range 4).reverse
-/
#guard_msgs in
#print Code.toBits

/--
info: def Chaitin.U2.Text.ofString : String → Text :=
fun s ↦ List.map Code.ofChar s.toList
-/
#guard_msgs in
#print Text.ofString

/--
info: def Chaitin.U2.Code.ofChar : Char → Code :=
fun c ↦
  match List.idxOf? c symbols with
  | some i => ⟨i % 16, ⋯⟩
  | none => 0
-/
#guard_msgs in
#print Code.ofChar

/--
info: def Chaitin.U2.symbols : List Char :=
"abcdefgh+,=&!%01".toList
-/
#guard_msgs in
#print symbols

example :
    (List.range 33).map (fun L => {w : Word | w.length = L ∧ Halts w}.ncard) =
      [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0, 4, 0, 0, 0, 10,
        72, 0, 40, 20] :=
  halts_table2_counts

example :
    let L := [u2!"+a,a%", u2!"+a,b%", u2!"+a,0%", u2!"+a,1%", u2!"&a,a%", u2!"&a,b%",
      u2!"&a,0%", u2!"&a,1%"]
    L.Nodup ∧ ∀ w, w.length = 20 ∧ Halts w ↔ w ∈ L :=
  halts_table2_20

example :
    let L := [u2!"+a,10%", u2!"+a,11%", u2!"&a,10%", u2!"&a,11%"]
    L.Nodup ∧ ∀ w, w.length = 24 ∧ Halts w ↔ w ∈ L :=
  halts_table2_24

example :
    let L := [u2!"+a,100%", u2!"+a,101%", u2!"+a,110%", u2!"+a,111%", u2!"=a,1,a%",
      u2!"=a,1,b%", u2!"&a,100%", u2!"&a,101%", u2!"&a,110%", u2!"&a,111%"]
    L.Nodup ∧ ∀ w, w.length = 28 ∧ Halts w ↔ w ∈ L :=
  halts_table2_28

/--
info: 'Chaitin.U2.halts_table2_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms halts_table2_counts

/--
info: 'Chaitin.U2.halts_table2_20' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms halts_table2_20

/--
info: 'Chaitin.U2.halts_table2_24' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms halts_table2_24

/--
info: 'Chaitin.U2.halts_table2_28' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms halts_table2_28

/-! ### Table 2 and the partial sums of §6, up to 61 bits

`u2Paper` is Table 2 and `paperLines` the lines of §6, as printed, in `Chaitin/U2/Paper.lean`.
Both certificates rest on one `native_decide` evaluation of `countU2 61 10000`. -/

/--
info: def Chaitin.U2.paperLine : ℕ → List Char :=
fun k ↦ (paperLines.getD k "").toList
-/
#guard_msgs in
#print paperLine

example : binValue [] = 0 := rfl

example (c : Char) (s : List Char) :
    binValue (c :: s) = ((if c = '1' then 1 else 0) + binValue s) / 2 := rfl

example {L : ℕ} (hL : L ≤ 61) : {w : Word | w.length = L ∧ Halts w}.ncard = u2Paper.getD L 0 :=
  halts_counts_61 hL

example {k : ℕ} (hk : k ≤ 61) :
    (paperLine k).length = k ∧ (paperLine k).all (fun c => c = '0' || c = '1') ∧
      binValue (paperLine k) =
        ∑ L ∈ Finset.range (k + 1), ({w : Word | w.length = L ∧ Halts w}.ncard : ℚ) / 2 ^ L :=
  paper_partial_sums hk

/--
info: 'Chaitin.U2.paper_partial_sums' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 countU2_61._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms paper_partial_sums

/-! ### The counts of `omega u2-table`

`countU2 R fuel` is the proved counter that `omega u2-table` runs. When it reports no undecided
run, its counts are the numbers of halting words of each length up to `R` bits; otherwise every
length below the first undecided one (`Counts.exactBelow`, which `u2-table` prints) is exact. Its
`maxEqs` is then the most executions of `=` (`eqsRun`) in the run of a halting word (`HaltEqs`).
The dead check it uses, `aDead`, is sound. -/

example {R fuel : ℕ} (h : (countU2 R fuel).unknown.all (· == 0) = true) :
    (countU2 R fuel).halts.toList =
      (List.range (R + 1)).map fun L => {w : Word | w.length = L ∧ Halts w}.ncard :=
  countU2_halts h

example {R fuel L : ℕ} (hL : L ≤ R) (h : L < (countU2 R fuel).exactBelow) :
    (countU2 R fuel).halts.getD L 0 = {w : Word | w.length = L ∧ Halts w}.ncard :=
  countU2_exactBelow hL h

/--
info: def Chaitin.U2.eqAt : Program → Config → ℕ :=
fun P c ↦
  match P.body[c.pc]? with
  | some (Instr.eq r x t) => 1
  | x => 0
-/
#guard_msgs in
#print eqAt

/-! `eqsRun P n c` counts the executions of `=` among the first `n` steps of the run. -/

example (P : Program) (c : Config) : eqsRun P 0 c = 0 := rfl

example (P : Program) (n : ℕ) (c : Config) :
    eqsRun P (n + 1) c = match step P c with
      | .next c' => eqAt P c + eqsRun P n c'
      | _ => 0 := rfl

/--
info: def Chaitin.U2.HaltEqs : Word → ℕ → Prop :=
fun w e ↦ ∃ P d n, decode w = some (P, d) ∧ run P n (P.start d) = Result.halt ∧ eqsRun P n (P.start d) = e
-/
#guard_msgs in
#print HaltEqs

example {R fuel L : ℕ} (hL : L ≤ R) (hu : ∀ k ≤ L, (countU2 R fuel).unknown.getD k 0 = 0) :
    (∀ w e, w.length ≤ L → HaltEqs w e → e ≤ (countU2 R fuel).maxEqs) ∧
      ((countU2 R fuel).maxEqs = 0 ∨
        ∃ w, w.length ≤ R ∧ HaltEqs w (countU2 R fuel).maxEqs) :=
  countU2_maxEqs hL hu

example {w : Word} {e e' : ℕ} (h : HaltEqs w e) (h' : HaltEqs w e') : e = e' := h.unique h'

example {P : Program} {budget pc : ℕ} {regs : Array ℕ} (h : aDead P budget pc regs = true)
    (input : List Bool) (m : ℕ) : run P m ⟨pc, regs, input⟩ ≠ .halt :=
  aDead_sound h input m

/--
info: 'Chaitin.U2.countU2_halts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms countU2_halts

/--
info: 'Chaitin.U2.countU2_exactBelow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms countU2_exactBelow

/--
info: 'Chaitin.U2.countU2_maxEqs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms countU2_maxEqs

/--
info: 'Chaitin.U2.aDead_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms aDead_sound

/-! ## Bounds -/

/-- The bounds functions are sound: whatever `u2JobsFrom` returns gives a lower and an upper
bound on `Ω_U2`. -/
example {fuel E Ed R : ℕ} {splits : List (List ℕ)} {t : Weights} {lo hi : ℕ}
    (h : u2JobsFrom fuel E Ed R splits 0 = t) (hlo : t.lo potD = lo) (hhi : t.hi potD = hi) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R :=
  Ω_U2_bounds_jobs h hlo hhi

/-- info: 'Chaitin.U2.Ω_U2_bounds_jobs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ω_U2_bounds_jobs

/-- What `omega u2-run` computes, `u2RunValue` (`Chaitin.U2.ParRun`: the jobs valued in parallel
tasks), has the weights of `u2JobsFrom … 0`, so the bounds it prints are those above. -/
example (fuel E Ed R : ℕ) (splits : List (List ℕ)) :
    (u2RunValue fuel E Ed R splits).weights = u2JobsFrom fuel E Ed R splits 0 :=
  u2RunValue_eq fuel E Ed R splits

/-- info: 'Chaitin.U2.u2RunValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms u2RunValue_eq

/-- A certificate checked by the kernel alone (`decide +kernel`): no axiom beyond the standard
three. -/
example : (65800 : ℝ≥0∞) / 2 ^ 20 ≤ Ω_U2 ∧ Ω_U2 ≤ 65858 / 2 ^ 20 :=
  Ω_U2_bounds_plain_20

/--
info: 'Chaitin.U2.Ω_U2_bounds_plain_20' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_plain_20

open Classical in
/-- The deepest certificate of the default build. -/
example :
    (4521910968407822 : ℝ≥0∞) / 2 ^ 56 ≤
        ∑' w : List Bool, (if Halts w then (2⁻¹ : ℝ≥0∞) ^ w.length else 0) ∧
      ∑' w : List Bool, (if Halts w then (2⁻¹ : ℝ≥0∞) ^ w.length else 0) ≤
        (4521910968410092 : ℝ≥0∞) / 2 ^ 56 :=
  Ω_U2_bounds_56

/--
info: 'Chaitin.U2.Ω_U2_bounds_56' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Ω_U2_bounds_56._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Ω_U2_bounds_56

/--
info: def Chaitin.binBit : ℝ≥0∞ → ℕ → Bool :=
fun x n ↦ decide (binFloor x (n + 1) % 2 = 1)
-/
#guard_msgs in
#print binBit

/--
info: def Chaitin.binFloor : ℝ≥0∞ → ℕ → ℕ :=
fun x n ↦ ⌊x.toReal * 2 ^ n⌋₊
-/
#guard_msgs in
#print binFloor

/-- The first 44 bits of `Ω_U2`, bit `n` being `⌊2^{n+1} Ω_U2⌋ mod 2`. -/
example : (List.range 44).map (fun n => decide (⌊Ω_U2.toReal * 2 ^ (n + 1)⌋₊ % 2 = 1)) =
    [false, false, false, true, false, false, false, false, false, false, false, true, false,
      false, false, false, true, false, true, false, false, true, true, true, false, true, true,
      true, false, false, false, false, true, true, true, true, true, false, true, false, false,
      true, false, true] :=
  Ω_U2_pre_44.trans (by decide)

/--
info: 'Chaitin.U2.Ω_U2_pre_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Ω_U2_bounds_56._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms Ω_U2_pre_44

/-! ## Universality -/

/--
info: def Chaitin.U2.HaltsWith : Word → ℕ → Prop :=
fun w y ↦
  ∃ P d, decode w = some (P, d) ∧ ∃ n c, run P n (P.start d) = Result.next c ∧ step P c = Result.halt ∧ c.get 0 = y
-/
#guard_msgs in
#print HaltsWith

/-- `Uf`, U2 as a partial function, is defined exactly on the words on which U2 halts. -/
example (w : List Bool) : (Uf w).Dom ↔ Halts w := dom_Uf

/-- Its value is register `a` at the halt. -/
example (w : List Bool) (m : ℕ) : m ∈ Uf w ↔ HaltsWith w m := mem_Uf

/--
info: def Chaitin.AIT.haltingProb.{u_1} : {β : Type u_1} → (List Bool →. β) → ℝ≥0∞ :=
fun {β} M ↦ ∑' (w : List Bool), if (M w).Dom then weight w else 0
-/
#guard_msgs in
#print haltingProb

/-- The halting probability of `Uf` as a partial function is `Ω_U2`. -/
example : haltingProb Uf = Ω_U2 := haltingProb_Uf

/-- U2 is a universal Turing machine: the functions computed by U2 texts, with the argument
encoded by `encIn` as data, are exactly the partial computable functions. -/
example (g : ℕ →. ℕ) :
    Partrec g ↔ ∃ t : Text, ∀ n : ℕ, Uf (t.toBits ++ encIn n) = g n := by
  rw [turing_universal_iff]
  exact ⟨fun ⟨t, h⟩ => ⟨t, congrFun h⟩, fun ⟨t, h⟩ => ⟨t, funext h⟩⟩

/--
info: 'Chaitin.U2.Universal.turing_universal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms turing_universal_iff

/-- U2 is a universal prefix-free machine: the machines that U2 runs after a text are exactly
the partial computable functions with a prefix-free domain. -/
example (C : List Bool →. ℕ) :
    (Partrec C ∧ ∀ u v, (C u).Dom → (C (u ++ v)).Dom → v = []) ↔
      ∃ σ : Text, ∀ x : List Bool, Uf (σ.toBits ++ x) = C x :=
  ait_universal_iff C

/--
info: 'Chaitin.U2.Universal.ait_universal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ait_universal_iff

/-- U2's texts are an acceptable numbering: primitive recursive translations go both ways
between Mathlib's codes `Nat.Partrec.Code` and U2 texts, preserving the function computed. -/
example :
    (∃ comp : Nat.Partrec.Code → Text, Primrec comp ∧
        ∀ c, (fun n => Uf ((comp c).toBits ++ encIn n)) = c.eval) ∧
      ∃ dec : Text → Nat.Partrec.Code, Primrec dec ∧
        ∀ t, (dec t).eval = fun n => Uf (t.toBits ++ encIn n) :=
  acceptable

/--
info: 'Chaitin.U2.Universal.acceptable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms acceptable

/--
info: def Chaitin.AIT.prefixComplexity.{u_1} : {β : Type u_1} → (List Bool →. β) → β → ℕ∞ :=
fun {β} V y ↦ ⨅ w, ⨅ (_ : y ∈ V w), ↑w.length
-/
#guard_msgs in
#print prefixComplexity

/-- The invariance theorem: the prefix complexity on U2 is at most that on any prefix-free
machine plus a constant. -/
example (C : List Bool →. ℕ) (hC : Partrec C) (hpf : ∀ u v, (C u).Dom → (C (u ++ v)).Dom → v = []) :
    ∃ σ : Text, ∀ y, K Uf y ≤ K C y + 4 * σ.length :=
  K_invariance C hC hpf

/--
info: 'Chaitin.U2.Universal.K_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms K_invariance

/-! ## Randomness -/

/-- Chaitin's theorem: the first `n` bits of `Ω_U2` have prefix complexity at least `n - c`. -/
example : ∃ c : ℕ, ∀ n : ℕ,
    (n : ℕ∞) ≤ K Uf (Encodable.encode ((List.range n).map (binBit Ω_U2))) + c :=
  exists_le_K_binPrefix_Ω_U2_add

/--
info: 'Chaitin.U2.exists_le_K_binPrefix_Ω_U2_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_le_K_binPrefix_Ω_U2_add

/--
info: structure Chaitin.Random.MLTest : Type
number of parameters: 0
fields:
  Chaitin.Random.MLTest.V : ℕ → List Bool → Prop
  Chaitin.Random.MLTest.re : REPred fun p ↦ self.V p.1 p.2
  Chaitin.Random.MLTest.small : ∀ (k : ℕ), coverMeasure (self.V k) ≤ 2⁻¹ ^ k
constructor:
  Chaitin.Random.MLTest.mk (V : ℕ → List Bool → Prop) (re : REPred fun p ↦ V p.1 p.2)
    (small : ∀ (k : ℕ), coverMeasure (V k) ≤ 2⁻¹ ^ k) : MLTest
-/
#guard_msgs in
#print MLTest

/--
info: def Chaitin.Random.coverMeasure : (List Bool → Prop) → ℝ≥0∞ :=
fun S ↦ ∑' (w : List Bool), if MinimalPrefix S w then weight w else 0
-/
#guard_msgs in
#print coverMeasure

/--
info: def Chaitin.Random.MinimalPrefix : (List Bool → Prop) → List Bool → Prop :=
fun S w ↦ S w ∧ ∀ (u v : List Bool), u ++ v = w → v ≠ [] → ¬S u
-/
#guard_msgs in
#print MinimalPrefix

/--
info: def Chaitin.Random.cantor : MeasureTheory.Measure (ℕ → Bool) :=
MeasureTheory.Measure.infinitePi fun x ↦ coin
-/
#guard_msgs in
#print cantor

/--
info: def Chaitin.Random.coin : MeasureTheory.Measure Bool :=
ProbabilityTheory.uniformOn Set.univ
-/
#guard_msgs in
#print coin

/-- The measure of a test's level is the fair-coin measure of the sequences it covers. -/
example (S : List Bool → Prop) :
    coverMeasure S = cantor {x | ∃ n, S ((List.range n).map x)} :=
  coverMeasure_eq S

/-- `Ω_U2` is Martin-Löf random: its bits pass every Martin-Löf test. -/
example : ∀ T : MLTest, ∃ k, ∀ n, ¬ T.V k ((List.range n).map (binBit Ω_U2)) :=
  mlRandom_binBit_Ω_U2

/--
info: 'Chaitin.U2.mlRandom_binBit_Ω_U2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mlRandom_binBit_Ω_U2

/-- The same in the textbook form, against the fair-coin measure: for every uniformly c.e.
family of open sets `Vₖ` of measure at most `2^{-k}`, the bits of `Ω_U2` are outside some `Vₖ`. -/
example (V : ℕ → List Bool → Prop) (re : REPred fun p : ℕ × List Bool => V p.1 p.2)
    (small : ∀ k, cantor {x | ∃ n, V k ((List.range n).map x)} ≤ 2⁻¹ ^ k) :
    (fun n => binBit Ω_U2 n) ∉ ⋂ k, {x | ∃ n, V k ((List.range n).map x)} :=
  mlRandom_binBit_Ω_U2_cantor V re small

/--
info: 'Chaitin.U2.mlRandom_binBit_Ω_U2_cantor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mlRandom_binBit_Ω_U2_cantor

/-- The Levin–Schnorr theorem for U2: a sequence is Martin-Löf random exactly when the prefix
complexity of its first `n` bits is at least `n - c`. -/
example {x : ℕ → Bool} : (∀ T : MLTest, ∃ k, ∀ n, ¬ T.V k ((List.range n).map x)) ↔
    ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K Uf (Encodable.encode ((List.range n).map x)) + c :=
  mlRandom_iff_K

/--
info: 'Chaitin.U2.mlRandom_iff_K' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mlRandom_iff_K

/-- `Ω_U2` is positive, its bits are not computable, and it is irrational, so in particular not
dyadic: its binary expansion is unique. -/
example : 0 < Ω_U2 := Ω_U2_pos

example : ¬ Computable (binBit Ω_U2) := binBit_Ω_U2_not_computable

example : Irrational Ω_U2.toReal := Ω_U2_irrational

example (m k : ℕ) : Ω_U2 ≠ (m : ℝ≥0∞) / 2 ^ k := Ω_U2_ne_dyadic m k

/--
info: 'Chaitin.U2.Ω_U2_irrational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ω_U2_irrational

/-- `binBit Ω_U2` is the only bit sequence whose binary value is `Ω_U2`. -/
example {b : ℕ → Bool} (h : (∑' n, if b n then (2⁻¹ : ℝ≥0∞) ^ (n + 1) else 0) = Ω_U2) :
    b = binBit Ω_U2 :=
  eq_binBit_Ω_U2_of_bitsValue h

/--
info: 'Chaitin.U2.eq_binBit_Ω_U2_of_bitsValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eq_binBit_Ω_U2_of_bitsValue

/-- The Kraft–Chaitin theorem: a primitive recursive list of requests `(d, y)` of total weight
at most `1` is met by a partial computable prefix-free machine, up to one bit. -/
example {ι : Type} [Primcodable ι] {req : ι → Option (ℕ × ℕ)} (hreq : Primrec req)
    (hW : ∑' i, (req i).elim 0 (fun p => (2⁻¹ : ℝ≥0∞) ^ p.1) ≤ 1) :
    ∃ C : List Bool →. ℕ, Partrec C ∧ (∀ u v, (C u).Dom → (C (u ++ v)).Dom → v = []) ∧
      ∀ i d y, req i = some (d, y) → K C y ≤ (d + 1 : ℕ) :=
  exists_kraftChaitin_machine hreq hW

/--
info: 'Chaitin.AIT.exists_kraftChaitin_machine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_kraftChaitin_machine

end Chaitin.Statements
