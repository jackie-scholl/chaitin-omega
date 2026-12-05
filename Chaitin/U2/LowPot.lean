module

public import Chaitin.U2.DataBound
public import Chaitin.U2.Explore
public import Chaitin.U2.Potential
public import Chaitin.U2.TextDead
meta import Chaitin.U2.Potential

/-!
# A lower bound on the halting mass below unfinished U2 text

Most of the mass that the potential (`Chaitin.U2.Potential`) charges to an open text prefix is
real: the completed programs mostly halt. So the open text is better bounded from both sides.

Let `s` be the parser state of an open text prefix, `B` its finished instructions, and
`Q = B%` the program that ends the text right there (with `s.nregs` registers). Complete the
text with *straight-line* code `R`: instructions without `=`, then `%`. A run of `B R %` that
halts in `Q`, by falling through to (or jumping to) the label of `Q`'s `%`, enters `R` there with
all its data read, and then runs through `R` reading one bit per `!`, so it halts on every
continuation of the right length: the halting mass of `B R %` is at least that of `Q`
(`Chaitin.U2.hmass_straight`). The registers that `R` adds start at 0 and `B` never touches them;
`qLo` checks that every register `B` names is below `s.nregs`.

The straight-line completions weigh `F(key)`, where `F` (in units of `1 / potD`) is computed by
value iteration from `0` (`slIter`), with `potD` after `%` and `0` inside `=`. Every iterate is a
lower bound, since the mass satisfies the equations that the iteration rounds down
(`Chaitin.U2.slSound_step`); no fixed point and no check are needed. So the mass below the prefix
is at least `2^{-|p|} · q · F(key) / potD²`, where `q ≤ potD · hmass Q` is the lower end of
`dataBound` at the start of `Q` (`potLo`, sound by `Chaitin.U2.tailOf_ge_potLo`).

`F` at the empty text equals the potential's `T` to five digits: `=` needs at least six symbols,
so almost all of the completion mass is straight-line.

The combined explorer (`Chaitin.U2.exploreTextQ`) adds `potLo` to the lower bound at its open
text leaves, keeping `qOf` of the nearest ancestor's finished code (`qCache`), since the finished
code changes only at the end of an instruction.
-/

@[expose] public section

namespace Chaitin.U2

/-! ## Keys from their index -/

/-- The opcode with index `i`, the inverse of `Op.idx`. -/
def Op.ofIdx : Nat → Op
  | 0 => .eq
  | 1 => .set
  | 2 => .add
  | _ => .read

/-- The token key with index `t`, the inverse of `Tok.idx`. -/
def Tok.ofIdx (t : Nat) : Tok :=
  if t = 0 then .none else if t ≤ 10 then .name (t - 1) else .num 0 (t == 12)

/-- The mode key with index `j`, the inverse of `Mode.idx`. -/
def Mode.ofIdx (j : Nat) : Mode :=
  if j = 0 then .idle
  else .ops (Op.ofIdx ((j - 1) / (3 * toksPerSlot)))
    (List.replicate ((j - 1) / toksPerSlot % 3) (.reg 0)) (Tok.ofIdx ((j - 1) % toksPerSlot))

/-- The key with index `i` (`Chaitin.U2.PState.ofIdx_kidx`). -/
def PState.ofIdx (i : Nat) : PState := ⟨[], i / modesPerRegs, Mode.ofIdx (i % modesPerRegs)⟩

/-- The number of keys with an index, `allKeys.length`. -/
def keyCount : Nat := 9 * modesPerRegs

#guard keyCount == allKeys.length
#guard allKeys.zipIdx.all fun (k, i) => PState.ofIdx i == k

/-! ## The straight-line completion mass -/

/-- `F` at a state: `potD` after `%`, `0` inside `=` and without an index. -/
def slAt (F : Array Nat) (s : PState) : Nat :=
  match s.mode with
  | .data _ => potD
  | .ops .eq _ _ => 0
  | _ =>
    match s.kidx with
    | some i => F.getD i 0
    | none => 0

/-- The sum of `F` after each symbol accepted at `s`. -/
def slNext (F : Array Nat) (s : PState) : Nat :=
  (List.finRange 16).foldr (init := 0) fun c acc =>
    (match feed s c with
      | none => 0
      | some s' => slAt F s') + acc

/-- One round of value iteration, rounding down. -/
def slStep (F : Array Nat) : Array Nat :=
  (Array.range keyCount).map fun i => slNext F (PState.ofIdx i) / 16

/-- `n` rounds of `slStep`. -/
def slIter : Nat → Array Nat → Array Nat
  | 0, F => F
  | n + 1, F => slIter n (slStep F)

/-- Rounds of value iteration: completions of at most this many symbols count. -/
def slRounds : Nat := 80

/-- `F`: the straight-line completion mass of each key, from `0` after `slRounds` rounds.
Irreducible, so that no proof reduces it (`Chaitin.U2.slTable_loSound` unfolds it once). -/
@[irreducible] def slTable : Array Nat := slIter slRounds (Array.replicate keyCount 0)

/-! ## The bound at a leaf -/

/-- One more than the largest register an instruction names (`0` for `%`). -/
def Instr.regsTop : Instr → Nat
  | .eq r x t => max (r + 1) (max (match x with | .reg s => s + 1 | .const _ => 0) (t + 1))
  | .set r x | .add r x => max (r + 1) (match x with | .reg s => s + 1 | .const _ => 0)
  | .read r => r + 1
  | .halt => 0

/-- The registers that the finished instructions `B` need. -/
def regsNeeded (B : List Instr) : Nat := B.foldr (fun i m => max i.regsTop m) 0

/-- `Q`: the finished instructions `B` (most recent first), then `%`, with `regsNeeded B`
registers. -/
def progQ (B : List Instr) : Program := ⟨(Instr.halt :: B).reverse.toArray, regsNeeded B⟩

/-- `Q = B %` with `n` registers (`progQ B` for `n = regsNeeded B`). -/
def progQN (B : List Instr) (n : Nat) : Program := ⟨(Instr.halt :: B).reverse.toArray, n⟩

/-- The lower end of `dataBound` alone: the graph from `(pc, regs)`, checked, and `loIter`
(`Chaitin.U2.dataLo_sound`). -/
def dataLo (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) : Nat :=
  let a0 := DConf.ofConcrete prm.cap pc regs
  let G := (bBuild P prm.cap prm.budget a0).1
  if G.nodes[0]? == some a0 && G.ok P prm.cap then
    (G.loIter prm.loRounds (Array.replicate G.nodes.size 0) prm.sccLo).getD 0 0
  else 0

/-- `dataLo` without the check where the budget is positive (`dataLo_eq_fast`). -/
def dataLoF (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) : Nat :=
  let a0 := DConf.ofConcrete prm.cap pc regs
  let G := (bBuild P prm.cap prm.budget a0).1
  if G.nodes[0]? == some a0 && (0 < prm.budget || G.ok P prm.cap) then
    (G.loIter prm.loRounds (Array.replicate G.nodes.size 0) prm.sccLo).getD 0 0
  else 0

@[csimp] theorem dataLo_eq_fast : @dataLo = @dataLoF := by
  funext P prm pc regs
  have h := bBuild_ok P prm.cap prm.budget (DConf.ofConcrete prm.cap pc regs)
  unfold dataLo dataLoF
  by_cases hb : 0 < prm.budget
  · simp [hb, h hb]
  · simp [hb]

/-- Whether an instruction is a conditional jump `=`. -/
def Instr.isEq : Instr → Bool
  | .eq _ _ _ => true
  | _ => false

/-- The steps `qOf` runs `Q` on the empty data before its first read. -/
def qFuel : Nat := 1000

/-- A lower bound on `potD · hmass Q` at the start of `Q` (`Chaitin.U2.qOf_sound`), or `0` if
`B` contains `%` (it never does: `%` ends the text). The run of
`Q` on the empty data settles it unless it reads: `potD` if it halts and `0` if it fails, loops
or is still going after `qFuel` steps. At its first read, `potD` if no `=` follows (every run
from there halts, `Chaitin.U2.hmass_straight_one`), and otherwise the lower end of `dataBound`
(`dataLo`). -/
def qOf (prm : DBParams) (B : List Instr) : Nat :=
  let Q := progQ B
  if B.all fun i => i.regsBelow Q.nregs && i != .halt then
    match outcome Q qFuel [] with
    | .halt => potD
    | .eof c =>
      if (Q.body.toList.drop c.pc).all (!·.isEq) then potD else dataLo Q prm c.pc c.regs
    | _ => 0
  else 0

/-- The lower end of the table `tb` at `a0` if `a0` is its node `0`, as `dataLo` takes it
(`lo0_mkTable`). -/
def BTable.lo0 (tb : BTable) (a0 : DConf) : Nat :=
  if tb.nodes[0]? == some a0 then tb.lo.getD 0 0 else 0

theorem lo0_mkTable (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) :
    (mkTable P prm pc regs).lo0 (DConf.ofConcrete prm.cap pc regs) = dataLo P prm pc regs := by
  unfold mkTable dataLo BTable.lo0
  rcases hB : bBuild P prm.cap prm.budget (DConf.ofConcrete prm.cap pc regs) with ⟨G, idx⟩
  by_cases hok : G.ok P prm.cap = true <;> simp [hB, hok]

/-- `qOf`, with the table of `Q` at its first read where `qOf` takes `dataLo` there, built once
for both: the full table `mkTable`, whose lower end at its first node is `dataLo`
(`qOfTab_fst`, `qOfTab_snd`). -/
def qOfTab (prm : DBParams) (B : List Instr) : Nat × Option (Config × BTable) :=
  let Q := progQ B
  if B.all fun i => i.regsBelow Q.nregs && i != .halt then
    match outcome Q qFuel [] with
    | .halt => (potD, none)
    | .eof c =>
      if (Q.body.toList.drop c.pc).all (!·.isEq) then (potD, none)
      else
        let tb := mkTable Q prm c.pc c.regs
        (tb.lo0 (DConf.ofConcrete prm.cap c.pc c.regs), some (c, tb))
    | _ => (0, none)
  else (0, none)

theorem qOfTab_fst (prm : DBParams) (B : List Instr) : (qOfTab prm B).1 = qOf prm B := by
  unfold qOfTab qOf
  simp only
  split
  · split <;> (try split) <;> simp [lo0_mkTable]
  · rfl

/-- The table of `qOfTab` is `mkTable` of `Q` at the configuration where its run on the empty data
first reads. -/
theorem qOfTab_snd {prm : DBParams} {B : List Instr} {c : Config} {tb : BTable}
    (h : (qOfTab prm B).2 = some (c, tb)) :
    outcome (progQ B) qFuel [] = .eof c ∧ tb = mkTable (progQ B) prm c.pc c.regs := by
  unfold qOfTab at h
  simp only at h
  split at h
  · split at h
    · simp at h
    · next c' hc =>
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hc, rfl⟩
    · simp at h
  · simp at h

/-! ## The probability that the finished code is left

A run of any program whose body starts with the finished code `B` starts at label `0` inside `B`
and must execute an instruction at a label of at least `|B|` before it can halt; until then it
depends only on `B` and the data. In `Q = B%` that is the `%` at `|B|`, or an illegal branch past
it. Where the graph of `Q` from its first read has no node that may take an illegal branch and no
successor outside it (`DGraph.closedOk`), every such run reaches the `%` of `Q`, so the halting
mass of the longer program is at most that of `Q`, which the upper end of `dataBound` bounds
(`Chaitin.U2.exitOf_sound`). -/

/-- An upper bound on `potD` times the halting mass of every program whose body starts with the
finished code `B` (`Chaitin.U2.exitOf_sound`): the upper end of the table of `Q = B %` at its
first read, where its graph passes `DGraph.closedOk`, and `potD` otherwise. -/
def exitOf (prm : DBParams) (B : List Instr) : Nat :=
  let Q := progQ B
  if B.all fun i => i.regsBelow Q.nregs && i != .halt then
    match outcome Q qFuel [] with
    | .halt => potD
    | .eof c =>
      if (Q.body.toList.drop c.pc).all (!·.isEq) then potD
      else
        let r := mkTableX Q prm c.pc c.regs
        if r.2 then
          match r.1.findC c.pc c.regs with
          | some q => min potD q.2
          | none => potD
        else potD
    | _ => potD
  else potD

/-- `qOfTab` and `exitOf`, from one table (`qxOfTab_fst`, `qxOfTab_snd`). -/
def qxOfTab (prm : DBParams) (B : List Instr) : (Nat × Option (Config × BTable)) × Nat :=
  let Q := progQ B
  if B.all fun i => i.regsBelow Q.nregs && i != .halt then
    match outcome Q qFuel [] with
    | .halt => ((potD, none), potD)
    | .eof c =>
      if (Q.body.toList.drop c.pc).all (!·.isEq) then ((potD, none), potD)
      else
        let r := mkTableX Q prm c.pc c.regs
        let tb := r.1
        ((tb.lo0 (DConf.ofConcrete prm.cap c.pc c.regs), some (c, tb)),
          if r.2 then
            match tb.findC c.pc c.regs with
            | some q => min potD q.2
            | none => potD
          else potD)
    | _ => ((0, none), potD)
  else ((0, none), potD)

theorem qxOfTab_fst (prm : DBParams) (B : List Instr) : (qxOfTab prm B).1 = qOfTab prm B := by
  unfold qxOfTab qOfTab
  simp only
  split
  · split <;> (try split) <;> simp [mkTableX_fst]
  · rfl

theorem qxOfTab_snd (prm : DBParams) (B : List Instr) : (qxOfTab prm B).2 = exitOf prm B := by
  unfold qxOfTab exitOf
  simp only
  split
  · split <;> (try split) <;> simp
  · rfl

/-- The upper charge `hi` of open text with parser state `s` whose finished code has the bound `x`
from `exitOf`, where `on` and `s` has the registers that its finished code names:
`hi · x / potD`, rounded up. -/
def hiX (on : Bool) (hi x : Nat) (s : PState) : Nat :=
  if on && decide (x < potD) && decide (regsNeeded s.done ≤ s.nregs) then
    (hi * x + (potD - 1)) / potD
  else hi

/-- `exitOf` at `B` where `on`, else `potD`. -/
def xOf (on : Bool) (prm : DBParams) (B : List Instr) : Nat := if on then exitOf prm B else potD

/-- `x` if it is for `B` (`qc.1 = B`), else `exitOf` at `B`, where `on`. -/
def xCache (on : Bool) (prm : DBParams) (qc : List Instr × Nat) (x : Nat) (B : List Instr) : Nat :=
  if on then (if qc.1 = B then x else exitOf prm B) else x

/-- The straight-line bound at `s` given `q`, the value of `qOf` at `s.done`. -/
def potLoQ (F : Array Nat) (s : PState) (q : Nat) : Nat :=
  let f := slAt F s
  if f = 0 then 0 else if regsNeeded s.done ≤ s.nregs then q * f / potD else 0

/-- The lower bound on the mass below an open text prefix with parser state `s`, in units of
`2^{-|p|} / potD` (`Chaitin.U2.tailOf_ge_potLo`). -/
def potLoWith (F : Array Nat) (prm : DBParams) (s : PState) : Nat :=
  potLoQ F s (qOf prm s.done)

/-- `potLoWith` with `slTable` and `dbDefault`, the lower bound of the combined explorer. -/
def potLo (s : PState) : Nat := potLoWith slTable dbDefault s

/-! ## Caching `qOf` -/

/-- `qc` with `qOf` at `B`: the cached value if it is for `B`. -/
def qCache (prm : DBParams) (qc : List Instr × Nat) (B : List Instr) : List Instr × Nat :=
  if qc.1 = B then qc else (B, qOf prm B)

/-! ## Inside `=`

`potLoQ` is `0` inside `=`, since the straight-line completions have no `=`, and most of the mass
the potential charges to open text sits there. `potLoEq` bounds it from below by its completions
of at most `d` more symbols: a symbol that finishes the instruction, giving the finished code
`B' = (=r,x,t) :: B`, adds the straight-line bound after it, `q' · slAt F`, where `q'` bounds
`potD` times the halting mass of `B (=r,x,t) %` with the registers of `B`; a symbol that does not
adds the bound one symbol deeper. The mass below a node is the mean of the mass below its 16
children, so the sum, rounded down, is a lower bound (`Chaitin.U2.potLoEq_sound`).

`q'` comes from one graph per finished code `B` (`eqGraph`): the data-mode graph of `B % %` from
its start with all registers `0`. Away from the label `|B|` of the first `%`, the program
`B (=r,x,t) %` has the same instructions and the same length, so the same graph; a `%` node at
`|B|` stands for the `=`, and every run from it halts (with no more data) where the test certainly
fails or the target is certainly `|B| + 1`, the label of the last `%` (`eqPass`). `eqQ` is the
lower iteration of `dataBound` with the value `potD` at the `%` nodes that pass and `0` at the
others (`DGraph.loIterW`), sound by the argument of `Chaitin.U2.dataLo_sound`
(`Chaitin.U2.eqQ_sound`).

`eqQ` counts every run that the `=` sends back into `B` as failing, which loses half the mass
where the test passes on half the data and the target holds a small label. Where `EqLook.full`
holds, `eqQF` also takes `qOfN`, the bound from the graph of `B (=r,x,t) %` itself, at the codes
where `eqBack` says the graph of `B % %` has such a jump.

The combined explorer (`Chaitin.U2.Best`) takes the bound at its open text leaves inside `=` whose
upper charge is at least `E / 2^min` (`EqLook.leafLo`), building the graph of `B` when a leaf
first needs it. -/

/-- `B % %` with the registers of `B`: the program whose graph stands for every `B (=r,x,t) %`. -/
def progQ2 (B : List Instr) : Program :=
  ⟨(Instr.halt :: Instr.halt :: B).reverse.toArray, regsNeeded B⟩

/-- The graph of `B % %` from its start with all registers `0`, if it passes `DGraph.ok` and `B`
names only registers below `regsNeeded B` and has no `%`. -/
def eqGraph (prm : DBParams) (B : List Instr) : Option DGraph :=
  let Q := progQ2 B
  if B.all fun i => i.regsBelow Q.nregs && i != .halt then
    let a0 := DConf.ofConcrete prm.cap 0 (Array.replicate Q.nregs 0)
    let G := (bBuild Q prm.cap prm.budget a0).1
    if G.nodes[0]? == some a0 && G.ok Q prm.cap then some G else none
  else none

/-- `eqGraph` without the check where the budget is positive (`eqGraph_eq_fast`). -/
def eqGraphF (prm : DBParams) (B : List Instr) : Option DGraph :=
  let Q := progQ2 B
  if B.all fun i => i.regsBelow Q.nregs && i != .halt then
    let a0 := DConf.ofConcrete prm.cap 0 (Array.replicate Q.nregs 0)
    let G := (bBuild Q prm.cap prm.budget a0).1
    if G.nodes[0]? == some a0 && (0 < prm.budget || G.ok Q prm.cap) then some G else none
  else none

@[csimp] theorem eqGraph_eq_fast : @eqGraph = @eqGraphF := by
  funext prm B
  unfold eqGraph eqGraphF
  have h := bBuild_ok (progQ2 B) prm.cap prm.budget
    (DConf.ofConcrete prm.cap 0 (Array.replicate (progQ2 B).nregs 0))
  by_cases hb : 0 < prm.budget
  · simp [hb, h hb]
  · simp [hb]

/-- At a `%` node `a` of the graph of `B % %` (`len = |B|`), every run of `B (=r,x,t) %` from a
configuration that `a` describes halts: it is at the last `%`, or at the `=` where the test
certainly fails or the target is certainly the label `len + 1` of the last `%`. -/
def eqPass (len r : Nat) (x : Arg) (t : Nat) (a : DConf) : Bool :=
  a.pc != len || !(a.get r).canEq (a.val x) || a.get t == .exact (len + 1)

/-- The value at node `k` if it is a `%` node: `potD` where `eqPass`, else `0`. -/
def eqW (G : DGraph) (len r : Nat) (x : Arg) (t : Nat) (k : Nat) : Nat :=
  match G.nodes[k]? with
  | some a => if eqPass len r x t a then potD else 0
  | none => 0

/-- A lower bound on `potD` times the halting mass of `B (=r,x,t) %` with the registers of `B`,
from `G = eqGraph prm B` (`Chaitin.U2.eqQ_sound`); `0` for the other instructions. -/
def eqQ (prm : DBParams) (G : Option DGraph) : List Instr → Nat
  | .eq r x t :: B =>
    match G with
    | some G =>
      (G.loIterW (eqW G B.length r x t) prm.loRounds (Array.replicate G.nodes.size 0)
        prm.sccLo).getD 0 0
    | none => 0
  | _ => 0

/-- `qOf` of `B %` with `n` registers in place of `regsNeeded B`: for the code `(=r,x,t) :: B`
with the registers of `B`, where the `=` may name a register of its own (it reads `0` there, as
it does in `B (=r,x,t) %` with more registers, since nothing writes it). It runs the program
itself, so it counts the runs that the `=` sends back into `B`, which `eqQ` counts as failing.
`0` unless every instruction other than `=` names only registers below `n`, and none is `%`. -/
def qOfN (prm : DBParams) (n : Nat) (B : List Instr) : Nat :=
  let Q := progQN B n
  if B.all fun i => (i.isEq || i.regsBelow n) && i != .halt then
    match outcome Q qFuel [] with
    | .halt => potD
    | .eof c =>
      if (Q.body.toList.drop c.pc).all (!·.isEq) then potD else dataLo Q prm c.pc c.regs
    | _ => 0
  else 0

/-- Whether `qOfN` can do better than `eqQ` at `(=r,x,t) :: B`, from the graph `G` of `B % %`
(`len = |B|`): some node at the `=` fails `eqPass` with a target that may be a label of `B`, or
the label `len + 1` without being certainly it. A target that is certainly the `=` itself loops
(the test passes again), and one past `len + 1` is an illegal branch. A heuristic: it only
decides where `eqQF` runs `qOfN`. -/
def eqBack (G : Option DGraph) (len : Nat) : List Instr → Bool
  | .eq r x t :: _ =>
    match G with
    | some G => G.nodes.any fun a => a.pc == len && !eqPass len r x t a &&
        match a.get t with
        | .exact v => v < len
        | .ge v => v ≤ len + 1
    | none => true
  | _ => false

/-- The bound `e` on `potD` times the halting mass of `B %` with `n` registers, raised to `qOfN`
where `full` holds and `e` is below `potD` (`Chaitin.U2.eqQF_qsound`). -/
def eqQF (prm : DBParams) (full : Bool) (n e : Nat) (B : List Instr) : Nat :=
  if full && e < potD then max e (qOfN prm n B) else e

/-- The symbols that finish an instruction in progress: the opcodes and `%`. -/
def closers : List Nat := [8, 10, 11, 12, 13]

/-- The sum of `f` over the 16 symbols. Compiled code runs `sumCodesF`, a loop without a list
(`sumCodes_eq_fast`). -/
def sumCodes (f : Code → Nat) : Nat := (List.finRange 16).foldr (init := 0) fun c acc => f c + acc

/-- `sumCodes` as a loop from the last symbol down. -/
def sumCodesF (f : Code → Nat) : Nat := go 16 0
where
  /-- Add `f` at the symbols below `k` to `acc`. -/
  go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k ((if h : k < 16 then f ⟨k, h⟩ else 0) + acc)

@[csimp] theorem sumCodes_eq_fast : @sumCodes = @sumCodesF := by
  funext f
  simp [sumCodes, sumCodesF, sumCodesF.go, List.finRange_succ]

/-- The fewest symbols that finish the instruction in progress: the token, a comma and a
symbol for each slot after it, and the symbol after the instruction (`0` outside one). -/
def PState.toClose (s : PState) : Nat :=
  match s.mode with
  | .ops op args tok =>
    (if tok = .none then 1 else 0) + 2 * (op.slots.length - args.length - 1) + 1
  | _ => 0

/-- The lower bound below the parser state `s`, over its completions of at most `d` more
symbols, in units of `2^{-|p|} / potD`: a symbol that finishes the instruction (one of
`closers`, giving the finished code `B'`) adds `qf B' · slAt F / potD` after it, and any other
adds the bound one symbol deeper, where the finished code is still `s.done`
(`Chaitin.U2.potLoEq_sound`). It is `0` where the instruction needs more than `d` symbols to
finish (`PState.toClose`), since none of its completions counts. -/
def potLoEq (F : Array Nat) (qf : List Instr → Nat) : Nat → PState → Nat
  | 0, _ => 0
  | d + 1, s =>
    if d + 1 < s.toClose then 0 else
    let sc := s.close
    let q : Thunk Nat := Thunk.mk fun _ =>
      match sc with
      | some s0 => qf s0.done
      | none => 0
    sumCodes (fun c =>
      if c.val ∈ closers then
        match sc with
        | none => 0
        | some s0 =>
          match s0.start c with
          | none => 0
          | some s' =>
            let f := slAt F s'
            if f = 0 then 0 else q.get * f / potD
      else if d = 0 then 0
      else
        match feed s c with
        | none => 0
        | some s' => potLoEq F qf d s') / 16

/-! ## Compiled code of the bound inside `=`

Compiled code runs `potLoEqF` for `potLoEq` (`potLoEq_eq_fast`): the closing symbols summed at
once (`closeSum`), without big numbers, and the other symbols one by one. And it runs `potLoEF`
for `potLoE` (`potLoE_eq_fast`): `eqQ` at the finished codes `(=r,x,t) :: B` of a leaf depends on
`(r, x, t)` only through which `%` nodes at the label `|B|` pass (`eqPass`), so the leaf keeps a
memo of the value of each such pattern met (`eqQM`), threaded through `potLoEqM`. -/

/-- `q * f / potD` (`mulDivD_eq`) without products past `2^48` for `q, f ≤ potD`. -/
def mulDivD (q f : Nat) : Nat := (q * (f >>> 16) + (q * (f % 65536)) >>> 16) >>> 16

theorem mulDivD_eq (q f : Nat) : mulDivD q f = q * f / potD := by
  have hp : potD = 65536 * 65536 := rfl
  have hf : q * f = 65536 * (q * (f / 65536)) + q * (f % 65536) := by
    conv => lhs; rw [← Nat.div_add_mod f 65536]
    rw [Nat.mul_add, Nat.mul_left_comm]
  simp only [mulDivD, Nat.shiftRight_eq_div_pow, hp, ← Nat.div_div_eq_div_mul, hf,
    Nat.mul_add_div (by decide : 0 < 65536)]

/-- `slAt` at the start of an instruction `op` other than `=`, with `n` registers. -/
def slOpen (F : Array Nat) (n : Nat) (op : Op) : Nat :=
  if n ≤ 8 then F.getD (n * modesPerRegs + (1 + op.idx * 3 * toksPerSlot)) 0 else 0

theorem slAt_open (F : Array Nat) (B : List Instr) (n : Nat) {op : Op} (h : op ≠ .eq) :
    slAt F ⟨B, n, .ops op [] .none⟩ = slOpen F n op := by
  cases op <;> simp_all [slAt, slOpen, PState.kidx, Mode.idx, Tok.idx] <;> split <;> simp_all <;> omega

/-- The sum over `closers` in `potLoEq`, after finishing the instruction with `n` registers and
`q` the value of `qf` there. -/
def closeSum (F : Array Nat) (q n : Nat) : Nat :=
  mulDivD q (slOpen F n .add) + mulDivD q (slOpen F n .set) + mulDivD q (slOpen F n .read) + q

/-- `potLoEq`, summing the closing symbols with `closeSum` (`potLoEq_eq_fast`). -/
def potLoEqF (F : Array Nat) (qf : List Instr → Nat) : Nat → PState → Nat
  | 0, _ => 0
  | d + 1, s =>
    if d + 1 < s.toClose then 0 else
    let cl := match s.close with
      | some s0 => closeSum F (qf s0.done) s0.nregs
      | none => 0
    match d with
    | 0 => cl / 16
    | d + 1 =>
      let k (c : Code) : Nat := match feed s c with
        | none => 0
        | some s' => potLoEqF F qf (d + 1) s'
      (cl + (k 0 + k 1 + k 2 + k 3 + k 4 + k 5 + k 6 + k 7 + k 9 + k 14 + k 15)) / 16

/-- `sumCodes` written out. -/
theorem sumCodes_expand (f : Code → Nat) : sumCodes f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 +
    f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  simp [sumCodes, List.finRange_succ, Nat.add_assoc]

@[csimp] theorem potLoEq_eq_fast : @potLoEq = @potLoEqF := by
  funext F qf d s
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [potLoEq, potLoEqF]
    split
    · rfl
    · have hD : potD ≠ 0 := by decide
      have hm : ∀ q f, (if f = 0 then 0 else q * f / potD) = mulDivD q f := by
        intro q f; rw [mulDivD_eq]; split <;> simp_all
      have hd : ∀ B n b, slAt F ⟨B, n, .data b⟩ = potD := fun _ _ _ => rfl
      have he : ∀ B n a t, slAt F ⟨B, n, .ops .eq a t⟩ = 0 := fun _ _ _ _ => rfl
      have ho : opOf 8 = some .add ∧ opOf 10 = some .eq ∧ opOf 11 = some .set ∧
          opOf 12 = some .read := ⟨rfl, rfl, rfl, rfl⟩
      have ht : ∀ (f : Unit → Nat), (Thunk.mk f).get = f () := fun _ => rfl
      simp only [sumCodes_expand]
      rw [show potLoEq F qf d = potLoEqF F qf d from funext ih]
      cases s.close <;> rcases d with _ | d <;>
        simp +decide [PState.start, ho, ht, closeSum, hm, hd, he, hD,
          slAt_open F _ _ (by decide : Op.add ≠ .eq), slAt_open F _ _ (by decide : Op.set ≠ .eq),
          slAt_open F _ _ (by decide : Op.read ≠ .eq), Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hD)]
      all_goals omega
/-- The `%` nodes of `G` at the label `len`: the nodes where `eqPass` can fail. -/
def eqPivots (G : DGraph) (len : Nat) : List DConf := (G.nodes.filter (·.pc == len)).toList

/-- The values of `eqW` at the nodes `ns`, where the `%` nodes at the label `len` pass, in order,
as the flags `L` say (`eqWs_eq`). -/
def eqWs (len : Nat) : List DConf → List Bool → List Nat
  | [], _ => []
  | a :: ns, L =>
    if a.pc != len then potD :: eqWs len ns L
    else match L with
      | b :: L => (if b then potD else 0) :: eqWs len ns L
      | [] => 0 :: eqWs len ns []

theorem eqWs_eq (len : Nat) (f : DConf → Bool) : ∀ ns : List DConf,
    eqWs len ns ((ns.filter (·.pc == len)).map f) =
      ns.map fun a => if a.pc != len || f a then potD else 0
  | [] => rfl
  | a :: ns => by
    by_cases h : a.pc = len
    · simp [eqWs, h, eqWs_eq len f ns]
    · simp [eqWs, h, eqWs_eq len f ns]

/-- `eqQ` where the nodes `eqPivots G len` pass as `L` says (`eqVal_eq`), with the values at the
nodes computed once. -/
def eqVal (prm : DBParams) (G : DGraph) (len : Nat) (L : List Bool) : Nat :=
  let ws := (eqWs len G.nodes.toList L).toArray
  (G.loIterW (fun k => ws.getD k 0) prm.loRounds (Array.replicate G.nodes.size 0) prm.sccLo).getD 0 0

/-- The number with the binary digits `L`, lowest first. -/
def bitsNat : List Bool → Nat
  | [] => 0
  | b :: L => 2 * bitsNat L + b.toNat

/-- The lowest `m` binary digits of `p`. -/
def natBits : Nat → Nat → List Bool
  | 0, _ => []
  | m + 1, p => (p % 2 == 1) :: natBits m (p / 2)

/-- `bitsNat` of which nodes of `piv` pass (`patBits_eq`). -/
def patBits (len r : Nat) (x : Arg) (t : Nat) : List DConf → Nat
  | [] => 0
  | a :: l => 2 * patBits len r x t l + (eqPass len r x t a).toNat

theorem patBits_eq (len r : Nat) (x : Arg) (t : Nat) :
    ∀ piv, patBits len r x t piv = bitsNat (piv.map (eqPass len r x t))
  | [] => rfl
  | a :: l => by simp [patBits, bitsNat, patBits_eq len r x t l]

theorem natBits_bitsNat : ∀ L : List Bool, natBits L.length (bitsNat L) = L
  | [] => rfl
  | b :: L => by
    cases b <;> simp [natBits, bitsNat, natBits_bitsNat L,
      Nat.mul_add_div (by decide : 0 < 2)]

/-- What `eqQ` needs at a leaf: the graph and its nodes where `eqPass` can fail. -/
structure EqTab where
  /-- The graph. -/
  G : DGraph
  /-- `eqPivots` of the graph. -/
  piv : List DConf

/-- The `EqTab` of the graph `G` and the label `len`. -/
def eqTab (G : DGraph) (len : Nat) : EqTab := ⟨G, eqPivots G len⟩

/-- `eqQ` at a leaf whose finished code has length `len`, with the memo `m` of the values of the
patterns (`patBits`) met so far, and the memo after it (`eqQM_ok`). -/
def eqQM (prm : DBParams) (len : Nat) (tb : Thunk (Option EqTab)) (B : List Instr)
    (m : List (Nat × Nat)) : Nat × List (Nat × Nat) :=
  match B with
  | .eq r x t :: B =>
    match tb.get with
    | some T =>
      if B.length = len then
        let p := patBits len r x t T.piv
        match m.lookup p with
        | some v => (v, m)
        | none =>
          let v := eqVal prm T.G len (T.piv.map (eqPass len r x t))
          (v, (p, v) :: m)
      else (eqQ prm (some T.G) (.eq r x t :: B), m)
    | none => (0, m)
  | _ => (0, m)

theorem eqVal_eq (prm : DBParams) (G : DGraph) (r : Nat) (x : Arg) (t : Nat) (B : List Instr) :
    eqVal prm G B.length ((eqPivots G B.length).map (eqPass B.length r x t)) =
      eqQ prm (some G) (.eq r x t :: B) := by
  simp only [eqVal, eqQ]
  congr 2
  funext k
  rw [eqPivots, Array.toList_filter, eqWs_eq, eqW]
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    Array.getElem?_toList]
  cases G.nodes[k]? with
  | none => rfl
  | some a =>
    by_cases hpc : a.pc = B.length
    · simp [hpc]
    · simp [hpc, eqPass]

theorem map_eqPass_of_patBits {len r r' t t' : Nat} {x x' : Arg} {piv : List DConf}
    (h : patBits len r x t piv = patBits len r' x' t' piv) :
    piv.map (eqPass len r x t) = piv.map (eqPass len r' x' t') := by
  have h1 := natBits_bitsNat (piv.map (eqPass len r x t))
  have h2 := natBits_bitsNat (piv.map (eqPass len r' x' t'))
  rw [List.length_map] at h1 h2
  rw [patBits_eq, patBits_eq] at h
  rw [← h1, ← h2, h]

/-- The memo `m` holds values of `eqQ` at the patterns of `tb`. -/
def EqMemoOk (prm : DBParams) (len : Nat) (tb : Thunk (Option EqTab)) (m : List (Nat × Nat)) :
    Prop :=
  ∀ T, tb.get = some T → ∀ p v, m.lookup p = some v → ∀ r x t, patBits len r x t T.piv = p →
    v = eqVal prm T.G len (T.piv.map (eqPass len r x t))

theorem eqQM_ok (prm : DBParams) (len : Nat) (g : Option DGraph) (B : List Instr)
    {m : List (Nat × Nat)} (hm : EqMemoOk prm len (Thunk.mk fun _ => g.map (eqTab · len)) m) :
    (eqQM prm len (Thunk.mk fun _ => g.map (eqTab · len)) B m).1 = eqQ prm g B ∧
      EqMemoOk prm len (Thunk.mk fun _ => g.map (eqTab · len))
        (eqQM prm len (Thunk.mk fun _ => g.map (eqTab · len)) B m).2 := by
  rcases B with _ | ⟨_ | _ | _ | _ | _, B⟩
  all_goals try exact ⟨rfl, hm⟩
  rename_i r x t
  cases g with
  | none => exact ⟨rfl, hm⟩
  | some G =>
    simp only [eqQM, Thunk.get, Option.map_some]
    split
    · next hB =>
      subst hB
      rw [← eqVal_eq]
      split
      · next v hv =>
        exact ⟨hm _ rfl _ _ hv r x t rfl, hm⟩
      · refine ⟨rfl, ?_⟩
        intro T hT p v hv r' x' t' hp
        simp only [Thunk.get, Option.some.injEq] at hT
        subst hT
        simp only [List.lookup] at hv
        split at hv
        · next he =>
          simp only [Option.some.injEq] at hv
          subst hv
          rw [beq_iff_eq] at he
          simp only [eqTab] at hp ⊢
          rw [map_eqPass_of_patBits (hp.trans he)]
        · exact hm _ rfl _ _ hv r' x' t' hp
    · exact ⟨rfl, hm⟩

/-- `potLoEqF` with a state: `qm` gives `qf` and the next state (`potLoEqM_spec`). -/
def potLoEqM {σ : Type} (F : Array Nat) (qm : List Instr → σ → Nat × σ) :
    Nat → PState → σ → Nat × σ
  | 0, _, m => (0, m)
  | d + 1, s, m =>
    if d + 1 < s.toClose then (0, m) else
    let r := match s.close with
      | some s0 => let r := qm s0.done m; (closeSum F r.1 s0.nregs, r.2)
      | none => (0, m)
    match d with
    | 0 => (r.1 / 16, r.2)
    | d + 1 =>
      let k := ([0, 1, 2, 3, 4, 5, 6, 7, 9, 14, 15] : List Code).foldl (init := r) fun acc c =>
        match feed s c with
        | none => acc
        | some s' => let v := potLoEqM F qm (d + 1) s' acc.2; (acc.1 + v.1, v.2)
      (k.1 / 16, k.2)

theorem potLoEqM_spec {σ : Type} (F : Array Nat) {qf : List Instr → Nat}
    {qm : List Instr → σ → Nat × σ} {I : σ → Prop}
    (hq : ∀ B m, I m → (qm B m).1 = qf B ∧ I (qm B m).2) :
    ∀ d s m, I m → (potLoEqM F qm d s m).1 = potLoEqF F qf d s ∧ I (potLoEqM F qm d s m).2 := by
  intro d
  induction d with
  | zero => intro _ _ hm; exact ⟨rfl, hm⟩
  | succ d ih =>
    intro s m hm
    rw [potLoEqM, potLoEqF]
    split
    · exact ⟨rfl, hm⟩
    · have hr : ∀ (r : Nat × σ), r = (match s.close with
          | some s0 => let r := qm s0.done m; (closeSum F r.1 s0.nregs, r.2)
          | none => (0, m)) →
          r.1 = (match s.close with
            | some s0 => closeSum F (qf s0.done) s0.nregs
            | none => 0) ∧ I r.2 := by
        intro r hr
        subst hr
        cases s.close with
        | none => exact ⟨rfl, hm⟩
        | some s0 => exact ⟨by simp [(hq s0.done m hm).1], (hq s0.done m hm).2⟩
      obtain ⟨hr1, hr2⟩ := hr _ rfl
      rcases d with _ | d
      · exact ⟨by simp only [hr1], hr2⟩
      · have hf : ∀ (L : List Code) (acc : Nat × σ), I acc.2 →
            (L.foldl (fun acc c =>
              match feed s c with
              | none => acc
              | some s' => let v := potLoEqM F qm (d + 1) s' acc.2; (acc.1 + v.1, v.2)) acc).1 =
              acc.1 + (L.map fun c => match feed s c with
                | none => 0
                | some s' => potLoEqF F qf (d + 1) s').sum ∧
            I (L.foldl (fun acc c =>
              match feed s c with
              | none => acc
              | some s' => let v := potLoEqM F qm (d + 1) s' acc.2; (acc.1 + v.1, v.2)) acc).2 := by
          intro L
          induction L with
          | nil => intro acc h; exact ⟨by simp, h⟩
          | cons c L ihL =>
            intro acc h
            simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            cases feed s c with
            | none =>
              obtain ⟨h1, h2⟩ := ihL acc h
              exact ⟨by simp only [h1]; omega, h2⟩
            | some s' =>
              obtain ⟨e1, e2⟩ := ih s' acc.2 h
              obtain ⟨h1, h2⟩ := ihL (acc.1 + (potLoEqM F qm (d + 1) s' acc.2).1,
                (potLoEqM F qm (d + 1) s' acc.2).2) e2
              dsimp only
              exact ⟨by rw [h1, e1]; omega, h2⟩
        obtain ⟨h1, h2⟩ := hf _ _ hr2
        refine ⟨?_, h2⟩
        simp only [h1, hr1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        congr 1
        omega

/-- The lower bound at open text with parser state `s`, in units of `2^{-|p|} / potD`: inside `=`
(for `d > 0`) `potLoEq` with `eqQ` and the graph `g` of `s.done` (raised by `eqQF` with the parameters `fprm` where `full`),
elsewhere `potLoQ F s q`. -/
def potLoE (F : Array Nat) (prm fprm : DBParams) (full : Bool) (d : Nat) (g : Thunk (Option DGraph))
    (s : PState) (q : Nat) : Nat :=
  match d, s.mode with
  | d + 1, .ops .eq _ _ =>
    if regsNeeded s.done ≤ s.nregs then
      potLoEq F (fun B => eqQF fprm (full && eqBack g.get s.done.length B) (regsNeeded s.done)
        (eqQ prm g.get B) B) (d + 1) s
    else 0
  | _, _ => potLoQ F s q

/-- `potLoE` keeping a memo of `eqQ` at the leaf (`potLoE_eq_fast`). -/
def potLoEF (F : Array Nat) (prm fprm : DBParams) (full : Bool) (d : Nat) (g : Thunk (Option DGraph))
    (s : PState) (q : Nat) : Nat :=
  match d, s.mode with
  | d + 1, .ops .eq _ _ =>
    if regsNeeded s.done ≤ s.nregs then
      let len := s.done.length
      let tb : Thunk (Option EqTab) := Thunk.mk fun _ => g.get.map (eqTab · len)
      if full then
        let n := regsNeeded s.done
        (potLoEqM F (fun B m =>
          let r := eqQM prm len tb B m; (eqQF fprm (eqBack g.get len B) n r.1 B, r.2)) (d + 1) s []).1
      else (potLoEqM F (eqQM prm len tb) (d + 1) s []).1
    else 0
  | _, _ => potLoQ F s q

@[csimp] theorem potLoE_eq_fast : @potLoE = @potLoEF := by
  funext F prm fprm full d g s q
  unfold potLoE potLoEF
  split
  · split
    · rw [potLoEq_eq_fast]
      cases full
      · simp only [eqQF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ((potLoEqM_spec F (fun B m hm => eqQM_ok prm _ g.get B hm) _ s []
          (fun _ _ _ _ h => by simp at h)).1).symm
      · refine ((potLoEqM_spec F
          (qf := fun B => eqQF fprm (true && eqBack g.get s.done.length B) (regsNeeded s.done)
            (eqQ prm g.get B) B)
          (I := EqMemoOk prm s.done.length (Thunk.mk fun _ => g.get.map (eqTab · s.done.length)))
          (fun B m hm => ?_) _ s [] (fun _ _ _ _ h => by simp at h)).1).symm
        obtain ⟨h1, h2⟩ := eqQM_ok prm s.done.length g.get B hm
        exact ⟨by simp only [h1, Bool.true_and], h2⟩
    · rfl
  · rfl

/-- The settings of the bound inside `=` at the open leaves of the combined explorer. -/
structure EqLook where
  /-- The most symbols of the completions (`0`: no bound inside `=`). -/
  depth : Nat
  /-- Only at open leaves of upper charge at least `E / 2^min`. -/
  min : Nat
  /-- Whether a completion that finishes the `=` also gets `qOfN`, the bound from the run of
  `B (=r,x,t) %` itself (`eqQF`). -/
  full : Bool := false
  /-- `full` only at open leaves of upper charge at least `E / 2^fullMin`. -/
  fullMin : Nat := 3
  /-- The node budget of the graphs of `qOfN`. -/
  fullBudget : Nat := 2000
  /-- The sweeps of the lower iteration of `qOfN`. -/
  fullRounds : Nat := 200
  deriving Repr

/-- The settings of the certificates: completions of up to 4 symbols, at the open leaves of upper
charge at least `E / 8`, with `qOfN` on graphs of at most 200 nodes. -/
def eqDefault : EqLook := { depth := 4, min := 3, full := true, fullBudget := 200 }

/-- The lower charge of an open leaf with `n` bits left, upper charge `hi` and the threshold `E`:
`potLoE` where `E ≤ 2^(n + min) · hi` (with `qOfN` where `full` and `E ≤ 2^(n + fullMin) · hi`),
else `potLoQ F s q`. -/
def EqLook.leafLo (e : EqLook) (F : Array Nat) (prm : DBParams) (E n hi : Nat)
    (g : Thunk (Option DGraph)) (s : PState) (q : Nat) : Nat :=
  if E ≤ 2 ^ (n + e.min) * hi then
    potLoE F prm { prm with budget := e.fullBudget, loRounds := e.fullRounds } (e.full && decide (E ≤ 2 ^ (n + e.fullMin) * hi)) e.depth g s q
  else potLoQ F s q

/-- `g` if `qc` is for `B`, else the graph of `B`, computed when first needed. -/
def gCache (prm : DBParams) (qc : List Instr × Nat) (g : Thunk (Option DGraph)) (B : List Instr) :
    Thunk (Option DGraph) :=
  if qc.1 = B then g else Thunk.mk fun _ => eqGraph prm B

end Chaitin.U2
