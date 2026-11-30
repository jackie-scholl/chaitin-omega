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

/-- The lower end of `dataBound` alone: the graph from `(pc, regs)`, checked, and `loIter`
(`Chaitin.U2.dataLo_sound`). -/
def dataLo (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) : Nat :=
  let a0 := DConf.ofConcrete prm.cap pc regs
  let G := (bBuild P prm.cap prm.budget a0).1
  if G.nodes[0]? == some a0 && G.ok P prm.cap then
    (G.loIter prm.loRounds (Array.replicate G.nodes.size 0)).getD 0 0
  else 0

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

end Chaitin.U2
