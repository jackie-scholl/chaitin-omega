import Chaitin.U2.DataBound
import Chaitin.U2.TextDead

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

`exploreTPL` is `exploreTPB` with `potLo` at the open text leaves, added to the lower bound.
Soundness: `Chaitin.U2.omega2_bounds_potL`.
-/

namespace Chaitin.U2

/-! ## Keys from their index -/

def Op.ofIdx : Nat → Op
  | 0 => .eq
  | 1 => .set
  | 2 => .add
  | _ => .read

def Tok.ofIdx (t : Nat) : Tok :=
  if t = 0 then .none else if t ≤ 10 then .name (t - 1) else .num 0 (t == 12)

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

def slIter : Nat → Array Nat → Array Nat
  | 0, F => F
  | n + 1, F => slIter n (slStep F)

/-- Rounds of value iteration: completions of at most this many symbols count. -/
def slRounds : Nat := 80

def slTable : Array Nat := slIter slRounds (Array.replicate keyCount 0)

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

/-- The straight-line bound at `s` given `q`, the value of `qOf` at `s.done`. -/
def potLoQ (F : Array Nat) (s : PState) (q : Nat) : Nat :=
  let f := slAt F s
  if f = 0 then 0 else if regsNeeded s.done ≤ s.nregs then q * f / potD else 0

/-- The lower bound on the mass below an open text prefix with parser state `s`, in units of
`2^{-|p|} / potD` (`Chaitin.U2.tailOf_ge_potLo`). -/
def potLoWith (F : Array Nat) (prm : DBParams) (s : PState) : Nat :=
  potLoQ F s (qOf prm s.done)

def potLo (s : PState) : Nat := potLoWith slTable dbDefault s

/-! ## The explorer -/

/-- `exploreTPB` with `potL s` added to the lower bound at the open text leaves. -/
def exploreTPL (dead : DeadCheck) (mk : TableMaker) (lazy fuel : Nat) (pot potL : PState → Nat)
    (k : Nat) : Nat → PState → TallyB
  | b + 4, s => (List.finRange 16).foldr (init := 0) fun c acc =>
      (match feed s c with
        | none => 0
        | some s' =>
          match s'.finish with
          | some (P, d) => exploreDBS dead mk lazy P fuel (b + k) d
          | none => exploreTPL dead mk lazy fuel pot potL k b s') + acc
  | b, s => ⟨0, 2 ^ (b + k) * pot s, 0, 0, 2 ^ (b + k) * potL s, 0⟩

/-- `qc` with `qOf` at `B`: the cached value if it is for `B`. -/
def qCache (prm : DBParams) (qc : List Instr × Nat) (B : List Instr) : List Instr × Nat :=
  if qc.1 = B then qc else (B, qOf prm B)

/-- `exploreTPL` with `potLoWith F prm`, keeping `qOf` of the nearest ancestor's finished code
(`qc`), since the finished code changes only at the end of an instruction
(`Chaitin.U2.exploreTPLC_eq`). -/
def exploreTPLC (dead : DeadCheck) (mk : TableMaker) (lazy fuel : Nat) (pot : PState → Nat)
    (F : Array Nat) (prm : DBParams) (k : Nat) : Nat → List Instr × Nat → PState → TallyB
  | b + 4, qc, s => (List.finRange 16).foldr (init := 0) fun c acc =>
      (match feed s c with
        | none => 0
        | some s' =>
          match s'.finish with
          | some (P, d) => exploreDBS dead mk lazy P fuel (b + k) d
          | none => exploreTPLC dead mk lazy fuel pot F prm k b (qCache prm qc s'.done) s') + acc
  | b, qc, s => ⟨0, 2 ^ (b + k) * pot s, 0, 0, 2 ^ (b + k) * potLoQ F s qc.2, 0⟩

/-- The tally of `u2TallyPotB` with `potLoWith slTable qprm` at the open text leaves. -/
def u2TallyPotLQ (T budget : Nat) (prm qprm : DBParams) (lazy fuel r k : Nat) : TallyB :=
  let tb := mkPotTable potRounds
  let ok := tb.ok
  exploreTPLC (fun P pc regs => deadFrom P T budget pc regs) (fun P pc regs => mkTable P prm pc regs)
    lazy fuel (tb.potIf ok) slTable qprm k r ([], qOf qprm []) PState.init

def u2TallyPotL (T budget : Nat) (prm : DBParams) (lazy fuel r k : Nat) : TallyB :=
  u2TallyPotLQ T budget prm prm lazy fuel r k

/-- `(lo, hi)`: `lo / 2^(r+k) ≤ Ω_U2 ≤ hi / 2^(r+k)` (`Chaitin.U2.omega2_bounds_potL_with`). -/
def u2BoundsPotLWith (T budget : Nat) (prm : DBParams) (lazy fuel r k : Nat) : Nat × Nat :=
  let t := u2TallyPotL T budget prm lazy fuel r k
  (t.lo, t.hi)

/-- `(lo, hi)`: `lo / 2^(r+k) ≤ Ω_U2 ≤ hi / 2^(r+k)` (`Chaitin.U2.omega2_bounds_potL`). -/
def u2BoundsPotL (fuel r k : Nat) : Nat × Nat :=
  u2BoundsPotLWith deadCap deadBudget dbDefault dbLazy fuel r k

end Chaitin.U2
