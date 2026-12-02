module

public import Chaitin.U2.Best

/-!
# Runs that halt with probability 1

`dataBound`'s lower iteration rounds down, so where the halting mass is exactly `1` it stops at
`potD − 1`: a reader such as `!a=a,b,a%`, which reads until it gets a `1`, keeps a width of one
unit for good. `sureCheck` proves `h = 1` instead (`Chaitin.U2.sureCheck_sound`): in the
data-mode graph from the configuration, take the nodes from which every run reaches `%` with
probability at least `2^{-k}` within `k` reads, as the attractor of `%` (`DGraph.sureStep`): `%`,
a read with one successor in it, and a choice that cannot fail with every successor in it. If
that is every node and no successor is unknown, the chance of never halting from any node is at
most `1 − 2^{-k}` times itself, so it is `0`.

`chargerSure prm slack` is `chargerTable prm` with the charge `(potD, potD)` where `sureCheck`
holds, tried only where the lower end is within `slack` of `potD`.
-/

@[expose] public section

namespace Chaitin.U2

/-- Whether node `i` joins the attractor `w`: `%`, a read with both successors known and one in
`w`, or a choice that cannot fail with every successor known and in `w`. -/
def DGraph.sureStep (G : DGraph) (w : Array Bool) (i : Nat) : Bool :=
  match G.kinds[i]? with
  | some .halt => true
  | some (.read j0 j1) =>
    decide (j0 < G.nodes.size) && decide (j1 < G.nodes.size) && (w.getD j0 false || w.getD j1 false)
  | some (.choice js f) => !f && js.all fun j => decide (j < G.nodes.size) && w.getD j false
  | none => false

/-- One round: every node in `w` or joining it. -/
def DGraph.sureRound (G : DGraph) (w : Array Bool) : Array Bool :=
  (Array.range G.nodes.size).map fun i => w.getD i false || G.sureStep w i

/-- At most `n` rounds, stopping when one changes nothing. -/
def DGraph.sureIter (G : DGraph) : Nat → Array Bool → Array Bool
  | 0, w => w
  | n + 1, w =>
    let w' := G.sureRound w
    if w' == w then w else G.sureIter n w'

/-- Whether every node of `G` is in the attractor of `%`. -/
def DGraph.sure (G : DGraph) : Bool :=
  let w := G.sureIter (G.nodes.size + 1) (Array.replicate G.nodes.size false)
  (List.range G.nodes.size).all (w.getD · false)

/-- Every run from `(pc, regs)` with fair-coin input halts with probability `1`
(`Chaitin.U2.sureCheck_sound`): the graph from there passes `DGraph.ok` and `DGraph.sure`. -/
def sureCheck (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) : Bool :=
  let a0 := DConf.ofConcrete prm.cap pc regs
  let G := (bBuild P prm.cap prm.budget a0).1
  G.nodes[0]? == some a0 && G.ok P prm.cap && G.sure

/-- The symbols of a register name: `a`–`h`, then two letters, and so on (at least). -/
def nameSyms (i : Nat) : Nat := if i < 8 then 1 else if i < 72 then 2 else 3

/-- The symbols of an argument. -/
def Arg.syms : Arg → Nat
  | .reg s => nameSyms s
  | .const n => if n = 0 then 1 else Nat.log2 n + 1

/-- The symbols of an instruction (at least). -/
def Instr.syms : Instr → Nat
  | .eq r x t => 3 + nameSyms r + x.syms + nameSyms t
  | .set r x | .add r x => 2 + nameSyms r + x.syms
  | .read r => 1 + nameSyms r
  | .halt => 1

/-- The bits of the text of `P` (at least). -/
def Program.textBits (P : Program) : Nat := 4 * P.body.foldl (fun n i => n + i.syms) 0

/-- `q`, or `(potD, potD)` where `gate P` holds, the lower end is below `potD` by at most `slack`
and the run from `c` halts with probability `1`. -/
def sureCharge (P : Program) (prm : DBParams) (gate : Program → Bool) (slack : Nat) (c : Config)
    (q : Nat × Nat) : Nat × Nat :=
  if gate P ∧ q.1 < potD ∧ potD ≤ q.1 + slack ∧ sureCheck P prm c.pc c.regs then (potD, potD)
  else q

/-- `chargerTable prm`, with `sureCharge` on its charges. -/
def chargerSure (prm : DBParams) (gate : Program → Bool) (slack : Nat) : Charger BTable where
  build := (chargerTable prm).build
  charge P tb c :=
    let r := (chargerTable prm).charge P tb c
    (r.1, r.2.map (sureCharge P prm gate slack c))

end Chaitin.U2
