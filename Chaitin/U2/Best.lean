module

public import Chaitin.U2.Jobs
public import Chaitin.U2.RelDead
public import Chaitin.U2.LowPot
public import Chaitin.U2.EqClose
public import Chaitin.U2.SureHalt

/-!
# One explorer with every bound

`exploreText` walks the text tree adaptively: everything is in units of `2^{-R}` for a hard
maximum depth `R`, so a node with `b` bits left weighs `2^b`. A text node at a symbol boundary
with parser state `s` is expanded into its 16 symbols when `b ≥ 4` and `E ≤ 2^b · (pot s − potL s)`,
the width of its charges (`expands`), and is otherwise an open leaf. A text child on which the dead check on unfinished text (`TextCheck`)
holds adds nothing and is not walked. Below each complete program `exploreData` walks the data
bits from the state of `brentS`, with a leaf charge that keeps a state per program
(`Charger`): the state is built at the program's first configuration with all its data read, and
passed down to the data bits below it, so that `dataBound`'s table (`BTable`) is built once per
program instead of at every node (`chargerTable`). The dead check runs after the charge, and only
where the charge leaves it something to close (`needsDead`). A data node is expanded into its two bits when
its charge leaves at least `Ed` open. A charge may also say nothing (`none`): at a read past the
data that counts as the full weight `(0, D)`.

Where the run is still going after `fuel` steps with all its data read, the charge bounds it as
well. A data node is expanded only when its interval is wider than one unit
(`lo + 1 < hi`), since rounding down in a loop leaves `lo` one below `hi` for good.

An open text leaf `s` with `b` bits left is charged `2^b · pot s` from above and
`2^b · potL s` from below, both in units of `1 / potD`; the lower charge goes to `dlo`, with the
lower charges of the data leaves. The potential `pot` is `u2EqPot` by default (`u2Pot`, looking
ahead inside an unfinished `=`: `Chaitin.U2.EqClose`), and the lower
potential `potL` is `potLo` of `Chaitin.U2.LowPot`, whose `qOf` depends only on the finished code
`s.done`: `exploreTextQ` keeps it down the tree. At an open leaf inside `=` whose upper charge is
at least `E / 2^min`, the lower charge is the bound over the completions of the `=`
(`EqLook.leafLo`, with `eqDefault`, which also runs `B (=r,x,t) %` itself: `qOfN`). Both are `exploreTextWith`, the walk of the text
(`walkText`) with a state carried down.
Soundness: `Chaitin.U2.Ω_U2_bounds_with`, `Chaitin.U2.Ω_U2_bounds`.

The explorers take their parts bundled (`Parts`: dead check, text check, charger and the two
potentials; `Chaitin.U2.Kit` adds their soundness). The
default parts at depth `R` are `u2Parts R` (`u2Dead`, `textCheck`, `dataBound` with `dbAt R`, which
tightens the upper bound where `aDeadD` proves graph nodes dead (`DGraph.relHi`),
and `sureCheck` where the text leaves at least 32 bits (`u2ChargerAt R`), `u2EqPot` scaled at
open text by `exitOf` of its finished code (`hiX`, `Chaitin.U2.exitOf_sound`), `potLo`),
the default tally `u2Tally`, and
`u2JobVal`, `u2ChunkSum`, `u2JobsFrom` are the jobs of `Chaitin.U2.Jobs` with them, for chunked
certificates.
-/

@[expose] public section

namespace Chaitin.U2

/-! ## The explorer -/

/-- A leaf charge with a state `α` per program: `build P c` makes the state at the program's first
configuration `c` with all its data read; `charge P x c` gives the bounds `(lo, hi)` on `D` times
the halting mass at `c`, if it has them, and the state for the nodes below `c`. -/
structure Charger (α : Type) where
  /-- The state at the program's first read past the data. -/
  build : Program → Config → α
  /-- The bounds at a configuration, if any, and the state for the nodes below it. -/
  charge : Program → α → Config → α × Option (Nat × Nat)

/-- No charge: the full weight at every read past the data. -/
def Charger.full : Charger Unit := ⟨fun _ _ => (), fun _ _ _ => ((), none)⟩

/-- Whether a dead check can still close a node charged `q`: not where `q = (lo, 0)`, which
weighs nothing already, nor where `lo > 0`, since some run from there halts. -/
def needsDead (q : Option (Nat × Nat)) : Bool := q.all fun q => q.1 == 0 && q.2 != 0

/-- `dataBound` with one table per program: the table built at the first read past the data,
and a new one (for the nodes below) where a configuration is not in it. -/
def chargerTable (prm : DBParams) : Charger BTable where
  build P c := mkTable P prm c.pc c.regs
  charge P tb c :=
    match tb.findC c.pc c.regs with
    | some q => (tb, some q)
    | none =>
      let tb' := mkTable P prm c.pc c.regs
      (tb', tb'.findC c.pc c.regs)

/-- `chargerTable prm`, with `sureCharge` on its charges. -/
def chargerSure (prm : DBParams) (gate : Program → Bool) (slack : Nat) : Charger BTable where
  build := (chargerTable prm).build
  charge P tb c :=
    let r := (chargerTable prm).charge P tb c
    (r.1, r.2.map (sureCharge P prm gate slack c))

/-- The state at `c`: the one so far, or a new one. -/
def Charger.state {α : Type} (ch : Charger α) (P : Program) (x : Option α) (c : Config) : α :=
  match x with
  | some x => x
  | none => ch.build P c

/-- A data node, from the state of `brentS` on the current data, with `b` bits left and the
charger `ch` (state `x` so far, `none` before the first read past the data), in units of
`1 / D`. -/
def exploreData {α : Type} (dead : DeadCheck) (D : Nat) (ch : Charger α) (Ed : Nat) (P : Program) :
    Option α → Nat → Nat → Config → Config → Nat → Nat → Tally
  | x, b, n, sp, c, pow, lam =>
    .dnode +
    match brentS P n sp c pow lam with
    | .halt => .ofHalt (2 ^ b)
    | .fatal | .loops => 0
    | .undecided c =>
      if c.input.isEmpty then
        let q := (ch.charge P (ch.state P x c) c).2
        if needsDead q && dead P c.pc c.regs then 0
        else
          match q with
          | some q => .ofData (2 ^ b * q.1) (2 ^ b * q.2)
          | none => .ofUndec (2 ^ b)
      else if dead P c.pc c.regs then 0
      else .ofUndec (2 ^ b)
    | .eof m sp c pow lam =>
      let r := ch.charge P (ch.state P x c) c
      if needsDead r.2 && dead P c.pc c.regs then 0
      else
        let q := r.2.getD (0, D)
        match b with
        | 0 => .ofData q.1 q.2
        | b + 1 =>
          if q.1 + 1 < q.2 ∧ Ed ≤ 2 ^ (b + 1) * (q.2 - q.1) then
            exploreData dead D ch Ed P (some r.1) b m (sp.push false) (c.push false) pow lam +
              exploreData dead D ch Ed P (some r.1) b m (sp.push true) (c.push true) pow lam
          else .ofData (2 ^ (b + 1) * q.1) (2 ^ (b + 1) * q.2)

/-- A complete program with the data `d` and `b` bits left. -/
def exploreDataS {α : Type} (dead : DeadCheck) (D : Nat) (ch : Charger α) (Ed : Nat) (P : Program)
    (fuel b : Nat) (d : List Bool) : Tally :=
  exploreData dead D ch Ed P none b fuel (P.start d) (P.start d) 1 0

/-- Whether a text node with `n` bits left and the charges `hi` (`pot`) and `lo` (`potL`) is
expanded at the threshold `E`: `E ≤ 2^n · (hi − lo)`, the width of its charges, since a node whose
charges are close is not worth expanding. -/
def expands (E n hi lo : Nat) : Bool := decide (E ≤ 2 ^ n * (hi - lo))

/-- The parts of the combined explorer: a dead check, a text check, a charger and the two
potentials, in units of `1 / potD`. `Chaitin.U2.Kit` adds their soundness. -/
structure Parts (α : Type) where
  /-- The check that no run from a configuration halts. -/
  dead : DeadCheck
  /-- The check that no word below open text halts. -/
  chk : TextCheck
  /-- The charge at a read past the data. -/
  ch : Charger α
  /-- The potential: an upper bound below open text. -/
  pot : PState → Nat
  /-- The lower potential: a lower bound below open text. -/
  potL : PState → Nat
  /-- Whether `exploreTextS` scales the upper charge of open text by `exitOf` of its finished
  code (`hiX`). -/
  exit : Bool := false

/-- The combined walk of the text (`walkText`) with the parts `K`, except that the lower potential
is `potL x s` in the test for expanding and `leafL n x s` at an open leaf with `n` bits left, with
the state `x : β` carried down by `next`. -/
def exploreTextWith {α β : Type} (K : Parts α) (fuel : Nat) (potL : β → PState → Nat)
    (leafL : Nat → β → PState → Nat) (next : β → PState → β) (E Ed : Nat) (b : Nat) (x : β)
    (s : PState) : Tally :=
  walkText 0 (· + ·) .tnode K.chk (fun n x s => expands E n (K.pot s) (potL x s))
    (fun n x s => .tnode + .ofText (2 ^ n * leafL n x s) (2 ^ n * K.pot s))
    (fun b _ _ _ P d => exploreDataS K.dead potD K.ch Ed P fuel b d) (fun x _ s' => next x s') b x s

/-- The texts below the parser state `s`, at a symbol boundary, with `b` bits left and the parts
`K`. -/
def exploreText {α : Type} (K : Parts α) (fuel : Nat) (E Ed : Nat) (b : Nat) (s : PState) :
    Tally :=
  exploreTextWith K fuel (fun _ => K.potL) (fun _ _ => K.potL) (fun _ _ => ()) E Ed b () s

/-- `exploreText` with the lower potential `potLoWith F prm` in place of `K.potL`, keeping `qOf`
of the nearest ancestor's finished code (`qc`, `Chaitin.U2.exploreTextQ_sound`), and at the open
leaves `EqLook.leafLo` with `e`. -/
def exploreTextQ {α : Type} (K : Parts α) (fuel : Nat) (F : Array Nat) (prm : DBParams)
    (e : EqLook) (E Ed : Nat) (b : Nat) (qc : List Instr × Nat) (s : PState) : Tally :=
  exploreTextWith K fuel (fun qc s => potLoQ F s qc.2)
    (fun n qc s => e.leafLo F prm E n (K.pot s) (Thunk.mk fun _ => eqGraph prm s.done) s qc.2)
    (fun qc s' => qCache prm qc s'.done) E Ed b qc s

/-! ## Sharing among siblings

The children of a text node that finish the same instruction (the four opcodes after it) have
the same finished code and registers, so the same text check and the same `qOf`; and the child
`%` is the program `Q` of `qOf`, whose table at its first read `qOf` builds when it takes
`dataLo` there, and the same graph `eqGraph` for the bound inside `=`. `exploreTextS` computes them
once per node, at its first child after an opcode (`Memo`): the check and, where it fails, `qOf`
and the table, which that child itself needs then; and the graph lazily. It keeps the graph down
the tree while the finished code stays the same (`gCache`), and gives the same tally as
`exploreTextQ` (`Chaitin.U2.exploreTextS_eq`) when the text check depends only on the finished
code and the registers at an instruction boundary and the charger builds its states as
`chargerTable` does (`K.ch.build = (chargerTable prm).build`, as `chargerSure` does). The table is
not in a `Thunk`, whose value the runtime marks as shared between threads, which makes every
later reference count change on it atomic. -/

/-- What the children of a text node at an instruction boundary share. -/
structure Memo where
  /-- The finished code and the registers of the first such child. -/
  key : List Instr × Nat
  /-- Whether the text check holds there. -/
  dead : Bool
  /-- `qOfTab` of its finished code where the text check fails (unused where it holds). -/
  q : Nat × Option (Config × BTable)
  /-- `eqGraph` of its finished code. -/
  g : Thunk (Option DGraph)
  /-- `exitOf` of its finished code where the text check fails (`potD` where it holds). -/
  x : Nat

/-- The memo of the children of `s`: that of its first child after an opcode (`+ = & !`) at an
instruction boundary. -/
def memoAt (chk : TextCheck) (prm : DBParams) (s : PState) : Option Memo :=
  (([8, 10, 11, 12] : List Code).findSome? fun c =>
      (feed s c).filter fun s' => s'.finish.isNone && s'.atBoundary).map fun s0 =>
    let dead := chk s0
    let qx := if dead then ((0, none), potD) else qxOfTab prm s0.done
    ⟨(s0.done, s0.nregs), dead, qx.1, Thunk.mk fun _ => eqGraph prm s0.done, qx.2⟩

/-- The parts `K` with the upper potential that `exploreTextS` charges: `K.pot` scaled by `exitOf`
of the finished code where `K.exit` (`hiX`), and `K.pot` otherwise (`Parts.withX_of_not`). -/
def Parts.withX {α : Type} (K : Parts α) (prm : DBParams) : Parts α :=
  { K with pot := fun s => hiX K.exit (K.pot s) (exitOf prm s.done) s, exit := false }

/-- The memo, if it is for the child `s'`. -/
def Memo.for (m : Option Memo) (s' : PState) : Option Memo :=
  m.filter fun mm => s'.atBoundary && decide (mm.key = (s'.done, s'.nregs))

/-- The data below the complete program `P` with the data `d` and `b` bits left, starting from
the memo's table where `P` is its `Q` run on the empty data for `qFuel` steps and the text check
fails at its siblings (so that they need `qOf` and the table is built for them anyway). -/
def exploreDataM (K : Parts BTable) (fuel Ed : Nat) (m : Option Memo) (P : Program) (b : Nat)
    (d : List Bool) : Tally :=
  let x : Option BTable :=
    match m with
    | some mm =>
      if fuel = qFuel ∧ d = [] ∧ P = progQ mm.key.1 ∧ mm.dead = false then mm.q.2.map (·.2)
      else none
    | none => none
  exploreData K.dead potD K.ch Ed P x b fuel (P.start d) (P.start d) 1 0

/-- `exploreTextQ` with the text check, `qOf`, the table of `%` and the graph of `eqGraph` shared
among the children at an instruction boundary, and the graph `g` of `s.done` kept down the tree
(`Chaitin.U2.exploreTextS_eq`). -/
def exploreTextS (K : Parts BTable) (fuel : Nat) (F : Array Nat) (prm : DBParams) (e : EqLook)
    (E Ed : Nat) : Nat → List Instr × Nat → Nat → Thunk (Option DGraph) → PState → Tally
  | b + 4, qc, xc, g, s =>
    let hi := hiX K.exit (K.pot s) xc s
    let lo := potLoQ F s qc.2
    if expands E (b + 4) hi lo then
      let m := memoAt K.chk prm s
      (List.finRange 16).foldr (init := .tnode) fun c acc =>
        (match feed s c with
          | none => 0
          | some s' =>
            match s'.finish with
            | some (P, d) => exploreDataM K fuel Ed m P b d
            | none =>
              match (if s'.atBoundary then Memo.for m s' else none) with
              | some mm =>
                if mm.dead then 0
                else exploreTextS K fuel F prm e E Ed b (mm.key.1, mm.q.1) mm.x mm.g s'
              | none =>
                if K.chk s' then 0
                else exploreTextS K fuel F prm e E Ed b (qCache prm qc s'.done)
                  (xCache K.exit prm qc xc s'.done) (gCache prm qc g s'.done) s') + acc
    else .tnode + .ofText (2 ^ (b + 4) * e.leafLo F prm E (b + 4) hi g s qc.2) (2 ^ (b + 4) * hi)
  | b, qc, xc, g, s =>
    .tnode + .ofText (2 ^ b * e.leafLo F prm E b (hiX K.exit (K.pot s) xc s) g s qc.2)
      (2 ^ b * hiX K.exit (K.pot s) xc s)

/-- The combined tally of `Ω_U2` with depth at most `R`, for any parts, in units of
`1 / potD`. -/
def u2TallyWith {α : Type} (K : Parts α) (fuel R E Ed : Nat) : Tally :=
  exploreText K fuel E Ed R PState.init

/-- The second cap of `u2Dead`. A smaller cap merges more values, so a search that runs out of
budget at `deadCap` can close at it: reading loops that count a register up, for one. -/
def deadRetryCap : Nat := 8

/-- A dead check: `deadFrom` at the cap `cap` with the budget `budget`; where that fails, at
`deadRetryCap`; and where that fails too and `rel` holds, the relational check `aDeadWith` at the
cap `rcap` with the budget `rbudget`. Compiled code runs `deadWithF`, which tries the two caps in
the other order. -/
def deadWith (cap budget : Nat) (rel : Bool) (rcap rbudget : Nat) : DeadCheck :=
  fun P pc regs =>
    deadFrom P cap budget pc regs || deadFrom P deadRetryCap budget pc regs ||
      (rel && aDeadWith P rcap rbudget pc regs)

/-- `deadWith`, trying `deadRetryCap` before `cap` (`deadWith_eq_fast`). In the data walks of
deep jobs a search at `deadCap` that `deadRetryCap` closes runs out of its budget, and one that
`deadRetryCap` does not close hardly ever closes at `deadCap`, so this order spends less. -/
def deadWithF (cap budget : Nat) (rel : Bool) (rcap rbudget : Nat) : DeadCheck :=
  fun P pc regs =>
    deadFrom P deadRetryCap budget pc regs || deadFrom P cap budget pc regs ||
      (rel && aDeadWith P rcap rbudget pc regs)

@[csimp] theorem deadWith_eq_fast : @deadWith = @deadWithF := by
  funext cap budget rel rcap rbudget P pc regs
  simp only [deadWith, deadWithF]
  cases deadFrom P cap budget pc regs <;> cases deadFrom P deadRetryCap budget pc regs <;> rfl

/-- The dead check of the combined explorer: `deadWith` with the default caps and budgets and
the relational check `aDead`, which keeps exact differences between registers and so closes
loops that move two registers in step. -/
def u2Dead : DeadCheck := deadWith deadCap deadBudget true deadCap deadBudget

/-- `dataBound` with `dbDefault`, one table per program. -/
def u2Charger : Charger BTable := chargerTable dbDefault

/-- Whether the text of `P` leaves at least 32 of `R` bits (`Program.textBits`): below it, a
data leaf one unit of `1 / potD` wide can still be `2^{-R}` wide. -/
def sureGate (R : Nat) (P : Program) : Bool := decide (P.textBits + 32 ≤ R)

/-- The default charger at depth `R`: `dataBound` with `dbAt R`, one table per program, with the
charge `(potD, potD)` where its lower end is `potD − 1`, `sureGate R` holds and `sureCheck` proves that the run halts with probability
`1`. -/
def u2ChargerAt (R : Nat) : Charger BTable := chargerSure (dbAt R) (sureGate R) 1

/-- The potential of the table `mkPotTable`. -/
def u2Pot : PState → Nat :=
  let tb := mkPotTable potRounds
  tb.potIf tb.ok

/-- The potential of the certificates: `u2Pot`, looking 3 symbols ahead inside an unfinished `=`
(`eqPot`), where a symbol that closes it adds nothing if the closed text is dead by `textDead` at
the text check's cap and budget. -/
def u2EqPot : PState → Nat := eqPot (textDead textCap textBudget) u2Pot 3

/-- The default parts at depth `R`: `u2Dead`, `textCheck`, `u2ChargerAt R`, `u2EqPot`, `potLo`,
with open text's upper charge scaled by `exitOf` (`exit`). -/
def u2Parts (R : Nat) : Parts BTable where
  dead := u2Dead
  chk := textCheck
  ch := u2ChargerAt R
  pot := u2EqPot
  potL := potLo
  exit := true

/-- The default tally: `u2TallyWith (u2Parts R)` with the bound inside `=` at the open leaves
(`eqDefault`), with `qOf` cached and shared among siblings (`Chaitin.U2.exploreTextQ_sound`,
`Chaitin.U2.exploreTextS_eq`). -/
def u2Tally (fuel R E Ed : Nat) : Tally :=
  exploreTextS (u2Parts R) fuel slTable (dbAt R) eqDefault E Ed R ([], qOf (dbAt R) [])
    (xOf (u2Parts R).exit (dbAt R) []) (Thunk.mk fun _ => eqGraph (dbAt R) []) PState.init

/-- `(lo, hi)`: `lo / 2^R ≤ Ω_U2 ≤ hi / 2^R` (`Chaitin.U2.Ω_U2_bounds`). -/
def u2Bounds (fuel R E Ed : Nat) : Nat × Nat :=
  let t := u2Tally fuel R E Ed
  (t.lo potD, t.hi potD)

/-! ## Jobs -/

/-- The combined tally below a job of `Chaitin.U2.Jobs`, whose bits left now count to `R`, with
the lower potential `potLoWith F prm` and `qOf` cached, and `EqLook.leafLo` with `e` at the open
leaves (`Chaitin.U2.jobValQ_sound`). -/
def jobValQ {α : Type} (K : Parts α) (F : Array Nat) (prm : DBParams) (e : EqLook)
    (fuel E Ed : Nat) (j : Job) : Tally :=
  match j.state.finish with
  | some (P, d) => exploreDataS K.dead potD K.ch Ed P fuel j.bits d
  | none =>
    if K.chk j.state then 0
    else exploreTextQ K fuel F prm e E Ed j.bits (j.state.done, qOf prm j.state.done) j.state

/-- `jobValQ` with the checks and tables shared among siblings (`exploreTextS`,
`Chaitin.U2.jobValS_eq`). -/
def jobValS (K : Parts BTable) (F : Array Nat) (prm : DBParams) (e : EqLook) (fuel E Ed : Nat)
    (j : Job) : Tally :=
  match j.state.finish with
  | some (P, d) => exploreDataS K.dead potD K.ch Ed P fuel j.bits d
  | none =>
    if K.chk j.state then 0
    else exploreTextS K fuel F prm e E Ed j.bits (j.state.done, qOf prm j.state.done)
      (xOf K.exit prm j.state.done) (Thunk.mk fun _ => eqGraph prm j.state.done) j.state

/-- The depth of the words of a job of `u2Jobs splits R`: `R`, the bits of its path of symbols
and its bits left. -/
def Job.depth (j : Job) : Nat := 4 * j.path.length + j.bits

/-- The tally of a job with the default instance of the combined explorer, at its depth. -/
def u2JobVal (fuel E Ed : Nat) (j : Job) : Tally :=
  jobValS (u2Parts j.depth) slTable (dbAt j.depth) eqDefault fuel E Ed j

/-- The weights of the jobs `a` to `a + n - 1`: what a slice certificate states. -/
def u2ChunkSum (fuel E Ed R : Nat) (splits : List (List Nat)) (a n : Nat) : Weights :=
  (((((u2Jobs splits R).drop a).take n).map (u2JobVal fuel E Ed)).sum).weights

/-- The weights of the jobs from `a` on. -/
def u2JobsFrom (fuel E Ed R : Nat) (splits : List (List Nat)) (a : Nat) : Weights :=
  ((((u2Jobs splits R).drop a).map (u2JobVal fuel E Ed)).sum).weights

theorem u2JobsFrom_step {fuel E Ed R : Nat} {splits : List (List Nat)} {a n b : Nat}
    {x y : Weights} (hx : u2ChunkSum fuel E Ed R splits a n = x)
    (hy : u2JobsFrom fuel E Ed R splits b = y) (hab : a + n = b := by rfl) :
    u2JobsFrom fuel E Ed R splits a = x + y := by
  subst hab hx hy
  unfold u2JobsFrom u2ChunkSum
  calc _ = ((((u2Jobs splits R).drop a).take n ++
        ((u2Jobs splits R).drop a).drop n).map (u2JobVal fuel E Ed)).sum.weights := by
        rw [List.take_append_drop]
    _ = _ := by rw [List.map_append, List.sum_append, Tally.weights_add, List.drop_drop]

theorem u2JobsFrom_of_length {fuel E Ed R : Nat} {splits : List (List Nat)} {a : Nat}
    (h : (u2Jobs splits R).length ≤ a) : u2JobsFrom fuel E Ed R splits a = 0 := by
  simp [u2JobsFrom, List.drop_eq_nil_of_le h, Tally.weights_zero]

/-- The threshold for open mass below `2^{-t}`, in the units `2^{-R} / potD` of `exploreText`
(`omega u2-best R t td` runs `u2Tally fuel R (u2Thresh R t) (u2Thresh R td)`). -/
def u2Thresh (R t : Nat) : Nat := 2 ^ (R + 32) / 2 ^ t

/-- The predicted cost of a job: `2^bits · u2Pot`. It only orders the jobs (`runOrder`); the
explorer's upper charge is `u2EqPot`. -/
def Job.weight (j : Job) : Nat := 2 ^ j.bits * u2Pot j.state

/-- The jobs, heaviest first by `Job.weight`, the order in which `omega u2-run` hands a slice's
jobs to the threads, so that no heavy job starts last. A permutation, so it changes no sum. -/
def runOrder (jobs : List Job) : List Job := jobs.mergeSort fun a b => b.weight ≤ a.weight

end Chaitin.U2
