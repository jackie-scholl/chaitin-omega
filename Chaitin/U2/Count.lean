import Chaitin.U2.Dead
import Std.Data.HashSet

/-!
# Exact halting counts for U2

`countU2 maxLen fuel` counts the halting words of each length up to `maxLen` bits. It walks the
program texts symbol by symbol through `feed`, and below each complete text it walks the data
bit by bit, following the run: between two reads the run is deterministic, so each read is a
node with two children, and a run that reaches `%` at depth `m` is one halting word of
`4k + m` bits. Runs that would read a bit past `maxLen` are dropped, since every word they
could halt on is longer.

No word is ever called non-halting because of a step cutoff. A run between reads ends in one
of:
* `%`, an illegal branch, or a read, each exactly;
* an exact repeat of `(pc, registers)` (Brent's cycle detection), so it loops without reading;
* after `fuel` steps, the abstract check `aDead` below. If it proves that `%` is unreachable
  for every future input, the subtree has no halting word. Otherwise the run is counted in
  `unknown` at its current length, and every count from that length on is unproved.

`aDead` is also tried at read nodes with at least `pruneAt` bits of budget left, to cut
subtrees that read forever without halting.

## The abstract check

An abstract register is `exact n` (`n < T`) or `ge n` (any value `≥ n`, `n ≤ T`), so there are
finitely many abstract configurations. The abstract step covers the concrete one for every
data bit: `!R` gives `exact 0` and `exact 1`; `+` adds lower bounds; `=R1,X,R3` takes the
equal branch unless the values are provably different, refining both sides to their meet,
and the unequal branch unless they are provably equal (the same register, or equal exact
values), refining `ge n ≠ exact n` to `ge (n+1)`; the jump goes to every label the abstract
`R3` allows. A worklist collects the configurations reachable from the start. If it closes
within the budget and none is at `%`, no run from the start ever halts, whatever the data.
-/

namespace Chaitin.U2

/-- The cap for abstract values (`DVal`, `Chaitin.U2.Dead`), the same as `deadFrom`'s in the
explorer. -/
def aT : Nat := deadCap

/-- An abstract configuration. `rel[i * n + j]`, when known, is the exact difference
`x_j - x_i` of the registers `i` and `j`, with `|d| ≤ aT`. -/
structure AConf where
  /-- The label of the next instruction. -/
  pc : Nat
  /-- The abstract register values. -/
  regs : Array DVal
  /-- The known differences between registers, `n × n` row by row. -/
  rel : Array (Option Int)
  deriving DecidableEq, Hashable, Repr

/-- The abstract value of register `r` (exactly `0` if out of range). -/
def AConf.get (a : AConf) (r : Nat) : DVal := a.regs.getD r (.exact 0)

/-- The known difference `x_j - x_i`. -/
def AConf.d (a : AConf) (i j : Nat) : Option Int :=
  if i = j then some 0 else (a.rel.getD (i * a.regs.size + j) none)

/-- The abstract value of an operand, a constant widened to the cap `aT`. -/
def AConf.val (a : AConf) : Arg → DVal
  | .reg r => a.get r
  | .const k => (DVal.exact k).norm aT

/-- Move to the next instruction. -/
def AConf.adv (a : AConf) : AConf := { a with pc := a.pc + 1 }

/-- Forget a difference larger than the cap `aT`. -/
def capDiff (e : Option Int) : Option Int :=
  match e with
  | some k => if k.natAbs ≤ aT then some k else none
  | none => none

/-- Give register `r` the value `v`, with `row j` the known differences `x_j - x_r` after the
assignment. Differences between exact values are filled in. -/
def AConf.assign (a : AConf) (r : Nat) (v : DVal) (row : Nat → Option Int) : AConf := Id.run do
  let n := a.regs.size
  let v := v.norm aT
  let regs := a.regs.setIfInBounds r v
  let mut rel := a.rel
  for j in [0:n] do
    if j ≠ r then
      let e := match row j, v, regs.getD j (.exact 0) with
        | some k, _, _ => some k
        | none, .exact p, .exact q => some ((q : Int) - p)
        | none, _, _ => none
      let e := capDiff e
      rel := (rel.setIfInBounds (r * n + j) e).setIfInBounds (j * n + r) (e.map (- ·))
  return { a with regs := regs, rel := rel }

/-- The known facts when `x_r = x_s`: both get the differences either one has. -/
def AConf.unify (a : AConf) (r s : Nat) : AConf := Id.run do
  let n := a.regs.size
  let mut rel := a.rel
  for j in [0:n] do
    let e := match a.d r j with
      | some k => some k
      | none => a.d s j
    for i in [r, s] do
      if i ≠ j then
        rel := (rel.setIfInBounds (i * n + j) e).setIfInBounds (j * n + i) (e.map (- ·))
  return { a with rel := rel }

/-- The configurations at every label that an abstract `R3` value allows. -/
def AConf.jumps (a : AConf) (size : Nat) : DVal → List AConf
  | .exact l => if l < size then [{ a with pc := l }] else []
  | .ge l => (List.range' l (size - l)).map fun l => { a with pc := l }

/-- The value, if it is exact. -/
def DVal.exactVal? : DVal → Option Nat
  | .exact p => some p
  | .ge _ => none

/-- The abstract successors, or `none` at `%`. -/
def asucc (P : Program) (a : AConf) : Option (List AConf) :=
  match P.body[a.pc]? with
  | none => some []
  | some .halt => none
  | some (.read r) =>
    some [(a.assign r (.exact 0) fun _ => none).adv, (a.assign r (.exact 1) fun _ => none).adv]
  | some (.set r x) =>
    match x with
    | .const k => some [(a.assign r (.exact k) fun _ => none).adv]
    | .reg s =>
      if s = r then some [a.adv]
      else some [(a.assign r (a.get s) fun j => a.d s j).adv]
  | some (.add r x) =>
    let A := a.get r
    match x with
    | .const k => some [(a.assign r (A.add (.exact k)) fun j => (a.d r j).map (· - k)).adv]
    | .reg s =>
      let B := a.get s
      if s = r then
        some [(a.assign r (A.add A) fun j =>
          match a.d r j, A.exactVal? with
          | some e, some p => some (e - p)
          | _, _ => none).adv]
      else
        -- `x_j - (x_r + x_s)`, from `x_j - x_r` and `x_s`, or from `x_j - x_s` and `x_r`.
        some [(a.assign r (A.add B) fun j =>
          if j = s then (A.exactVal?).map fun p => -(p : Int)
          else match a.d r j, B.exactVal?, a.d s j, A.exactVal? with
            | some e, some q, _, _ => some (e - q)
            | _, _, some e, some p => some (e - p)
            | _, _, _, _ => none).adv]
  | some (.eq r x t) =>
    let A := a.get r
    let B := a.val x
    let known : Option Bool := match x with
      | .reg s => (a.d r s).map (· == 0)
      | .const _ => none
    let canEq := known.getD (A.canEq B)
    let canNeq := match known with
      | some k => !k
      | none => match A, B with
        | .exact p, .exact q => p != q
        | _, _ => true
    let eqs :=
      if canEq then
        let m := A.meet B
        let a1 := match x with
          | .reg s => ((a.unify r s).assign r m fun j => a.d r j |>.orElse fun _ => a.d s j)
          | .const _ => a.assign r m fun j => a.d r j
        let a1 := match x with
          | .reg s => { a1 with regs := a1.regs.setIfInBounds s (a1.get r) }
          | .const _ => a1
        a1.jumps P.body.size (a1.get t)
      else []
    let neqs :=
      if !canNeq then []
      else match A, B, x with
        | .ge p, .exact q, _ =>
          if p = q then [(a.assign r (.ge (p + 1)) fun j => a.d r j).adv] else [a.adv]
        | .exact p, .ge q, .reg s =>
          if p = q then [(a.assign s (.ge (q + 1)) fun j => a.d s j).adv] else [a.adv]
        | _, _, _ => [a.adv]
    some (eqs ++ neqs)

/-- Worklist search: `true` if the configurations reachable from the stack close within
`budget` steps and none is at `%`. -/
def aSearch (P : Program) : Nat → List AConf → Std.HashSet AConf → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | n + 1, a :: stack, seen =>
    match asucc P a with
    | none => false
    | some succ =>
      let (stack, seen) := succ.foldl (init := (stack, seen)) fun (st, sn) b =>
        if sn.contains b then (st, sn) else (b :: st, sn.insert b)
      aSearch P n stack seen

/-- The abstract configuration of concrete registers at label `pc`, with every difference that is
within the cap. -/
def AConf.ofConcrete (pc : Nat) (regs : Array Nat) : AConf :=
  let n := regs.size
  ⟨pc, regs.map fun v => (DVal.exact v).norm aT,
    (Array.range (n * n)).map fun k =>
      capDiff (some ((regs.getD (k % n) 0 : Int) - regs.getD (k / n) 0))⟩

/-- No run from `(pc, regs)` halts, for any data. -/
def aDead (P : Program) (budget pc : Nat) (regs : Array Nat) : Bool :=
  let a := AConf.ofConcrete pc regs
  aSearch P budget [a] ((∅ : Std.HashSet AConf).insert a)

/-! ## Running between reads -/

/-- How `runSeg` stops: at `%`, at a read (`pc` is the read's label), at a failure, at a
repeated configuration, or out of steps. `eqs` counts executions of `=`. -/
inductive Seg where
  | halt (eqs : Nat)
  | read (r pc : Nat) (regs : Array Nat) (eqs : Nat)
  | fatal
  | loops
  | unknown (pc : Nat) (regs : Array Nat)

/-- Run from `(pc, regs)` until `%`, a read, an illegal branch, an exact repeat, or `n` steps.
`(sp, sr)` is Brent's saved configuration, compared with each new one; it is replaced after
`pow` steps, and `pow` doubles. `eqs` counts executions of `=`. -/
def runSeg (P : Program) : Nat → Nat → Array Nat → Nat → Array Nat → Nat → Nat → Nat → Seg
  | 0, pc, regs, _, _, _, _, _ => .unknown pc regs
  | n + 1, pc, regs, sp, sr, pow, lam, eqs =>
    let next (pc' : Nat) (regs' : Array Nat) (eqs' : Nat) : Seg :=
      if pc' == sp && regs' == sr then .loops
      else if lam + 1 == pow then runSeg P n pc' regs' pc' regs' (2 * pow) 0 eqs'
      else runSeg P n pc' regs' sp sr pow (lam + 1) eqs'
    let val (x : Arg) : Nat := match x with
      | .reg r => regs.getD r 0
      | .const k => k
    match P.body[pc]? with
    | none => .fatal
    | some .halt => .halt eqs
    | some (.read r) => .read r pc regs eqs
    | some (.set r x) => next (pc + 1) (regs.setIfInBounds r (val x)) eqs
    | some (.add r x) => next (pc + 1) (regs.setIfInBounds r (regs.getD r 0 + val x)) eqs
    | some (.eq r x t) =>
      if regs.getD r 0 == val x then
        let l := regs.getD t 0
        if l < P.body.size then next l regs (eqs + 1) else .fatal
      else next (pc + 1) regs (eqs + 1)

/-! ## The counter -/

/-- A halting run with more executions of `=` than this is listed in `Counts.long`. -/
def longEqs : Nat := 1000

/-- The result of `countU2`. -/
structure Counts where
  /-- `halts[k]`: halting words of `k` bits. -/
  halts : Array Nat
  /-- `unknown[k]`: runs left undecided at `k` bits; counts from `k` bits on are unproved. -/
  unknown : Array Nat
  /-- The first 20 words left undecided. -/
  samples : Array String
  /-- The most executions of `=` in a halting run. -/
  maxEqs : Nat
  /-- A halting word that executes `=` `maxEqs` times. -/
  maxEqsWord : String
  /-- Halting words that execute `=` more than `longEqs` times. -/
  long : Array String
  deriving Repr

/-- No words counted, for lengths up to `maxLen`. -/
def Counts.empty (maxLen : Nat) : Counts :=
  let z := Array.replicate (maxLen + 1) 0
  ⟨z, z, #[], 0, "", #[]⟩

/-- A word as its program text followed by its data bits as `0`/`1` (both given reversed). -/
def wordString (text : List Code) (data : List Bool) : String :=
  Text.toString text.reverse ++ String.ofList (data.reverse.map fun b => if b then '1' else '0')

/-- Read nodes with at least this many bits left try `aDead` first. -/
def pruneAt : Nat := 4

/-- The search budget of `aDead`, the same as `deadFrom`'s in the explorer. -/
def aBudget : Nat := deadBudget

/-- The halting words below a complete text `text` (reversed) of `base` bits, from a run at
`(pc, regs)` that has read `depth` bits (`data`, reversed), with `budget` more bits allowed. -/
def countData (P : Program) (fuel base : Nat) (text : List Code) :
    Nat → Nat → List Bool → Nat → Array Nat → Nat → Counts → Counts
  | budget, depth, data, pc, regs, eqs, acc =>
    match runSeg P fuel pc regs pc regs 1 0 eqs with
    | .halt e =>
      let len := base + depth
      let acc := { acc with halts := acc.halts.modify len (· + 1) }
      let acc := if e > acc.maxEqs then { acc with maxEqs := e, maxEqsWord := wordString text data }
        else acc
      if e > longEqs then { acc with long := acc.long.push (wordString text data) } else acc
    | .fatal | .loops => acc
    | .unknown pc' regs' =>
      if aDead P aBudget pc' regs' then acc
      else
        { acc with unknown := acc.unknown.modify (base + depth) (· + 1),
                   samples := if acc.samples.size < 20 then acc.samples.push (wordString text data)
                     else acc.samples }
    | .read r pc' regs' e =>
      match budget with
      | 0 => acc
      | b + 1 =>
        if budget ≥ pruneAt && aDead P aBudget pc' regs' then acc
        else
          let acc := countData P fuel base text b (depth + 1) (false :: data) (pc' + 1)
            (regs'.setIfInBounds r 0) e acc
          countData P fuel base text b (depth + 1) (true :: data) (pc' + 1)
            (regs'.setIfInBounds r 1) e acc

/-- Walk the texts below the parser state `s` (`k` symbols, `text` reversed); `budget` more
symbols are allowed, and `maxLen` bits in all. -/
def countText (fuel maxLen : Nat) : Nat → Nat → List Code → PState → Counts → Counts
  | 0, _, _, _, acc => acc
  | b + 1, k, text, s, acc =>
    (List.finRange 16).foldl (init := acc) fun acc c =>
      match feed s c with
      | none => acc
      | some s' =>
        match s'.finish with
        | some (P, _) =>
          let base := 4 * (k + 1)
          countData P fuel base (c :: text) (maxLen - base) 0 [] 0
            (Array.replicate P.nregs 0) 0 acc
        | none => countText fuel maxLen b (k + 1) (c :: text) s' acc

/-- Exact halting counts of U2 for every length up to `maxLen` bits (see the module doc). -/
def countU2 (maxLen fuel : Nat) : Counts :=
  countText fuel maxLen (maxLen / 4) 0 [] PState.init (Counts.empty maxLen)

/-- The first `k` lengths with no undecided run: every count below the returned length is
exact. -/
def Counts.exactBelow (r : Counts) : Nat :=
  (r.unknown.toList.findIdx? (· ≠ 0)).getD r.unknown.size

/-- The halting words of exactly `len` bits, rendered with `wordString`. -/
def haltingWordsU2 (len fuel : Nat) : List String :=
  go (len / 4) 0 [] PState.init
where
  /-- Walk the texts below `s` (`k` symbols, `text` reversed), with `budget` more symbols. -/
  go : Nat → Nat → List Code → PState → List String
  | 0, _, _, _ => []
  | b + 1, k, text, s =>
    (List.finRange 16).flatMap fun c =>
      match feed s c with
      | none => []
      | some s' =>
        match s'.finish with
        | some (P, _) =>
          let base := 4 * (k + 1)
          if base ≤ len then data P (c :: text) base (len - base) [] 0 (Array.replicate P.nregs 0)
          else []
        | none => go b (k + 1) (c :: text) s'
  /-- The halting data strings of exactly `budget` more bits from `(pc, regs)` (`d` reversed). -/
  data (P : Program) (text : List Code) (base : Nat) :
      Nat → List Bool → Nat → Array Nat → List String
  | budget, d, pc, regs =>
    match runSeg P fuel pc regs pc regs 1 0 0 with
    | .halt _ => if budget = 0 then [wordString text d] else []
    | .read r pc' regs' _ =>
      match budget with
      | 0 => []
      | b + 1 =>
        data P text base b (false :: d) (pc' + 1) (regs'.setIfInBounds r 0) ++
          data P text base b (true :: d) (pc' + 1) (regs'.setIfInBounds r 1)
    | _ => []

/-- A check of `countU2` that shares only `feed` with it: every word of at most `maxLen` bits
that `BState.feedBit` parses, data included, run by `run` for `fuel` steps. It gives a lower
bound on each count, and the exact count once `fuel` covers every halting run. Data is extended
only where the run on it reaches the end of the data (`eof`): otherwise the run on every
extension takes the same steps and ends the same way, except that `%` with data left is fatal. -/
def bruteU2 (maxLen fuel : Nat) : Array Nat :=
  go maxLen 0 BState.init (Array.replicate (maxLen + 1) 0)
where
  /-- Walk the program texts below the bit parser state `s` of `len` bits, `budget` more bits
  allowed. -/
  go : Nat → Nat → BState → Array Nat → Array Nat
  | budget, len, s, acc =>
    match s.ps.finish with
    | some (P, _) => data P budget len [] acc
    | none =>
      match budget with
      | 0 => acc
      | b + 1 =>
        let acc := match s.feedBit false with
          | some s' => go b (len + 1) s' acc
          | none => acc
        match s.feedBit true with
        | some s' => go b (len + 1) s' acc
        | none => acc
  /-- The data strings of at most `budget` more bits (`d` reversed), each run on its own. -/
  data (P : Program) : Nat → Nat → List Bool → Array Nat → Array Nat
  | budget, len, d, acc =>
    match run P fuel (P.start d.reverse), budget with
    | .halt, _ => acc.modify len (· + 1)
    | .eof, b + 1 => data P b (len + 1) (true :: d) (data P b (len + 1) (false :: d) acc)
    | _, _ => acc

end Chaitin.U2
