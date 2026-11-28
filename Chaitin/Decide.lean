import Chaitin.Machine

/-!
# Executable deciders

`classify` sorts a prefix `p` into one of:
* `halts`: `p` halts.
* `dead`: no word extending `p` (including `p`) halts.
* `split`: `p` itself does not halt; its extensions are undecided.
* `unknown`: nothing proved (for example, the run is longer than the fuel).

`stateVerdict` adds two deciders to `classifyState`: unreachable `%` and counters. Proofs of
these claims are in `Chaitin.Bounds` and `Chaitin.Deciders`.
-/

namespace Chaitin

inductive Outcome where
  | halt
  | fatal
  | eof
  /-- A configuration repeated, so the run never stops. -/
  | loops
  | unknown
  deriving DecidableEq, Repr

/-- The instruction at `c.pc` is a read. -/
def Program.readsAt (P : Program) (c : Config) : Bool :=
  match P.body[c.pc]? with
  | some (.read _) => true
  | _ => false

/-- Run for at most `n` steps, remembering configurations to detect exact repeats. A read
forgets them: the input only shrinks at reads, so no later configuration equals an earlier
one. -/
def runCycle (P : Program) : Nat → List Config → Config → Outcome
  | 0, _, _ => .unknown
  | n + 1, seen, c =>
    if c ∈ seen then .loops
    else
      match step P c with
      | .next c' => runCycle P n (if P.readsAt c then [] else c :: seen) c'
      | .halt => .halt
      | .fatal => .fatal
      | .eof => .eof

inductive Verdict where
  | halts
  | dead
  | split
  | unknown
  deriving DecidableEq, Repr

def classifyState (fuel : Nat) (s : BState) : Verdict :=
  match s.ps.mode with
  | .data bits =>
    match buildProgram s.ps.done s.ps.nregs with
    | none => .dead
    | some P =>
      match runCycle P fuel [] (P.start bits) with
      | .halt => .halts
      | .fatal | .loops => .dead
      | .eof => .split
      | .unknown => .unknown
  | _ => .split

def classify (fuel : Nat) (p : Word) : Verdict :=
  match parse p with
  | none => .dead
  | some s => classifyState fuel s

/-! ## Unreachable `%`: control flow over the known instructions

`knownBody done` is the part of the body fixed by the finished instructions `done` (most recent
first): empty while they are all static `&`s, and otherwise a prefix of the body of every program
that extends them. `cfgDead K` holds when the instructions reachable from label `0` in the
control-flow graph of `K` stay inside `K` and none of them is `%` or `@`. Then no run of any
program whose body starts with `K` reaches `%`. `Chaitin.cfgDead_sound` proves it.
-/

def knownBody (done : List Instr) : List Instr := done.reverse.dropWhile isSet

/-- The labels instruction `i` at label `pc` can go to next, or `none` for `%` and `@`. -/
def cfgSucc (pc : Nat) : Instr → Option (List Nat)
  | .goto l | .jump _ l => some [l]
  | .eq _ _ l | .neq _ _ l => some [pc + 1, l]
  | .right _ | .left _ _ | .set _ _ | .read _ | .dump => some [pc + 1]
  | .goback _ | .halt => none

/-- Every label in `R` names an instruction of `K` whose successors are in `R`. -/
def cfgClosed (K : List Instr) (R : List Nat) : Bool :=
  R.all fun pc => match K[pc]? with
    | none => false
    | some i => match cfgSucc pc i with
      | none => false
      | some L => L.all (· ∈ R)

/-- Labels reachable from `todo`, by a worklist; `none` if it meets a dead end or runs out of
`n` steps. Only the result is checked (by `cfgClosed`), so this needs no proof. -/
def cfgReach (K : List Instr) : Nat → List Nat → List Nat → Option (List Nat)
  | 0, _, _ => none
  | _ + 1, [], seen => some seen
  | n + 1, pc :: todo, seen =>
    if pc ∈ seen then cfgReach K n todo seen
    else match K[pc]? with
      | none => none
      | some i => match cfgSucc pc i with
        | none => none
        | some L => cfgReach K n (L ++ todo) (pc :: seen)

def cfgDead (K : List Instr) : Bool :=
  match cfgReach K (3 * K.length + 2) [0] [] with
  | some R => 0 ∈ R && cfgClosed K R
  | none => false

/-! ## Counters: abstract interpretation of the registers

An abstract register value is an exact number, a number known only modulo 128 (the machine's
comparisons and `(` look only at the low 7 bits), or anything. Exact values above `wideBound`
are widened to their low 7 bits, so a counter such as `(a,1?0%` reaches finitely many abstract
configurations. An abstract configuration also keeps the data bits still known to be in the
input; after them the input is arbitrary, so one closed set of abstract configurations covers
every data extension. `counterDead P bits` searches for such a set that contains the start and
no configuration that could halt. `Chaitin.counterDead_sound` proves it.
-/

inductive AVal where
  | exact (n : Nat)
  | low (k : Nat)
  | top
  deriving DecidableEq, Repr

def wideBound : Nat := 128 * 128

def AVal.lowBits : AVal → Option Nat
  | .exact n => some (n % 128)
  | .low k => some k
  | .top => none

def AVal.mk (n : Nat) : AVal := if n < wideBound then .exact n else .low (n % 128)

/-- `128 v + x mod 128`. -/
def AVal.shl (v x : AVal) : AVal :=
  match v, x.lowBits with
  | .exact n, some k => AVal.mk (n * 128 + k)
  | _, some k => .low k
  | _, none => .top

def AVal.shr : AVal → AVal
  | .exact n => .exact (n / 128)
  | _ => .top

structure AConf where
  pc : Nat
  regs : Array AVal
  /-- Data bits known to come next; the input after them is arbitrary. -/
  input : List Bool
  deriving DecidableEq, Repr

def AConf.get (a : AConf) (r : Nat) : AVal := a.regs.getD r (.exact 0)

def AConf.put (a : AConf) (r : Nat) (v : AVal) : AConf :=
  { a with regs := a.regs.setIfInBounds r v }

def AConf.adv (a : AConf) : AConf := { a with pc := a.pc + 1 }

def AConf.val (a : AConf) : Operand → AVal
  | .reg r => a.get r
  | .const k => .exact k

def AVal.sameLow (x y : AVal) : Option Bool :=
  match x.lowBits, y.lowBits with
  | some p, some q => some (p == q)
  | _, _ => none

/-- The abstract successors of `a` under instruction `i`; `none` if `a` might halt. -/
def aexec (P : Program) (i : Instr) (a : AConf) : Option (List AConf) :=
  match i with
  | .goto l => some [{ a with pc := l }]
  | .jump r l => some [{ a.put r (.exact (a.pc + 1)) with pc := l }]
  | .goback r =>
    match a.get r with
    | .exact n => some (if n < P.body.size then [{ a with pc := n }] else [])
    | v => some (((List.range P.body.size).filter fun l =>
        match v.lowBits with
        | some k => l % 128 == k
        | none => true).map fun l => { a with pc := l })
  | .eq r x l =>
    match (a.get r).sameLow (a.val x) with
    | some true => some [{ a with pc := l }]
    | some false => some [a.adv]
    | none => some [{ a with pc := l }, a.adv]
  | .neq r x l =>
    match (a.get r).sameLow (a.val x) with
    | some true => some [a.adv]
    | some false => some [{ a with pc := l }]
    | none => some [a.adv, { a with pc := l }]
  | .right r => some [(a.put r (a.get r).shr).adv]
  | .left r x =>
    let a1 := a.put r ((a.get r).shl (a.val x))
    match x with
    | .reg r2 => some [(a1.put r2 (a1.get r2).shr).adv]
    | .const _ => some [a1.adv]
  | .set r x => some [(a.put r (a.val x)).adv]
  | .read r =>
    match a.input with
    | b :: bs => some [{ (a.put r (.exact (if b then 1 else 0))).adv with input := bs }]
    | [] => some [(a.put r (.exact 0)).adv, (a.put r (.exact 1)).adv]
  | .dump => some [a.adv]
  | .halt => if a.input = [] then none else some []

def astep (P : Program) (a : AConf) : Option (List AConf) :=
  match P.body[a.pc]? with
  | none => some []
  | some i => aexec P i a

/-- No configuration in `S` might halt, and `S` contains the successors of each of them. -/
def aClosed (P : Program) (S : List AConf) : Bool :=
  S.all fun a => match astep P a with
    | none => false
    | some L => L.all (· ∈ S)

/-- The abstract configurations reachable from `todo`; `none` if one might halt or the search
runs out of `n` steps. Only the result is checked (by `aClosed`). -/
def aReach (P : Program) : Nat → List AConf → List AConf → Option (List AConf)
  | 0, _, _ => none
  | _ + 1, [], seen => some seen
  | n + 1, a :: todo, seen =>
    if a ∈ seen then aReach P n todo seen
    else match astep P a with
      | none => none
      | some L => aReach P n (L ++ todo) (a :: seen)

def AConf.start (P : Program) (bits : List Bool) : AConf := ⟨0, P.init.map .exact, bits⟩

/-- Search budget, in worklist steps. -/
def counterBudget : Nat := 1000

def counterDead (P : Program) (bits : List Bool) : Bool :=
  let a0 := AConf.start P bits
  match aReach P counterBudget [a0] [] with
  | some S => a0 ∈ S && aClosed P S
  | none => false

/-! ## The combined verdict -/

/-- One of the two most recently finished instructions is `?` or `^`. A character finishes at
most one instruction besides a `/` or `%`, and if the known body is closed but was not closed
before that instruction, the instruction is reachable, so it can't fall through. The explorer
has checked every shorter prefix, so the unreachable-`%` check is only worth running here. -/
def newJump : List Instr → Bool
  | .goto _ :: _ | .jump _ _ :: _ | _ :: .goto _ :: _ | _ :: .jump _ _ :: _ => true
  | _ => false

/-- Where the unreachable-`%` check is worth running: just after an instruction is finished
(see `newJump`), and in data mode only before the first data bit, since it ignores the data. -/
def cfgWorthIt (s : BState) : Bool :=
  match s.ps.mode with
  | .data [] | .idle | .ops _ [] .none => s.n == 0 && newJump s.ps.done
  | _ => false

def counterCheck (s : BState) : Bool :=
  match s.ps.mode with
  | .data bits =>
    match buildProgram s.ps.done s.ps.nregs with
    | some P => counterDead P bits
    | none => false
  | _ => false

/-- The new deciders: unreachable `%` on the known instructions, then counters on complete
programs. `true` means no extension of the word halts. -/
def extraDead (s : BState) : Bool :=
  (cfgWorthIt s && cfgDead (knownBody s.ps.done)) || counterCheck s

/-- `classifyState`, then `extraDead` on the words it leaves open. -/
def stateVerdict (fuel : Nat) (s : BState) : Verdict :=
  match classifyState fuel s with
  | .halts => .halts
  | .dead => .dead
  | v => if extraDead s then .dead else v

/-! ## The fast explorer

`exploreS C pot r rev s` explores the words extending `rev.reverse`, whose parser state is `s`,
feeding one bit at a time instead of re-parsing each prefix. `C rev s` is the verdict on the
word `rev.reverse`. It returns `(h, q)`: `h` is the mass of the halting words found, in units of
`2^{-(|rev|+r)}`, and `q` bounds the mass of the words it could not settle, in units of
`2^{-(|rev|+r)} / E`, where `pot s` bounds the words extending a prefix with parser state `s`
in units of `2^{-|prefix|} / E`. With `pot = fun _ => 1` and `E = 1` this is the plain bound
`tail p ≤ 2^{-|p|}`. `Chaitin.exploreS_eq` proves it equal to `explore`.
-/

def addPair (x y : Nat × Nat) : Nat × Nat := (x.1 + y.1, x.2 + y.2)

def exploreS (C : List Bool → BState → Verdict) (pot : BState → Nat) :
    Nat → List Bool → BState → Nat × Nat
  | 0, rev, s =>
    match C rev s with
    | .halts => (1, 0)
    | .dead => (0, 0)
    | _ => (0, pot s)
  | r + 1, rev, s =>
    match C rev s with
    | .halts => (2 ^ (r + 1), 0)
    | .dead => (0, 0)
    | .unknown => (0, 2 ^ (r + 1) * pot s)
    | .split =>
      addPair (((s.feedBit false).map (exploreS C pot r (false :: rev))).getD (0, 0))
        (((s.feedBit true).map (exploreS C pot r (true :: rev))).getD (0, 0))

/-- The plain bounds: `(lo, hi)` with `lo / 2^r ≤ Ω ≤ hi / 2^r`, counting `2^{-|p|}` for every
prefix `p` left open. -/
def plainBounds (C : List Bool → BState → Verdict) (r : Nat) : Nat × Nat :=
  let x := exploreS C (fun _ => 1) r [] BState.init
  (x.1, x.1 + x.2)

/-- The base verdict, which ignores the word and looks only at its parser state. -/
def baseVerdict (fuel : Nat) (_ : List Bool) (s : BState) : Verdict := stateVerdict fuel s

/-! ## Counting halting words -/

structure Counts where
  /-- `halts[k]`: words of `k` bits that halt within the fuel. -/
  halts : Array Nat
  /-- `unknown[k]`: words of `k` bits that `stateVerdict` can't settle. -/
  unknown : Array Nat
  /-- The first 20 unknown words, rendered by `Word.toString`. -/
  samples : Array String

def Counts.add (acc : Counts) (v : Verdict) (rev : List Bool) : Counts :=
  match v with
  | .halts => { acc with halts := acc.halts.modify rev.length (· + 1) }
  | .unknown =>
    { acc with unknown := acc.unknown.modify rev.length (· + 1),
               samples := if acc.samples.size < 20
                 then acc.samples.push (Word.toString rev.reverse) else acc.samples }
  | _ => acc

/-- Classify every word extending `rev.reverse` (parser state `s`) with at most `budget` more
bits, adding the halting and unknown ones to `acc`. -/
def countFrom (fuel : Nat) : Nat → List Bool → BState → Counts → Counts
  | budget, rev, s, acc =>
    let v := stateVerdict fuel s
    match v, budget with
    | .split, b + 1 =>
      let acc := match s.feedBit false with
        | some s' => countFrom fuel b (false :: rev) s' acc
        | none => acc
      match s.feedBit true with
      | some s' => countFrom fuel b (true :: rev) s' acc
      | none => acc
    | _, _ => acc.add v rev

/-- Halting and unknown counts for every bit length up to `maxLen`, with `fuel` steps per run. -/
def countWords (maxLen fuel : Nat) : Counts :=
  let z := Array.replicate (maxLen + 1) 0
  countFrom fuel maxLen [] BState.init ⟨z, z, #[]⟩

/-- The halting words of exactly `len` bits, rendered by `Word.toString`. -/
def haltingWords (len fuel : Nat) : List String :=
  go len [] BState.init
where
  go : Nat → List Bool → BState → List String
    | budget, rev, s =>
      match stateVerdict fuel s, budget with
      | .halts, 0 => [Word.toString rev.reverse]
      | .split, b + 1 =>
        ((s.feedBit false).map (go b (false :: rev))).getD [] ++
          ((s.feedBit true).map (go b (true :: rev))).getD []
      | _, _ => []

end Chaitin
