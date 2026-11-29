import Chaitin.Cli
import Chaitin.U2.Jobs
import Std.Data.HashMap
import Std.Data.HashSet

/-!
`omega u2-profile r k [top] [fuel] [cap] [budget]`: where the gap of `u2-bounds r fuel cap budget
k` comes from and where its time goes. Untrusted CLI code: it is not used by any proof.

It walks the same tree as `u2TallyPotWith` with an instrumented copy of `exploreTP` and
`exploreDR` (`textI`, `dataI`, and `brentC`, which is `brentS` counting its steps), checks that
the totals equal the tally of `u2TallyPotWith`, and prints
* the gap split (open text, still reading, undecided);
* the `top` complete programs by mass still reading or undecided, with whether the set of
  configurations `(pc, regs)` reachable from the start over all data is finite (`reach`, a
  search capped at `reachCap` states, `!R` giving both 0 and 1), and the share of the gap held by
  programs whose reachable set is finite;
* the open text by parser key (`PState.key`, through `PState.kidx`) and by its first symbols;
* the time of `brentC` and `deadFrom`, their call counts, the steps of `brentC`, and the number
  of text and data nodes.
-/

namespace Chaitin.U2.Profile

open Chaitin.U2

instance : Inhabited Tally := ⟨0⟩

structure Stats where
  textNodes : Nat := 0
  textLeaves : Nat := 0
  programs : Nat := 0
  dataNodes : Nat := 0
  brentSteps : Nat := 0
  brentNs : Nat := 0
  deadCalls : Nat := 0
  deadTrue : Nat := 0
  deadNsTrue : Nat := 0
  deadNsFalse : Nat := 0
  /-- Calls on a `(pc, regs)` already checked for the same program. -/
  deadRepeats : Nat := 0
  /-- Open text by key index; the last entry is for the states without an index. -/
  byKey : Array Nat := Array.replicate (allKeys.length + 1) 0
  /-- Open text by its first `Env.prefixLens[i]` symbols. -/
  byPrefix : Array (Std.HashMap (List Nat) Nat) := #[]
  /-- Programs with mass still reading or undecided: that mass, and the text, last symbol first. -/
  progs : Array (Nat × Nat × List Nat) := #[]
  /-- Every program: the time of its data walk, its data nodes, and its text. -/
  progTimes : Array (Nat × Nat × List Nat) := #[]

structure Env where
  fuel : Nat
  cap : Nat
  budget : Nat
  k : Nat
  pot : PState → Nat
  prefixLens : Array Nat
  st : IO.Ref Stats

/-- `brentS`, with the number of steps it takes added to `s`. -/
def brentC (P : Program) : Nat → Nat → Config → Config → Nat → Nat → Stop × Nat
  | 0, s, _, c, _, _ => (.undecided c, s)
  | n + 1, s, sp, c, pow, lam =>
    match step P c with
    | .next c' =>
      if c' = sp then (.loops, s + 1)
      else if lam + 1 = pow then brentC P n (s + 1) c' c' (2 * pow) 0
      else brentC P n (s + 1) sp c' pow (lam + 1)
    | .halt => (.halt, s + 1)
    | .fatal => (.fatal, s + 1)
    | .eof => (.eof (n + 1) sp c pow lam, s)

def deadI (e : Env) (seen : IO.Ref (Std.HashSet (Nat × Array Nat))) (P : Program) (c : Config) :
    IO Bool := do
  let rep ← seen.modifyGet fun h => (h.contains (c.pc, c.regs), h.insert (c.pc, c.regs))
  let t0 ← IO.monoNanosNow
  let r := deadFrom P e.cap e.budget c.pc c.regs
  -- Branching on `r` forces it before the second clock read.
  let t1 ← if r then IO.monoNanosNow else IO.monoNanosNow
  e.st.modify fun s => { s with
    deadCalls := s.deadCalls + 1
    deadTrue := s.deadTrue + r.toNat
    deadNsTrue := if r then s.deadNsTrue + (t1 - t0) else s.deadNsTrue
    deadNsFalse := if r then s.deadNsFalse else s.deadNsFalse + (t1 - t0)
    deadRepeats := s.deadRepeats + rep.toNat }
  return r

/-- `exploreDR` with the check `deadFrom P e.cap e.budget`, instrumented. -/
partial def dataI (e : Env) (seen : IO.Ref (Std.HashSet (Nat × Array Nat))) (P : Program)
    (b n : Nat) (sp c : Config) (pow lam : Nat) : IO Tally := do
  let t0 ← IO.monoNanosNow
  let (o, steps) := brentC P n 0 sp c pow lam
  let t1 ← if steps == 0 then IO.monoNanosNow else IO.monoNanosNow
  e.st.modify fun s => { s with
    dataNodes := s.dataNodes + 1
    brentSteps := s.brentSteps + steps
    brentNs := s.brentNs + (t1 - t0) }
  match o with
  | .halt => return ⟨2 ^ b, 0, 0, 0⟩
  | .fatal | .loops => return 0
  | .undecided c => if ← deadI e seen P c then return 0 else return ⟨0, 0, 0, 2 ^ b⟩
  | .eof m sp c pow lam =>
    if ← deadI e seen P c then return 0
    else match b with
      | 0 => return ⟨0, 0, 1, 0⟩
      | b + 1 =>
        let x ← dataI e seen P b m (sp.push false) (c.push false) pow lam
        let y ← dataI e seen P b m (sp.push true) (c.push true) pow lam
        return x + y

/-- `exploreTP` with `deadFrom` and `e.pot`, instrumented; `path` is the text so far, last symbol
first. -/
partial def textI (e : Env) (path : List Nat) : Nat → PState → IO Tally
  | b + 4, s => do
    e.st.modify fun st => { st with textNodes := st.textNodes + 1 }
    let mut acc : Tally := 0
    for c in List.finRange 16 do
      match feed s c with
      | none => pure ()
      | some s' =>
        match s'.finish with
        | some (P, d) =>
          let seen ← IO.mkRef ({} : Std.HashSet (Nat × Array Nat))
          let nodes0 := (← e.st.get).dataNodes
          let t0 ← IO.monoNanosNow
          let t ← dataI e seen P (b + e.k) e.fuel (P.start d) (P.start d) 1 0
          let t1 ← IO.monoNanosNow
          e.st.modify fun st => { st with
            programs := st.programs + 1
            progTimes := st.progTimes.push (t1 - t0, st.dataNodes - nodes0, c.val :: path)
            progs := if t.data + t.undec > 0 then st.progs.push (t.data, t.undec, c.val :: path)
              else st.progs }
          acc := acc + t
        | none => acc := acc + (← textI e (c.val :: path) b s')
    return acc
  | b, s => do
    let v := 2 ^ (b + e.k) * e.pot s
    let i := (s.kidx.filter (· < allKeys.length)).getD allKeys.length
    let text := path.reverse
    e.st.modify fun st => { st with
      textLeaves := st.textLeaves + 1
      byKey := st.byKey.modify i (· + v)
      byPrefix := (st.byPrefix.zip e.prefixLens).map fun (h, l) =>
        h.alter (text.take l) fun o => some (o.getD 0 + v) }
    return ⟨0, v, 0, 0⟩

/-! ## Reachable configurations -/

/-- The configurations after `(pc, regs)`, for either data bit at a read. -/
def succs (P : Program) (pc : Nat) (regs : Array Nat) : List (Nat × Array Nat) :=
  match P.body[pc]? with
  | none | some .halt => []
  | some (.read r) => [(pc + 1, regs.setIfInBounds r 0), (pc + 1, regs.setIfInBounds r 1)]
  | some i =>
    match exec P i ⟨pc, regs, []⟩ with
    | .next c => [(c.pc, c.regs)]
    | _ => []

/-- The number of configurations reachable from the start over all data, if at most `cap`. -/
def reach (P : Program) (cap : Nat) : Option Nat := Id.run do
  let s0 := (0, Array.replicate P.nregs 0)
  let mut seen : Std.HashSet (Nat × Array Nat) := ({} : Std.HashSet _).insert s0
  let mut stack := [s0]
  while true do
    match stack with
    | [] => break
    | (pc, regs) :: rest =>
      stack := rest
      for x in succs P pc regs do
        unless seen.contains x do
          seen := seen.insert x
          stack := x :: stack
      if seen.size > cap then return none
  return some seen.size

def reachCap : Nat := 10000

/-- The program of a text, last symbol first. -/
def progOf (path : List Nat) : Option Program := do
  let mut s := PState.init
  for c in path.reverse do
    s ← feed s ⟨c % 16, Nat.mod_lt _ (by decide)⟩
  return (← s.finish).1

def showText (path : List Nat) : String := String.ofList (path.reverse.map (symbols.getD · '?'))

/-! ## Output -/

/-- `x` with `d` decimals. -/
def fmt (x : Float) (d : Nat := 2) : String :=
  let m := 10 ^ d
  let i := (x * m.toFloat).round.toUInt64.toNat
  let f := toString (i % m)
  s!"{i / m}.{String.ofList (List.replicate (d - f.length) '0')}{f}"

def pct (x total : Float) : String := if total ≤ 0 then "-" else fmt (100 * x / total) ++ "%"

def pad (w : Nat) (s : String) : String := String.ofList (List.replicate (w - s.length) ' ') ++ s

def nameOf (v : Nat) : String :=
  let rec go (fuel v : Nat) (acc : List Char) : List Char :=
    match fuel with
    | 0 => acc
    | f + 1 => if v == 0 then acc else go f ((v - 1) / 8) (symbols.getD ((v - 1) % 8) '?' :: acc)
  String.ofList (go 8 v [])

def opChar : Op → Char
  | .eq => '=' | .set => '&' | .add => '+' | .read => '!'

/-- A parser key: the registers so far, then the instruction in progress with `R` for each
finished operand and the token in progress (`·` none, a name, `0`, or `1…` for a constant). -/
def showKey (s : PState) : String :=
  let m := match s.mode with
    | .idle => "idle"
    | .data _ => "data"
    | .ops op args tok =>
      let t := match tok with
        | .none => "·"
        | .name v => nameOf v
        | .num _ z => if z then "0" else "1…"
      String.ofList [opChar op] ++ String.join (args.map fun _ => "R,") ++ t
  s!"{s.nregs} regs, {m}"

def ms (ns : Nat) : String := fmt (ns.toFloat / 1e6) 1 ++ " ms"

def u2Profile (r k top fuel cap budget : Nat) : IO Unit := do
  let n := r + k
  IO.println s!"u2-profile r {r} k {k} fuel {fuel} cap {cap} budget {budget}: units 2^-{n}"
  let tp0 ← IO.monoNanosNow
  -- Rounds read from a reference, so that the table is not a closed term computed at startup.
  let rounds ← (← IO.mkRef potRounds).get
  let tb := mkPotTable rounds
  let ok := tb.ok
  let tp1 ← if ok then IO.monoNanosNow else IO.monoNanosNow
  let tc0 ← IO.monoNanosNow
  let core := u2TallyPotWith cap budget fuel r k
  let tc1 ← if core.halt == 0 then IO.monoNanosNow else IO.monoNanosNow
  let prefixLens := #[5, 8]
  let st ← IO.mkRef ({ byPrefix := prefixLens.map fun _ => {} } : Stats)
  let e : Env := { fuel, cap, budget, k, pot := u2Pot, prefixLens, st }
  let ti0 ← IO.monoNanosNow
  let t ← textI e [] r PState.init
  let ti1 ← IO.monoNanosNow
  let s ← st.get
  IO.println s!"check: instrumented tally ⟨{t.halt}, {t.text}, {t.data}, {t.undec}⟩ {if t == core then "=" else "≠ (MISMATCH)"} u2-bounds tally ⟨{core.halt}, {core.text}, {core.data}, {core.undec}⟩"
  let potD := potD.toFloat
  let textC := (t.text + U2.potD - 1) / U2.potD
  let gapN := t.data + t.undec + textC
  let gap := gapN.toFloat
  IO.println s!"{t.halt} / 2^{n} ≤ Ω_U2 ≤ {t.hiPot} / 2^{n}"
  IO.println s!"gap {gapN}: open text {textC} ({pct textC.toFloat gap}), still reading {t.data} ({pct t.data.toFloat gap}), undecided {t.undec} ({pct t.undec.toFloat gap})"
  IO.println (Chaitin.Cli.sharedLine n t.halt t.hiPot)
  -- Programs, by mass still reading or undecided.
  let progs := (s.progs.toList.mergeSort fun a b => a.1 + a.2.1 ≥ b.1 + b.2.1).toArray
  let tr0 ← IO.monoNanosNow
  let reaches := progs.map fun (_, _, p) => (progOf p).bind (reach · reachCap)
  let finData := (progs.zip reaches).foldl (fun a ((d, _, _), o) => if o.isSome then a + d else a) 0
  let finUndec := (progs.zip reaches).foldl (fun a ((_, u, _), o) => if o.isSome then a + u else a) 0
  let finCount := reaches.foldl (fun a o => if o.isSome then a + 1 else a) 0
  let maxFin := reaches.foldl (fun a o => max a (o.getD 0)) 0
  let tr1 ← if finCount == 0 then IO.monoNanosNow else IO.monoNanosNow
  IO.println s!"complete programs: {s.programs}, of which {progs.size} still read or are undecided"
  IO.println s!"top {min top progs.size} by mass still reading + undecided (reach: configurations (pc, regs) reachable over all data, capped at {reachCap}):"
  IO.println s!"{pad 4 "#"} {pad 10 "mass"} {pad 8 "gap"} {pad 8 "cum"} {pad 10 "reading"} {pad 6 "undec"} {pad 4 "len"} {pad 7 "reach"}  text"
  let mut cum := 0
  for i in [0:min top progs.size] do
    let (d, u, p) := progs[i]!
    cum := cum + d + u
    let rc := match reaches[i]! with
      | some x => toString x
      | none => s!">{reachCap}"
    IO.println s!"{pad 4 (toString (i + 1))} {pad 10 (toString (d + u))} {pad 8 (pct (d + u).toFloat gap)} {pad 8 (pct cum.toFloat gap)} {pad 10 (toString d)} {pad 6 (toString u)} {pad 4 (toString p.length)} {pad 7 rc}  {showText p}"
  IO.println s!"programs with a finite reachable set (at most {reachCap}): {finCount} of {progs.size}, largest {maxFin}; they hold still reading {finData} ({pct finData.toFloat gap} of the gap, {pct finData.toFloat t.data.toFloat} of still reading) and undecided {finUndec} ({pct finUndec.toFloat gap} of the gap); together {pct (finData + finUndec).toFloat gap} of the gap"
  -- Open text.
  let keys := (((List.range s.byKey.size).filter (s.byKey[·]! > 0)).mergeSort
    fun a b => s.byKey[a]! ≥ s.byKey[b]!).toArray
  IO.println s!"open text by parser key ({keys.size} keys, {s.textLeaves} open text prefixes):"
  let mut cumK := 0
  for i in keys.extract 0 15 do
    let v := s.byKey[i]!.toFloat / potD
    cumK := cumK + v
    let name := if i < allKeys.length then showKey (allKeys.getD i PState.init) else "no index"
    IO.println s!"  {pad 10 (fmt v 1)} {pad 8 (pct v gap)} {pad 8 (pct cumK gap)}  {name}"
  for h in s.byPrefix, l in prefixLens do
    let pres := (h.toList.mergeSort fun a b => a.2 ≥ b.2).toArray
    IO.println s!"open text by its first {l} symbols ({pres.size} prefixes):"
    let mut cumP := 0
    for (p, x) in pres.extract 0 15 do
      let v := x.toFloat / potD
      cumP := cumP + v
      IO.println s!"  {pad 10 (fmt v 1)} {pad 8 (pct v gap)} {pad 8 (pct cumP gap)}  {String.ofList (p.map (symbols.getD · '?'))}"
  -- Time.
  let total := ti1 - ti0
  let dead := s.deadNsTrue + s.deadNsFalse
  IO.println s!"time: the potential table (mkPotTable and its check, once per u2-bounds run, ok = {ok}) {ms (tp1 - tp0)}"
  IO.println s!"  u2-bounds (uninstrumented, with its table) {ms (tc1 - tc0)}; instrumented walk {ms total} (with u2Pot, whose table is computed at startup), of which"
  IO.println s!"  brentS: {ms s.brentNs} ({pct s.brentNs.toFloat total.toFloat}), {s.dataNodes} calls (data nodes), {s.brentSteps} steps"
  IO.println s!"  deadFrom: {ms dead} ({pct dead.toFloat total.toFloat}), {s.deadCalls} calls, {s.deadTrue} dead ({ms s.deadNsTrue}), {s.deadCalls - s.deadTrue} not shown dead ({ms s.deadNsFalse}); {s.deadRepeats} calls repeat a (pc, regs) already checked for the same program"
  IO.println s!"  the rest (text walk, bookkeeping, clock reads): {ms (total - s.brentNs - dead)}; {s.textNodes} text nodes, {s.textLeaves} open text leaves, {s.programs} complete programs"
  let core0 := (tc1 - tc0) - (tp1 - tp0)
  IO.println s!"  u2-bounds without its table, {ms core0}, less brentS and deadFrom as timed above: about {ms (core0 - s.brentNs - dead)} for the text walk"
  let slow := (s.progTimes.toList.mergeSort fun a b => a.1 ≥ b.1).toArray
  let progNs := s.progTimes.foldl (· + ·.1) 0
  IO.println s!"  the data walks of the complete programs (brentS, deadFrom and their bookkeeping): {ms progNs} ({pct progNs.toFloat total.toFloat}); the {min 10 slow.size} slowest:"
  let mut cumT := 0
  for (ns, nodes, p) in slow.extract 0 10 do
    cumT := cumT + ns
    IO.println s!"    {pad 10 (ms ns)} {pad 8 (pct ns.toFloat total.toFloat)} {pad 8 (pct cumT.toFloat total.toFloat)} {pad 8 (toString nodes)} data nodes  {showText p}"
  IO.println s!"  reachable-set search over {progs.size} programs: {ms (tr1 - tr0)}"

end Chaitin.U2.Profile
