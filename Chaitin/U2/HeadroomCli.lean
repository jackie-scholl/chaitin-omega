import Chaitin.Cli
import Chaitin.U2.Best
import Std.Data.HashMap

/-!
`omega u2-headroom r extra [top]`: how much of the open text charge of the full walk to depth `r`
a sharper potential could remove. Untrusted CLI code: it is not used by any proof.

At each open text leaf of the walk to depth `r` (a text prefix with `b < 4` bits left and parser
state `s`), the charge is `2^b · pot s`, in units of `2^{-r} / potD`. Below the leaf, the
combined explorer `exploreText` with `b + extra` bits, both thresholds `0`, no text check and no
lower potential gives an interval on the true mass (halting words found plus data-mode lower
bounds, and that plus whatever is still open). The ratio of the interval to the charge is what an
ideal potential would charge instead. It prints the totals, and the ratios by parser key.

`omega u2-hfrac L extra` prints, per text length up to `L` symbols, the mass of the complete
texts and the interval on the halting mass below them (data walked `extra` bits by
`exploreDataS`, with the data-mode bounds).
-/

namespace Chaitin.U2.Headroom

open Chaitin.U2 Chaitin.Cli

/-- `x` as a percentage of `total` (`-` when `total` is not positive). -/
def pct (x total : Float) : String := if total ≤ 0 then "-" else fmtF (100 * x / total) ++ "%"

/-- `s` padded on the left with spaces to `w` columns. -/
def pad (w : Nat) (s : String) : String := String.ofList (List.replicate (w - s.length) ' ') ++ s

/-- The register name with the index `v`, in the parser's bijective base 8 over `symbols`. -/
def nameOf (v : Nat) : String :=
  let rec /-- The digits of `v` prepended to `acc`, at most `fuel` of them. -/ go (fuel v : Nat) (acc : List Char) : List Char :=
    match fuel with
    | 0 => acc
    | f + 1 => if v == 0 then acc else go f ((v - 1) / 8) (symbols.getD ((v - 1) % 8) '?' :: acc)
  String.ofList (go 8 v [])

/-- The symbol of the instruction. -/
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

/-- Totals over a set of open text leaves, in the units of `walk`. -/
structure Acc where
  /-- The open text charge. -/
  charge : Nat := 0
  /-- The lower bound on the true mass below the leaves. -/
  lo : Nat := 0
  /-- The upper bound on the true mass below the leaves. -/
  hi : Nat := 0
  /-- The number of leaves. -/
  leaves : Nat := 0
  /-- The straight-line lower bound `qlo(B) · F(key)`. -/
  flo : Nat := 0
  deriving Inhabited

/-- The totals of two sets of leaves together. -/
def Acc.add (a b : Acc) : Acc :=
  ⟨a.charge + b.charge, a.lo + b.lo, a.hi + b.hi, a.leaves + b.leaves, a.flo + b.flo⟩

/-- `F` at a state: `potD` in data mode, `0` inside `=` or without an index. -/
def fAt (F : Array Nat) (s : PState) : Nat :=
  match s.mode with
  | .data _ => potD
  | .ops .eq _ _ => 0
  | _ => match s.kidx with
    | some i => F.getD i 0
    | none => 0

/-- `n` rounds of the straight-line lower potential `F` per parser key: the mean of `fAt` over
the 16 symbols, 0 inside `=`. -/
def fIter : Nat → Array Nat → Array Nat
  | 0, F => F
  | n + 1, F => fIter n (allKeys.map fun k =>
      match k.mode with
      | .ops .eq _ _ => 0
      | _ => ((List.finRange 16).foldl (init := 0) fun acc c =>
          acc + match feed k c with
            | none => 0
            | some s' => fAt F s') / 16).toArray

/-- `Q = B ++ [%]` for the finished code `B` of `s`. -/
def progQ (s : PState) : Program := ⟨(Instr.halt :: s.done).reverse.toArray, s.nregs⟩

/-- The settings and accumulators of `walk`. -/
structure HEnv where
  /-- The bits explored below each leaf. -/
  extra : Nat
  /-- The potential that charges the open text. -/
  pot : PState → Nat
  /-- The dead check of the explorer below the leaves. -/
  dead : DeadCheck
  /-- The totals per parser key index (`allKeys.length` for no index). -/
  byKey : IO.Ref (Std.HashMap Nat Acc)
  /-- The totals per number of finished instructions. -/
  byDone : IO.Ref (Std.HashMap Nat Acc)
  /-- The totals over all leaves. -/
  total : IO.Ref Acc
  /-- The straight-line lower potential per parser key, from `fIter`. -/
  F : Array Nat

/-- Walk the text to the leaves of depth `r`; charges in units of `2^{-(r+extra)} / potD`. -/
partial def walk (e : HEnv) : Nat → PState → IO Unit
  | b + 4, s => do
    for c in List.finRange 16 do
      match feed s c with
      | none => pure ()
      | some s' =>
        match s'.finish with
        | some _ => pure ()
        | none => walk e b s'
  | b, s => do
    let charge := 2 ^ (b + e.extra) * e.pot s
    let t := exploreText e.dead (fun _ => false) potD u2Charger 1000 e.pot (fun _ => 0) 0 0
      (b + e.extra) s
    let Q := progQ s
    let q := (dataBound Q dbDefault 0 (Array.replicate Q.nregs 0)).1
    let flo := 2 ^ (b + e.extra) * (q * fAt e.F s / potD)
    let a : Acc := ⟨charge, potD * t.halt + t.dlo, potD * (t.halt + t.undec) + t.text + t.dhi, 1, flo⟩
    let i := (s.kidx.filter (· < allKeys.length)).getD allKeys.length
    e.byKey.modify fun h => h.alter i fun o => some ((o.getD {}).add a)
    e.byDone.modify fun h => h.alter s.done.length fun o => some ((o.getD {}).add a)
    e.total.modify (·.add a)

/-- `x / y` to three decimals (`-` when `y = 0`). -/
def ratio (x y : Nat) : String := if y == 0 then "-" else fmtF (x.toFloat / y.toFloat) 3

/-- `u2-headroom`: prints the totals of `walk` to depth `r`, then the `top` parser keys by charge
and the totals by finished instructions. -/
def u2Headroom (r extra top : Nat) : IO Unit := do
  let tb := mkPotTable potRounds
  let ok := tb.ok
  let e : HEnv := {
    extra, pot := tb.potIf ok, dead := u2Dead,
    byKey := ← IO.mkRef {}, byDone := ← IO.mkRef {}, total := ← IO.mkRef {},
    F := fIter 300 (Array.replicate allKeys.length 0) }
  walk e r PState.init
  let t ← e.total.get
  let u := (potD * 2 ^ extra).toFloat
  IO.println s!"u2-headroom r {r} extra {extra}: open text leaves {t.leaves}, units 2^-{r}"
  IO.println s!"  charge {fmtF (t.charge.toFloat / u) 1}, true mass in [{fmtF (t.lo.toFloat / u) 1}, {fmtF (t.hi.toFloat / u) 1}]; mass / charge in [{ratio t.lo t.charge}, {ratio t.hi t.charge}]"
  IO.println s!"  straight-line lower bound {fmtF (t.flo.toFloat / u) 1} ({ratio t.flo t.charge} of the charge); F(init) = {fmtF ((fAt e.F PState.init).toFloat / potD.toFloat) 5}, T(init) = {fmtF ((e.pot PState.init).toFloat / potD.toFloat) 5}"
  IO.println s!"  an ideal potential removes between {fmtF (100 * (1 - t.hi.toFloat / t.charge.toFloat))}% and {fmtF (100 * (1 - t.lo.toFloat / t.charge.toFloat))}% of the open text"
  let ks : List (Nat × Acc) := (← e.byKey.get).toList.mergeSort fun (a b : Nat × Acc) => a.2.charge ≥ b.2.charge
  IO.println s!"by parser key ({ks.length} keys), top {top} by charge: charge, share, mass/charge lo..hi, leaves"
  for (i, a) in ks.take top do
    let name := if i < allKeys.length then showKey (allKeys.getD i PState.init) else "no index"
    IO.println s!"  {pad 10 (fmtF (a.charge.toFloat / u) 1)} {pad 8 (pct a.charge.toFloat t.charge.toFloat)}  {ratio a.lo a.charge}..{ratio a.hi a.charge}  flo {ratio a.flo a.charge}  {pad 7 (toString a.leaves)}  {name}"
  let ds : List (Nat × Acc) := (← e.byDone.get).toList.mergeSort fun (a b : Nat × Acc) => a.1 ≤ b.1
  IO.println "by finished instructions: charge, share, mass/charge lo..hi, leaves"
  for (n, a) in ds do
    IO.println s!"  {pad 3 (toString n)} {pad 10 (fmtF (a.charge.toFloat / u) 1)} {pad 8 (pct a.charge.toFloat t.charge.toFloat)}  {ratio a.lo a.charge}..{ratio a.hi a.charge}  flo {ratio a.flo a.charge}  {pad 7 (toString a.leaves)}"

/-! ## Halting fraction by text length -/

/-- Walk the text for `b` more symbols, `n` so far; at each complete text add its count and the
bounds on its halting mass to entry `n + 1` of `acc`. -/
partial def hwalk (dead : DeadCheck) (extra : Nat)
    (acc : IO.Ref (Array (Nat × Nat × Nat))) : Nat → Nat → PState → IO Unit
  | 0, _, _ => pure ()
  | b + 1, n, s => do
    for c in List.finRange 16 do
      match feed s c with
      | none => pure ()
      | some s' =>
        match s'.finish with
        | some (P, d) =>
          let t := exploreDataS dead potD u2Charger 0 P 1000 extra d
          acc.modify fun a => a.modify (n + 1) fun (k, lo, hi) => (k + 1, lo + (potD * t.halt + t.dlo), hi + (potD * (t.halt + t.undec) + t.text + t.dhi))
        | none => hwalk dead extra acc b (n + 1) s'

/-- `u2-hfrac`: prints, per text length up to `L`, the complete texts and the bounds on the
halting mass below them. -/
def u2HaltFrac (L extra : Nat) : IO Unit := do
  let acc ← IO.mkRef (Array.replicate (L + 1) (0, 0, 0))
  hwalk u2Dead extra acc L 0 PState.init
  let a ← acc.get
  let u := (potD * 2 ^ extra).toFloat
  IO.println s!"u2-hfrac L {L} extra {extra}: per text length n (symbols), complete texts, their mass 2^-4n·count, halting mass / text mass lo..hi"
  let mut cm := 0.0
  let mut clo := 0.0
  let mut chi := 0.0
  for n in [1:L + 1] do
    let (k, lo, hi) := a[n]!
    let w := (2 : Float) ^ (-(4 * n.toFloat))
    cm := cm + k.toFloat * w
    clo := clo + lo.toFloat / u * w
    chi := chi + hi.toFloat / u * w
    IO.println s!"  {pad 3 (toString n)} {pad 10 (toString k)}  {ratio lo (k * potD * 2 ^ extra)}..{ratio hi (k * potD * 2 ^ extra)}   cumulative text mass {cm}, halting in [{clo}, {chi}]"

end Chaitin.U2.Headroom
