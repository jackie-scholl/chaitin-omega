import Chaitin.U2.ProfileCli
import Chaitin.U2.DataBound

/-!
`omega u2-headroom r extra [top]`: how much of the open text charge of `u2-bounds-b r` a sharper
potential could remove. Untrusted CLI code: it is not used by any proof.

At each open text leaf of `u2-bounds-b r` (a text prefix with `b < 4` bits left and parser state
`s`), the charge is `2^b · pot s`, in units of `2^{-r} / potD`. Below the leaf, `exploreTPB` with
`b + extra` bits gives an interval on the true mass (halting words found plus data-mode lower
bounds, and that plus whatever is still open). The ratio of the interval to the charge is what an
ideal potential would charge instead. It prints the totals, and the ratios by parser key.

`omega u2-hfrac L extra` prints, per text length up to `L` symbols, the mass of the complete
texts and the interval on the halting mass below them (data walked `extra` bits, with the
data-mode bounds).
-/

namespace Chaitin.U2.Headroom

open Chaitin.U2 Chaitin.U2.Profile

structure Acc where
  charge : Nat := 0
  lo : Nat := 0
  hi : Nat := 0
  leaves : Nat := 0
  /-- The straight-line lower bound `qlo(B) · F(key)`. -/
  flo : Nat := 0
  deriving Inhabited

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

structure HEnv where
  extra : Nat
  pot : PState → Nat
  dead : DeadCheck
  mkT : TableMaker
  byKey : IO.Ref (Std.HashMap Nat Acc)
  byDone : IO.Ref (Std.HashMap Nat Acc)
  total : IO.Ref Acc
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
    let t := exploreTPB e.dead e.mkT dbLazy 1000 e.pot 0 (b + e.extra) s
    let Q := progQ s
    let q := (dataBound Q dbDefault 0 (Array.replicate Q.nregs 0)).1
    let flo := 2 ^ (b + e.extra) * (q * fAt e.F s / potD)
    let a : Acc := ⟨charge, (potD * t.halt + t.blo), (potD * (t.halt + t.data + t.undec) + t.text + t.bhi), 1, flo⟩
    let i := (s.kidx.filter (· < allKeys.length)).getD allKeys.length
    e.byKey.modify fun h => h.alter i fun o => some ((o.getD {}).add a)
    e.byDone.modify fun h => h.alter s.done.length fun o => some ((o.getD {}).add a)
    e.total.modify (·.add a)

def ratio (x y : Nat) : String := if y == 0 then "-" else fmt (x.toFloat / y.toFloat) 3

def u2Headroom (r extra top : Nat) : IO Unit := do
  let tb := mkPotTable potRounds
  let ok := tb.ok
  let e : HEnv := {
    extra, pot := tb.potIf ok, dead := fun P pc regs => deadFrom P deadCap deadBudget pc regs,
    mkT := fun P pc regs => mkTable P dbDefault pc regs,
    byKey := ← IO.mkRef {}, byDone := ← IO.mkRef {}, total := ← IO.mkRef {},
    F := fIter 300 (Array.replicate allKeys.length 0) }
  walk e r PState.init
  let t ← e.total.get
  let u := (potD * 2 ^ extra).toFloat
  IO.println s!"u2-headroom r {r} extra {extra}: open text leaves {t.leaves}, units 2^-{r}"
  IO.println s!"  charge {fmt (t.charge.toFloat / u) 1}, true mass in [{fmt (t.lo.toFloat / u) 1}, {fmt (t.hi.toFloat / u) 1}]; mass / charge in [{ratio t.lo t.charge}, {ratio t.hi t.charge}]"
  IO.println s!"  straight-line lower bound {fmt (t.flo.toFloat / u) 1} ({ratio t.flo t.charge} of the charge); F(init) = {fmt ((fAt e.F PState.init).toFloat / potD.toFloat) 5}, T(init) = {fmt ((e.pot PState.init).toFloat / potD.toFloat) 5}"
  IO.println s!"  an ideal potential removes between {fmt (100 * (1 - t.hi.toFloat / t.charge.toFloat))}% and {fmt (100 * (1 - t.lo.toFloat / t.charge.toFloat))}% of the open text"
  let ks : List (Nat × Acc) := (← e.byKey.get).toList.mergeSort fun (a b : Nat × Acc) => a.2.charge ≥ b.2.charge
  IO.println s!"by parser key ({ks.length} keys), top {top} by charge: charge, share, mass/charge lo..hi, leaves"
  for (i, a) in ks.take top do
    let name := if i < allKeys.length then showKey (allKeys.getD i PState.init) else "no index"
    IO.println s!"  {pad 10 (fmt (a.charge.toFloat / u) 1)} {pad 8 (pct a.charge.toFloat t.charge.toFloat)}  {ratio a.lo a.charge}..{ratio a.hi a.charge}  flo {ratio a.flo a.charge}  {pad 7 (toString a.leaves)}  {name}"
  let ds : List (Nat × Acc) := (← e.byDone.get).toList.mergeSort fun (a b : Nat × Acc) => a.1 ≤ b.1
  IO.println "by finished instructions: charge, share, mass/charge lo..hi, leaves"
  for (n, a) in ds do
    IO.println s!"  {pad 3 (toString n)} {pad 10 (fmt (a.charge.toFloat / u) 1)} {pad 8 (pct a.charge.toFloat t.charge.toFloat)}  {ratio a.lo a.charge}..{ratio a.hi a.charge}  flo {ratio a.flo a.charge}  {pad 7 (toString a.leaves)}"

/-! ## Halting fraction by text length -/

partial def hwalk (dead : DeadCheck) (mk : TableMaker) (extra : Nat)
    (acc : IO.Ref (Array (Nat × Nat × Nat))) : Nat → Nat → PState → IO Unit
  | 0, _, _ => pure ()
  | b + 1, n, s => do
    for c in List.finRange 16 do
      match feed s c with
      | none => pure ()
      | some s' =>
        match s'.finish with
        | some (P, d) =>
          let t := exploreDBS dead mk dbLazy P 1000 extra d
          acc.modify fun a => a.modify (n + 1) fun (k, lo, hi) => (k + 1, lo + (potD * t.halt + t.blo), hi + (potD * (t.halt + t.data + t.undec) + t.text + t.bhi))
        | none => hwalk dead mk extra acc b (n + 1) s'

def u2HaltFrac (L extra : Nat) : IO Unit := do
  let acc ← IO.mkRef (Array.replicate (L + 1) (0, 0, 0))
  hwalk (fun P pc regs => deadFrom P deadCap deadBudget pc regs)
    (fun P pc regs => mkTable P dbDefault pc regs) extra acc L 0 PState.init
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
