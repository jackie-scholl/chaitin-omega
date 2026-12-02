module

public import Chaitin.Cli
public import Chaitin.U2.Best

/-!
# `omega u2-hfrac`: the halting mass below the complete texts

`omega u2-hfrac L extra` prints, per text length up to `L` symbols, the mass of the complete
texts and the interval on the halting mass below them (data walked `extra` bits by
`exploreDataS`, with the data-mode bounds). Its charger is `u2Charger`, without the `sureCheck`
of the default charger `u2ChargerAt R`, which needs a depth `R`. Untrusted CLI code: it is not
used by any proof.
-/

@[expose] public section

namespace Chaitin.U2.HaltFrac

open Chaitin.U2 Chaitin.Cli

/-- `x / y` to three decimals (`-` when `y = 0`). -/
def ratio (x y : Nat) : String := if y == 0 then "-" else fmtF (x.toFloat / y.toFloat) 3

/-- Walk the text for `b` more symbols, `n` so far; at each complete text add its count and the
bounds on its halting mass to entry `n + 1` of `acc`. -/
def hwalk (dead : DeadCheck) (extra : Nat)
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
          acc.modify fun a => a.modify (n + 1) fun (k, lo, hi) => (k + 1, lo + t.loS potD, hi + t.hiS potD)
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

/-- The command of this module. -/
def commands : List Command := [
  { names := ["u2-hfrac"], params := [opt "L" "12", opt "extra" "16"]
    help := "halting mass below the complete texts of each length (untrusted)"
    run := fun a => ok (u2HaltFrac (a.nat 0) (a.nat 1)) }]

end Chaitin.U2.HaltFrac
