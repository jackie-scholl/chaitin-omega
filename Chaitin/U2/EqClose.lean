module

public import Chaitin.U2.Best

/-!
# A sharper potential inside an unfinished `=`

At an open leaf `=R1,X` (the second operand in progress) the instruction cannot close before
`,R3`, so the text check never sees the finished `=`, and the leaf is charged the full potential.
Yet the `=` is often an unconditional jump to a small label inside the finished code, so that
for most registers `R3` the closed text is dead.

`lookPot dead pot k s` looks `k` symbols ahead of `s`: it charges each symbol's child its own
look-ahead with one symbol less, and takes the smaller of that sum (over 16, rounded up) and
`pot s`. A child that ends the instruction in progress (an opcode or `%`, `Code.closes`) adds
nothing where `dead` holds at the closed instruction (`PState.closeDead`), and a child that
finishes the program is charged its full weight `potD`. `eqPot dead pot` looks 3 symbols ahead
at `=R1,X` (`,`, `R3`, and the symbol that closes the `=`) and is `pot` elsewhere.
Soundness: `Chaitin.U2.lookPot_sound`, `Chaitin.U2.eqPot_sound`.
-/

@[expose] public section

namespace Chaitin.U2

/-- An opcode or `%`: a symbol that ends the instruction in progress. -/
def Code.closes (c : Code) : Bool := c.val = 8 || (10 ≤ c.val && c.val ≤ 13)

/-- `dead` holds at the instruction in progress, closed. -/
def PState.closeDead (dead : PState → Bool) (s : PState) : Bool := (s.close.map dead).getD false

/-- The charge of the child of `s` by the symbol `c`, with `f` at open text, given whether `dead`
holds at the instruction of `s` closed (`cd`). -/
def lookChild (cd : Bool) (s : PState) (f : PState → Nat) (c : Code) : Nat :=
  if cd && c.closes then 0
  else
    match feed s c with
    | none => 0
    | some s' => if s'.finish.isSome then potD else f s'

/-- The potential `pot`, looking `k` symbols ahead (see the module docstring). -/
def lookPot (dead : PState → Bool) (pot : PState → Nat) : Nat → PState → Nat
  | 0, s => pot s
  | k + 1, s =>
    let p := pot s
    if p = 0 then 0
    else
      let sum := ((List.finRange 16).map (lookChild (s.closeDead dead) s (lookPot dead pot k))).sum
      min p ((sum + 15) / 16)

/-- `lookChild`, telling a finished program by its mode (`lookChildF_eq`). -/
def lookChildF (cl : Bool) (s : PState) (f : PState → Nat) (c : Code) : Nat :=
  if cl && c.closes then 0
  else
    match feed s c with
    | none => 0
    | some s' =>
      match s'.mode with
      | .data _ => potD
      | _ => f s'

theorem lookChildF_eq (cl : Bool) (s : PState) (f : PState → Nat) (c : Code) :
    lookChildF cl s f c = lookChild cl s f c := by
  unfold lookChildF lookChild
  split
  · rfl
  · cases feed s c with
    | none => rfl
    | some s' => cases h : s'.mode <;> simp [PState.finish, h]

/-- `lookPot` summing the children by `sumCodes`, without a list (`lookPot_eq_fast`). -/
def lookPotF (dead : PState → Bool) (pot : PState → Nat) : Nat → PState → Nat
  | 0, s => pot s
  | k + 1, s =>
    let p := pot s
    if p = 0 then 0
    else
      let sum := sumCodes (lookChildF (s.closeDead dead) s (lookPotF dead pot k))
      min p ((sum + 15) / 16)

theorem sum_map_finRange (f : Code → Nat) :
    ((List.finRange 16).map f).sum = sumCodes f := by
  unfold sumCodes
  induction (List.finRange 16) with
  | nil => rfl
  | cons c l ih => simp [ih]

@[csimp] theorem lookPot_eq_fast : @lookPot = @lookPotF := by
  funext dead pot k s
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have e : lookChildF (s.closeDead dead) s (lookPotF dead pot k) =
        lookChild (s.closeDead dead) s (lookPot dead pot k) := by
      funext c
      rw [lookChildF_eq, show lookPotF dead pot k = lookPot dead pot k from (funext ih).symm]
    rw [lookPot, lookPotF, sum_map_finRange, e]

/-- The parser is reading the second operand of `=`, and has read some of it: `=R1,X`. -/
def PState.inEqX (s : PState) : Bool :=
  match s.mode with
  | .ops .eq [_] .none => false
  | .ops .eq [_] _ => true
  | _ => false

/-- `lookPot` with `k` symbols at `=R1,X` (`PState.inEqX`), and `pot` elsewhere. -/
def eqPot (dead : PState → Bool) (pot : PState → Nat) (k : Nat) (s : PState) : Nat :=
  lookPot dead pot (if s.inEqX then k else 0) s

/-- `eqPot` with 3 symbols, `textDead` at the text check's cap and budget, over `u2Pot`. -/
def u2EqPot : PState → Nat := eqPot (textDead textCap textBudget) u2Pot 3

/-- `u2Parts` with the potential `u2EqPot`. -/
def u2EqParts : Parts BTable := { u2Parts with pot := u2EqPot }

/-- `u2Tally` with the parts `u2EqParts`. -/
def u2EqTally (fuel R E Ed : Nat) : Tally :=
  exploreTextS u2EqParts fuel slTable dbDefault eqDefault E Ed R ([], qOf dbDefault [])
    (Thunk.mk fun _ => eqGraph dbDefault []) PState.init

/-- `(lo, hi)`: `lo / 2^R ≤ Ω_U2 ≤ hi / 2^R` (`Chaitin.U2.Ω_U2_bounds_eqPot`). -/
def u2EqBounds (fuel R E Ed : Nat) : Nat × Nat :=
  let t := u2EqTally fuel R E Ed
  (t.lo potD, t.hi potD)

end Chaitin.U2
