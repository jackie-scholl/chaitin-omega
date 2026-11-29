import Chaitin.U2.Examples
import Chaitin.U2.BestExamples

/-!
# The README states the certified bounds in the tree

Reads `README.md` (three directories above this file) while this module is built and checks that
it states each certificate below as it is: the cells `| lo/2^r | hi/2^r | gap | precision |
fixed bits |` of its table row, every number derived from the theorem's statement (read from its
type, not recomputed), and the bits of the `Ω2pre` theorems. A changed certificate without a
README update fails the build, and so does a README edit that breaks a row (the library
`ChaitinReadme` depends on `README.md`). The certificates of `ChaitinDeep` and the headline
`u2-run 72` bounds are not checked: the first are outside the default build and the second are
not recorded in the tree.
-/

namespace Chaitin.U2.ReadmeTests

open Lean Meta

/-- The value of a numeric literal `OfNat.ofNat _ n _`. -/
def litOf (e : Expr) : MetaM Nat := do
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => return n
  | _ => throwError "not a numeric literal: {e}"

/-- `lo` and `r` of `lo / 2 ^ r`. -/
def fracOf (e : Expr) : MetaM (Nat × Nat) := do
  match e.getAppFnArgs with
  | (``HDiv.hDiv, #[_, _, _, _, n, p]) =>
    match p.getAppFnArgs with
    | (``HPow.hPow, #[_, _, _, _, two, r]) =>
      unless (← litOf two) == 2 do throwError "not a power of 2: {p}"
      return (← litOf n, ← litOf r)
    | _ => throwError "not a power: {p}"
  | _ => throwError "not a quotient: {e}"

/-- `(r, lo, hi)` of a theorem `lo / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ hi / 2 ^ r`. -/
def boundsOf (thm : Name) : MetaM (Nat × Nat × Nat) := do
  let t := (← getConstInfo thm).type
  match t.getAppFnArgs with
  | (``And, #[l, u]) =>
    match l.getAppFnArgs, u.getAppFnArgs with
    | (``LE.le, #[_, _, a, _]), (``LE.le, #[_, _, _, b]) =>
      let (lo, r) ← fracOf a
      let (hi, r') ← fracOf b
      unless r == r' do throwError "{thm}: two depths"
      return (r, lo, hi)
    | _, _ => throwError "{thm}: not two inequalities"
  | _ => throwError "{thm}: not a conjunction"

/-- The number of leading bits that `lo` and `hi`, as `r`-bit numbers, share. -/
def fixedBits (r lo hi : Nat) : Nat :=
  ((List.range (r + 1)).filter fun k => lo / 2 ^ (r - k) == hi / 2 ^ (r - k)).length - 1

/-- `-log2 (gap / 2^r)` to two decimals. -/
def precision (r gap : Nat) : String :=
  let c := ((r.toFloat - Float.log2 gap.toFloat) * 100 + 0.5).floor.toUInt64.toNat
  let d := c % 100
  s!"{c / 100}.{if d < 10 then "0" else ""}{d}"

/-- The cells of a certificate's table row. -/
def row (thm : Name) : MetaM String := do
  let (r, lo, hi) ← boundsOf thm
  return s!"| `{lo}/2^{r}` | `{hi}/2^{r}` | {hi - lo} | {precision r (hi - lo)} | \
    {fixedBits r lo hi} |"

/-- The bits of a theorem `Ω2pre k = numeral k N`, as the README writes them. -/
def preBits (thm : Name) : MetaM String := do
  let t := (← getConstInfo thm).type
  match t.getAppFnArgs with
  | (``Eq, #[_, _, rhs]) =>
    match rhs.getAppFnArgs with
    | (``numeral, #[k, n]) =>
      let k ← litOf k
      let n ← litOf n
      return "`" ++ String.ofList ((List.range k).reverse.map fun i =>
        if n / 2 ^ i % 2 == 1 then '1' else '0') ++ "`"
    | _ => throwError "{thm}: not a numeral"
  | _ => throwError "{thm}: not an equation"

def certificates : List Name :=
  [``omega2_bounds_plain_20, ``omega2_bounds_plain_28, ``omega2_bounds_plain_36,
   ``omega2_bounds_plain_28_dead, ``omega2_bounds_28, ``omega2_bounds_36, ``omega2_bounds_44,
   ``omega2_bounds_48, ``omega2_bounds_52, ``omega2_bounds_56]

def prefixes : List Name := [``omega2_pre_20, ``omega2_pre_38]

/-- Fails unless `README.md` contains every expected string. -/
def check : MetaM Unit := do
  let cs := (System.FilePath.mk (← getFileName)).components
  let readme ← IO.FS.readFile (System.mkFilePath (cs.take (cs.length - 3)) / "README.md")
  let mut missing := #[]
  for thm in certificates do
    let s ← row thm
    unless (readme.splitOn s).length > 1 do missing := missing.push s!"{thm}: {s}"
  for thm in prefixes do
    let s ← preBits thm
    unless (readme.splitOn s).length > 1 do missing := missing.push s!"{thm}: {s}"
  unless missing.isEmpty do
    throwError "README.md does not state:\n{"\n".intercalate missing.toList}"

/-- info: "| `4521910968407822/2^56` | `4521910968410092/2^56` | 2270 | 44.85 | 44 |" -/
#guard_msgs in
#eval row ``omega2_bounds_56

#eval check

end Chaitin.U2.ReadmeTests
