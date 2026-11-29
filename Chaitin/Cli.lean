/-!
Helpers shared by the commands of `omega` (`Main.lean`) for U2 and for the deprecated machine `U`
(`Chaitin.U.Cli`).
-/

namespace Chaitin.Cli

/-- The first `k` binary digits of `n / d`, for `n < d`. -/
def binDigits (n d k : Nat) : String :=
  String.ofList ((List.range k).map fun i => if (n * 2 ^ (i + 1) / d) % 2 = 1 then '1' else '0')

/-- The leading bits that `lo / 2^n` and `hi / 2^n` share. -/
def sharedBits (n lo hi : Nat) : Nat :=
  ((List.range (n + 1)).takeWhile fun j => lo * 2 ^ j / 2 ^ n = hi * 2 ^ j / 2 ^ n).length - 1

/-- `-log2` of the width of `[lo / 2^n, hi / 2^n]`, to two decimals: the precision of the bounds,
which moves with every improvement, unlike the shared bits. -/
def precision (n lo hi : Nat) : String :=
  if hi ≤ lo then "∞"
  else
    let c := ((n.toFloat - Float.log2 (hi - lo).toFloat) * 100).round.toUInt64.toNat
    s!"{c / 100}.{if c % 100 < 10 then "0" else ""}{c % 100}"

/-- The line that gives the precision of `lo / 2^n` and `hi / 2^n`, how many leading bits they
share, and how many of those come after the leading zeros. -/
def sharedLine (n lo hi : Nat) : String :=
  let k := sharedBits n lo hi
  let bits := binDigits lo (2 ^ n) k
  let zeros := (bits.toList.takeWhile (· == '0')).length
  s!"  precision -log2(hi - lo) = {precision n lo hi}; the endpoints share {k} leading bits, {k - zeros} significant: 0.{bits}"

/-- Cut the jobs into about `k` contiguous slices `(start, count)` of similar cost. -/
def cutSlices (costs : Array Nat) (k : Nat) : Array (Nat × Nat) := Id.run do
  let total := costs.foldl (· + ·) 0
  let mut slices := #[]
  let mut start := 0
  let mut cum := 0
  for i in [0:costs.size] do
    cum := cum + costs[i]!
    if i + 1 < costs.size && cum * k ≥ (slices.size + 1) * total then
      slices := slices.push (start, i + 1 - start)
      start := i + 1
  return slices.push (start, costs.size - start)

def padNum (w i : Nat) : String :=
  let s := toString i
  String.ofList (List.replicate (w - s.length) '0') ++ s

/-- Leaves the file untouched when it already holds `s`, so that Lake does not rebuild it. -/
def writeIfChanged (p : System.FilePath) (s : String) : IO Unit := do
  if ← p.pathExists then
    if (← IO.FS.readFile p) == s then return
  IO.FS.writeFile p s

def sliceNames (count : Nat) : Array String :=
  let w := max 3 (toString (count - 1)).length
  (Array.range count).map fun i => s!"C{padNum w i}"

end Chaitin.Cli
