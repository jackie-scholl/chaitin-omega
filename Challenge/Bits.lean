module

/-!
# The fixed bits that `omega` prints, for the challenge

A copy of the definitions of `Chaitin/Computability/Bits.lean`: the bits that bounds
`lo / 2^n ≤ x ≤ hi / 2^n` fix, as `omega` prints them. Like the project's module, it imports
nothing, not even Mathlib, whose instances (for `^` on `Nat`, say) would change the terms. See
`Challenge.lean`.
-/

@[expose] public section

namespace Chaitin

/-- The first `k` binary digits of `n / d`, for `n < d`. -/
def binString (n d k : Nat) : String :=
  String.ofList ((List.range k).map fun i => if (n * 2 ^ (i + 1) / d) % 2 = 1 then '1' else '0')

/-- A word as a string of `0`s and `1`s. -/
def bitString (w : List Bool) : String := String.ofList (w.map fun b => if b then '1' else '0')

/-- The leading bits that `lo / 2^n` and `hi / 2^n` share: the largest `k ≤ n` with
`lo / 2^(n-k) = hi / 2^(n-k)`, or `0` if there is none. -/
def sharedBits (n lo hi : Nat) : Nat := go n
where
  /-- The largest `k ≤ j` with `lo / 2^(n-k) = hi / 2^(n-k)`, or `0`. -/
  go : Nat → Nat
    | 0 => 0
    | j + 1 => if lo / 2 ^ (n - (j + 1)) = hi / 2 ^ (n - (j + 1)) then j + 1 else go j

/-- The leading bits that `lo / 2^n` and `hi / 2^n` share, as a string. -/
def fixedBits (n lo hi : Nat) : String := binString lo (2 ^ n) (sharedBits n lo hi)

end Chaitin
