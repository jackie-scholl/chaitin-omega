module

/-!
# Leading bits of a pair of bounds

Bounds `lo / 2^n ≤ x ≤ hi / 2^n` fix the leading bits that their endpoints share:
`sharedBits n lo hi` of them (`sharedBits_spec`), which `fixedBits n lo hi` writes out. That they
are the first bits of `Ω_U2` is `Chaitin.U2.bitString_binPrefix_Ω_U2`. Free of Mathlib, so that
`omega` prints them with the same code.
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

theorem sharedBits_go_le (n lo hi : Nat) : ∀ j, sharedBits.go n lo hi j ≤ j
  | 0 => Nat.le_refl 0
  | j + 1 => by
    have := sharedBits_go_le n lo hi j
    simp only [sharedBits.go]
    split <;> omega

theorem sharedBits_go_spec (n lo hi : Nat) : ∀ j, sharedBits.go n lo hi j = 0 ∨
    lo / 2 ^ (n - sharedBits.go n lo hi j) = hi / 2 ^ (n - sharedBits.go n lo hi j)
  | 0 => .inl rfl
  | j + 1 => by
    simp only [sharedBits.go]
    split
    · exact .inr ‹_›
    · exact sharedBits_go_spec n lo hi j

theorem sharedBits_le (n lo hi : Nat) : sharedBits n lo hi ≤ n := sharedBits_go_le n lo hi n

/-- The shared bits are `0`, or `lo` and `hi` agree on that many of their `n` bits. -/
theorem sharedBits_spec (n lo hi : Nat) : sharedBits n lo hi = 0 ∨
    lo / 2 ^ (n - sharedBits n lo hi) = hi / 2 ^ (n - sharedBits n lo hi) :=
  sharedBits_go_spec n lo hi n

/-- The leading bits that `lo / 2^n` and `hi / 2^n` share, as a string. Bounds
`lo / 2^n ≤ Ω_U2 ≤ hi / 2^n` make them the first bits of `Ω_U2`
(`Chaitin.U2.bitString_binPrefix_Ω_U2`). -/
def fixedBits (n lo hi : Nat) : String := binString lo (2 ^ n) (sharedBits n lo hi)

/-- The fixed bits after the leading zeros of `fixedBits n lo hi`. -/
def significantBits (n lo hi : Nat) : Nat :=
  sharedBits n lo hi - ((fixedBits n lo hi).toList.takeWhile (· == '0')).length

end Chaitin
