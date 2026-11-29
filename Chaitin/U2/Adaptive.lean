import Chaitin.U2.Jobs

/-!
# The tally of the combined explorer

`ATally` is what the combined explorer (`Chaitin.U2.Best`) returns, with everything in units of
`2^{-R}` for its maximum depth `R`, so a node with `b` bits left weighs `2^b`: the halting mass
and the runs still going (`halt`, `undec`), and, in units of `2^{-R} / D`, the open text and the
lower and upper charges of the leaves (`text`, `dlo`, `dhi`). `ATally.lo` and `ATally.hi` round
them to bounds in units of `2^{-R}`.

A `LeafCharge` gives bounds `(lo, hi)` on `D` times the halting mass from a configuration that
reads past its data; its soundness is `LeafCharge.Sound` (`Chaitin.U2.AdaptiveSound`). `sumTA`
sums the tallies of jobs.
-/

namespace Chaitin.U2

/-- Weights in units of `2^{-R}` (`halt`, `undec`) and of `2^{-R} / D` (`text`, `dlo`, `dhi`), and
the numbers of nodes visited. -/
structure ATally where
  halt : Nat
  /-- Runs still going after `fuel` steps. -/
  undec : Nat
  /-- Open text leaves. -/
  text : Nat
  /-- The lower charges of the data leaves (and, in `Chaitin.U2.exploreTB`, of the open text
  leaves). -/
  dlo : Nat
  /-- The upper charges of the data leaves. -/
  dhi : Nat
  /-- Text nodes visited. -/
  tnodes : Nat
  /-- Data nodes visited. -/
  dnodes : Nat
  deriving DecidableEq, Repr

instance : Add ATally := ⟨fun a b => ⟨a.halt + b.halt, a.undec + b.undec, a.text + b.text,
  a.dlo + b.dlo, a.dhi + b.dhi, a.tnodes + b.tnodes, a.dnodes + b.dnodes⟩⟩

instance : Zero ATally := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

/-- The lower bound, in units of `2^{-R}`, rounding the data leaves down. -/
def ATally.lo (D : Nat) (t : ATally) : Nat := t.halt + t.dlo / D

/-- The upper bound, in units of `2^{-R}`, rounding the open text and the data leaves up. -/
def ATally.hi (D : Nat) (t : ATally) : Nat := t.halt + t.undec + (t.text + t.dhi + D - 1) / D

/-- The bounds `(lo, hi)` on the halting mass from the configuration `c` of `P` that reads past
its data, in units of `1 / D` of its weight. -/
abbrev LeafCharge := Program → Config → Nat × Nat

/-! ## Jobs -/

def sumTA : List ATally → ATally := List.foldr (· + ·) 0

theorem ATally.add_assoc (a b c : ATally) : a + b + c = a + (b + c) := by
  show ATally.mk _ _ _ _ _ _ _ = ATally.mk _ _ _ _ _ _ _
  simp only [ATally.mk.injEq]
  exact ⟨Nat.add_assoc .., Nat.add_assoc .., Nat.add_assoc .., Nat.add_assoc ..,
    Nat.add_assoc .., Nat.add_assoc .., Nat.add_assoc ..⟩

theorem ATally.zero_add (a : ATally) : 0 + a = a := by
  cases a
  show ATally.mk _ _ _ _ _ _ _ = _
  simp only [ATally.mk.injEq]
  exact ⟨Nat.zero_add _, Nat.zero_add _, Nat.zero_add _, Nat.zero_add _, Nat.zero_add _,
    Nat.zero_add _, Nat.zero_add _⟩

theorem ATally.add_zero (a : ATally) : a + 0 = a := by
  cases a
  show ATally.mk _ _ _ _ _ _ _ = _
  simp only [ATally.mk.injEq]
  exact ⟨Nat.add_zero _, Nat.add_zero _, Nat.add_zero _, Nat.add_zero _, Nat.add_zero _,
    Nat.add_zero _, Nat.add_zero _⟩

theorem sumTA_append (l₁ l₂ : List ATally) : sumTA (l₁ ++ l₂) = sumTA l₁ + sumTA l₂ := by
  induction l₁ with
  | nil => exact (ATally.zero_add _).symm
  | cons x l ih =>
    show x + sumTA (l ++ l₂) = x + sumTA l + sumTA l₂
    rw [ih, ATally.add_assoc]

end Chaitin.U2
