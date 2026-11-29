/-!
# Tallies

A `Tally` sums what the explorers find below a prefix: the weight of the halting words, of the
runs still going, and of the open leaves, with the lower and upper bounds on `Ω_U2` they give
(`Tally.lo`, `Tally.hi`, and `Tally.loS`, `Tally.hiS` before rounding).
-/

namespace Chaitin.U2

/-- Weights in units of `2^{-R}` (`halt`, `undec`) and of `2^{-R} / D` (`text`, `dlo`, `dhi`), and
the numbers of nodes visited. The plain explorer (`Chaitin.U2.exploreT`) uses `D = 1` and counts
no nodes; the combined explorer (`Chaitin.U2.exploreText`) uses `D = potD`. -/
structure Tally where
  halt : Nat
  /-- Runs still going after `fuel` steps. -/
  undec : Nat
  /-- Open text leaves. -/
  text : Nat
  /-- The lower charges of the data leaves (and, in `Chaitin.U2.exploreText`, of the open text
  leaves). -/
  dlo : Nat
  /-- The upper charges of the data leaves: here, complete programs that still read after `r`
  bits. -/
  dhi : Nat
  /-- Text nodes visited. -/
  tnodes : Nat
  /-- Data nodes visited. -/
  dnodes : Nat
  deriving DecidableEq, Repr, Inhabited

instance : Add Tally := ⟨fun a b => ⟨a.halt + b.halt, a.undec + b.undec, a.text + b.text,
  a.dlo + b.dlo, a.dhi + b.dhi, a.tnodes + b.tnodes, a.dnodes + b.dnodes⟩⟩

instance : Zero Tally := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

/-- The lower bound, in units of `2^{-R}`, rounding the data leaves down. -/
def Tally.lo (D : Nat) (t : Tally) : Nat := t.halt + t.dlo / D

/-- The upper bound, in units of `2^{-R}`, rounding the open text and the data leaves up. -/
def Tally.hi (D : Nat) (t : Tally) : Nat := t.halt + t.undec + (t.text + t.dhi + D - 1) / D

def Tally.sum : List Tally → Tally := List.foldr (· + ·) 0

theorem Tally.add_assoc (a b c : Tally) : a + b + c = a + (b + c) := by
  show Tally.mk _ _ _ _ _ _ _ = Tally.mk _ _ _ _ _ _ _
  simp only [Tally.mk.injEq]
  exact ⟨Nat.add_assoc .., Nat.add_assoc .., Nat.add_assoc .., Nat.add_assoc ..,
    Nat.add_assoc .., Nat.add_assoc .., Nat.add_assoc ..⟩

theorem Tally.zero_add (a : Tally) : 0 + a = a := by
  cases a
  show Tally.mk _ _ _ _ _ _ _ = _
  simp only [Tally.mk.injEq]
  exact ⟨Nat.zero_add _, Nat.zero_add _, Nat.zero_add _, Nat.zero_add _, Nat.zero_add _,
    Nat.zero_add _, Nat.zero_add _⟩

theorem Tally.add_zero (a : Tally) : a + 0 = a := by
  cases a
  show Tally.mk _ _ _ _ _ _ _ = _
  simp only [Tally.mk.injEq]
  exact ⟨Nat.add_zero _, Nat.add_zero _, Nat.add_zero _, Nat.add_zero _, Nat.add_zero _,
    Nat.add_zero _, Nat.add_zero _⟩

theorem Tally.sum_append (l₁ l₂ : List Tally) : Tally.sum (l₁ ++ l₂) = Tally.sum l₁ + Tally.sum l₂ := by
  induction l₁ with
  | nil => exact (Tally.zero_add _).symm
  | cons x l ih =>
    show x + Tally.sum (l ++ l₂) = x + Tally.sum l + Tally.sum l₂
    rw [ih, Tally.add_assoc]

/-- The lower bound, in units of `2^{-n} / D`. -/
def Tally.loS (D : Nat) (t : Tally) : Nat := D * t.halt + t.dlo

/-- The upper bound, in units of `2^{-n} / D`. -/
def Tally.hiS (D : Nat) (t : Tally) : Nat := D * (t.halt + t.undec) + t.text + t.dhi

theorem Tally.loS_add (D : Nat) (a b : Tally) : (a + b).loS D = a.loS D + b.loS D := by
  change D * (a.halt + b.halt) + (a.dlo + b.dlo) = D * a.halt + a.dlo + (D * b.halt + b.dlo)
  rw [Nat.mul_add]
  omega

theorem Tally.hiS_add (D : Nat) (a b : Tally) : (a + b).hiS D = a.hiS D + b.hiS D := by
  change D * (a.halt + b.halt + (a.undec + b.undec)) + (a.text + b.text) + (a.dhi + b.dhi) =
    D * (a.halt + a.undec) + a.text + a.dhi + (D * (b.halt + b.undec) + b.text + b.dhi)
  simp only [Nat.mul_add]
  omega

theorem Tally.loS_zero (D : Nat) : (0 : Tally).loS D = 0 := by
  change D * 0 + 0 = 0
  simp

theorem Tally.hiS_zero (D : Nat) : (0 : Tally).hiS D = 0 := by
  change D * (0 + 0) + 0 + 0 = 0
  simp

end Chaitin.U2
