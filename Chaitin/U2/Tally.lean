module

/-!
# Tallies

A `Tally` sums what the explorers find below a prefix: the weight of the halting words, of the
runs still going, and of the open leaves, with the lower and upper bounds on `Ω_U2` they give
(`Tally.lo`, `Tally.hi`, and `Tally.loS`, `Tally.hiS` before rounding), and the numbers of nodes
visited. The certificates state only the weights (`Weights`, `Tally.weights`), so that a change
in how the explorers count their nodes leaves them valid.
-/

@[expose] public section

namespace Chaitin.U2

/-- The denominator `D` of the combined explorer's weights, and of the tables that charge its
leaves (`Chaitin.U2.Potential`, `Chaitin.U2.DataBound`). Not inlined, since compiled code builds
a literal of `2^32` or more from its decimal string at every use. -/
@[noinline] def potD : Nat := 2 ^ 32

/-- Weights in units of `2^{-R}` (`halt`, `undec`) and of `2^{-R} / D` (`text`, `dlo`, `dhi`), and
the numbers of nodes visited. The plain explorer (`Chaitin.U2.exploreT`) uses `D = 1` and counts
no nodes; the combined explorer (`Chaitin.U2.exploreText`) uses `D = potD`. -/
structure Tally where
  /-- Halting words. -/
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

/-! ## Leaves and nodes -/

/-- Halting words of weight `w`. -/
def Tally.ofHalt (w : Nat) : Tally := ⟨w, 0, 0, 0, 0, 0, 0⟩

/-- Runs of weight `w` still going. -/
def Tally.ofUndec (w : Nat) : Tally := ⟨0, w, 0, 0, 0, 0, 0⟩

/-- Open text charged `lo` from below and `hi` from above. -/
def Tally.ofText (lo hi : Nat) : Tally := ⟨0, 0, hi, lo, 0, 0, 0⟩

/-- A data leaf charged `lo` from below and `hi` from above. -/
def Tally.ofData (lo hi : Nat) : Tally := ⟨0, 0, 0, lo, hi, 0, 0⟩

/-- One text node. -/
def Tally.tnode : Tally := ⟨0, 0, 0, 0, 0, 1, 0⟩

/-- One data node. -/
def Tally.dnode : Tally := ⟨0, 0, 0, 0, 0, 0, 1⟩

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

theorem Tally.add_comm (a b : Tally) : a + b = b + a := by
  show Tally.mk _ _ _ _ _ _ _ = Tally.mk _ _ _ _ _ _ _
  simp only [Tally.mk.injEq]
  exact ⟨Nat.add_comm .., Nat.add_comm .., Nat.add_comm .., Nat.add_comm ..,
    Nat.add_comm .., Nat.add_comm .., Nat.add_comm ..⟩

theorem Tally.add_left_comm (a b c : Tally) : a + (b + c) = b + (a + c) := by
  rw [← Tally.add_assoc, Tally.add_comm a b, Tally.add_assoc]

instance : Std.Associative (α := Tally) (· + ·) := ⟨Tally.add_assoc⟩

instance : Std.Commutative (α := Tally) (· + ·) := ⟨Tally.add_comm⟩

instance : Std.LawfulIdentity (α := Tally) (· + ·) 0 where
  left_id := Tally.zero_add
  right_id := Tally.add_zero

/-- The lower bound, in units of `2^{-n} / D`. -/
def Tally.loS (D : Nat) (t : Tally) : Nat := D * t.halt + t.dlo

/-- The upper bound, in units of `2^{-n} / D`. -/
def Tally.hiS (D : Nat) (t : Tally) : Nat := D * (t.halt + t.undec) + t.text + t.dhi

/-- The width `text + dhi − dlo` of the charges of the open text and the data leaves, in units of
`2^{-n} / D`: with `D · undec`, the gap `hiS − loS` before rounding. -/
def Tally.chargeWidth (t : Tally) : Nat := t.text + t.dhi - t.dlo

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

/-! ### The bounds of the leaves and nodes -/

@[simp] theorem Tally.loS_ofHalt (D w : Nat) : (Tally.ofHalt w).loS D = D * w := rfl

@[simp] theorem Tally.hiS_ofHalt (D w : Nat) : (Tally.ofHalt w).hiS D = D * w := rfl

@[simp] theorem Tally.loS_ofUndec (D w : Nat) : (Tally.ofUndec w).loS D = 0 := rfl

@[simp] theorem Tally.hiS_ofUndec (D w : Nat) : (Tally.ofUndec w).hiS D = D * w :=
  congrArg (D * · + 0 + 0) (Nat.zero_add w)

@[simp] theorem Tally.loS_ofText (D lo hi : Nat) : (Tally.ofText lo hi).loS D = lo :=
  Nat.zero_add lo

@[simp] theorem Tally.hiS_ofText (D lo hi : Nat) : (Tally.ofText lo hi).hiS D = hi :=
  Nat.zero_add hi

@[simp] theorem Tally.loS_ofData (D lo hi : Nat) : (Tally.ofData lo hi).loS D = lo :=
  Nat.zero_add lo

@[simp] theorem Tally.hiS_ofData (D lo hi : Nat) : (Tally.ofData lo hi).hiS D = hi :=
  Nat.zero_add hi

@[simp] theorem Tally.loS_tnode (D : Nat) : Tally.tnode.loS D = 0 := rfl

@[simp] theorem Tally.hiS_tnode (D : Nat) : Tally.tnode.hiS D = 0 := rfl

@[simp] theorem Tally.loS_dnode (D : Nat) : Tally.dnode.loS D = 0 := rfl

@[simp] theorem Tally.hiS_dnode (D : Nat) : Tally.dnode.hiS D = 0 := rfl

/-! ## Weights -/

/-- What the certificates state of a `Tally`: its weights, without the node counts. -/
structure Weights where
  /-- `Tally.halt`. -/
  halt : Nat
  /-- `Tally.undec`. -/
  undec : Nat
  /-- `Tally.text`. -/
  text : Nat
  /-- `Tally.dlo`. -/
  dlo : Nat
  /-- `Tally.dhi`. -/
  dhi : Nat
  deriving DecidableEq, Repr, Inhabited

instance : Add Weights := ⟨fun a b => ⟨a.halt + b.halt, a.undec + b.undec, a.text + b.text,
  a.dlo + b.dlo, a.dhi + b.dhi⟩⟩

instance : Zero Weights := ⟨⟨0, 0, 0, 0, 0⟩⟩

/-- The weights of a tally, dropping the node counts. -/
def Tally.weights (t : Tally) : Weights := ⟨t.halt, t.undec, t.text, t.dlo, t.dhi⟩

theorem Tally.weights_add (a b : Tally) : (a + b).weights = a.weights + b.weights := rfl

theorem Tally.weights_zero : (0 : Tally).weights = 0 := rfl

/-! ## Bounds -/

/-- The lower bound, in units of `2^{-R}`, rounding the data leaves down. -/
def Weights.lo (D : Nat) (t : Weights) : Nat := t.halt + t.dlo / D

/-- The upper bound, in units of `2^{-R}`, rounding the open text and the data leaves up. -/
def Weights.hi (D : Nat) (t : Weights) : Nat := t.halt + t.undec + (t.text + t.dhi + D - 1) / D

/-- `Weights.lo` of the weights. -/
def Tally.lo (D : Nat) (t : Tally) : Nat := t.weights.lo D

/-- `Weights.hi` of the weights. -/
def Tally.hi (D : Nat) (t : Tally) : Nat := t.weights.hi D

end Chaitin.U2
