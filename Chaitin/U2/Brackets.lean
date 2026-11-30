module

public import Chaitin.Computability.Kraft

/-!
# Brackets

`Brackets lo hi D x` says that the naturals `lo` and `hi` bound `x` in units of `1 / D`:
`lo ≤ D · x ≤ hi`. The explorers' bounds are all of this form: a charger's or `dataBound`'s on a
halting mass (`Chaitin.U2.Charger.Sound`, `Chaitin.U2.BTable.Sound`), and a tally's on the mass
below a prefix, scaled by `2^n` (`Chaitin.U2.Tally.Bounds`).
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

/-- `lo ≤ D · x ≤ hi`. -/
structure Brackets (lo hi D : ℕ) (x : ℝ≥0∞) : Prop where
  lo_le : (lo : ℝ≥0∞) ≤ D * x
  le_hi : (D : ℝ≥0∞) * x ≤ hi

namespace Brackets

variable {lo hi lo' hi' D : ℕ} {x y : ℝ≥0∞}

theorem add (ha : Brackets lo hi D x) (hb : Brackets lo' hi' D y) :
    Brackets (lo + lo') (hi + hi') D (x + y) := by
  constructor <;> push_cast <;> rw [mul_add]
  · exact add_le_add ha.1 hb.1
  · exact add_le_add ha.2 hb.2

theorem mono (h : Brackets lo hi D x) (hl : lo' ≤ lo) (hh : hi ≤ hi') : Brackets lo' hi' D x :=
  ⟨le_trans (by exact_mod_cast hl) h.1, le_trans h.2 (by exact_mod_cast hh)⟩

theorem mul (k : ℕ) (h : Brackets lo hi D x) : Brackets (k * lo) (k * hi) D (k * x) := by
  constructor <;> push_cast <;> rw [mul_left_comm]
  · gcongr; exact h.1
  · gcongr; exact h.2

theorem zero : Brackets 0 hi D 0 := ⟨by simp, by simp⟩

theorem of_le_one (hx : x ≤ 1) : Brackets 0 D D x :=
  ⟨by simp, by calc (D : ℝ≥0∞) * x ≤ D * 1 := by gcongr
                _ = D := mul_one _⟩

theorem sum {ι : Type} (l : List ι) {lo hi : ι → ℕ} {x : ι → ℝ≥0∞}
    (h : ∀ i ∈ l, Brackets (lo i) (hi i) D (x i)) :
    Brackets (l.map lo).sum (l.map hi).sum D (l.map x).sum := by
  induction l with
  | nil => exact zero
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

end Brackets

theorem two_pow_length_mul_weight (p : List Bool) : 2 ^ p.length * weight p = 1 :=
  ENNReal.two_pow_mul_inv_two_pow _

/-- Bounds on `x` relative to the weight of `p` bracket `2^{|p|} · x`. -/
theorem brackets_of_weight {p : List Bool} {x : ℝ≥0∞} {lo hi D : ℕ}
    (h1 : weight p * lo ≤ x * D) (h2 : x * D ≤ weight p * hi) :
    Brackets lo hi D (2 ^ p.length * x) := by
  constructor
  · calc (lo : ℝ≥0∞) = 2 ^ p.length * (weight p * lo) := by
          rw [← mul_assoc, two_pow_length_mul_weight, one_mul]
      _ ≤ 2 ^ p.length * (x * D) := by gcongr
      _ = _ := by ring
  · calc (D : ℝ≥0∞) * (2 ^ p.length * x) = 2 ^ p.length * (x * D) := by ring
      _ ≤ 2 ^ p.length * (weight p * hi) := by gcongr
      _ = hi := by rw [← mul_assoc, two_pow_length_mul_weight, one_mul]

end Chaitin.U2
