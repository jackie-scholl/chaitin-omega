import Mathlib.Data.ENat.Lattice
import Mathlib.Data.PFun

/-!
# Prefix complexity

`K V y` is the prefix complexity of `y` for a machine `V : List Bool →. ℕ`. A machine `M` that
runs `C` after a fixed prefix `σ` has `K M y ≤ K C y + |σ|` (`K_le_of_prefix`), so `K M` is at
most `K C` up to a constant (`K_le_of_computes`).
-/

namespace Chaitin

/-- The complexity of `y` for the machine `V`: the length of a shortest `w` with `V w = y`, and
`⊤` when there is none. It is prefix complexity when the domain of `V` is prefix-free, as for the
machines of `IsOptimal`. Outputs are numbers, so the complexity of a word `w` is
`K V (Encodable.encode w)`. -/
noncomputable def K (V : List Bool →. ℕ) (y : ℕ) : ℕ∞ :=
  ⨅ (w : List Bool) (_ : y ∈ V w), (w.length : ℕ∞)

variable {V : List Bool →. ℕ} {y : ℕ}

theorem K_le_length {w : List Bool} (h : y ∈ V w) : K V y ≤ w.length := iInf₂_le w h

theorem le_K_add_iff {n c : ℕ∞} : n ≤ K V y + c ↔ ∀ w, y ∈ V w → n ≤ w.length + c := by
  rw [K, ENat.iInf₂_add, le_iInf₂_iff]

theorem le_K_iff {n : ℕ∞} : n ≤ K V y ↔ ∀ w, y ∈ V w → n ≤ w.length := by
  simpa using le_K_add_iff (V := V) (y := y) (n := n) (c := 0)

/-- A machine that runs `C` after the prefix `σ` needs at most `|σ|` more bits. -/
theorem K_le_of_prefix {M C : List Bool →. ℕ} (σ : List Bool) (h : ∀ x, M (σ ++ x) = C x)
    (y : ℕ) : K M y ≤ K C y + σ.length :=
  le_K_add_iff.2 fun w hw => (K_le_length (by rw [h]; exact hw)).trans (by simp [add_comm])

/-- A machine that runs `C` after some fixed prefix has complexity at most `K C` plus a
constant. -/
theorem K_le_of_computes {M C : List Bool →. ℕ} (h : ∃ σ : List Bool, ∀ x, M (σ ++ x) = C x) :
    ∃ c : ℕ, ∀ y, K M y ≤ K C y + c :=
  let ⟨σ, hσ⟩ := h
  ⟨σ.length, K_le_of_prefix σ hσ⟩

end Chaitin
