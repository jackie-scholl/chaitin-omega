module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.PFun

/-!
# Prefix complexity

`prefixComplexity V y`, written `K V y` (the notation is scoped to `Chaitin.AIT`), is the prefix
complexity of `y` for a machine `V : List Bool →. β`. A machine `M` that runs `C` after a fixed
prefix `σ` has `K M y ≤ K C y + |σ|` (`K_le_of_prefix`), so `K M` is at most `K C` up to a
constant (`K_le_of_computes`).
-/

@[expose] public section

namespace Chaitin.AIT

/-- The complexity of `y` for the machine `V`: the length of a shortest `w` with `V w = y`, and
`⊤` when there is none. It is prefix complexity when the domain of `V` is prefix-free, as for the
machines of `IsOptimal`. The machines of `IsOptimal` output numbers, so there the complexity of a
word `w` is `K V (Encodable.encode w)`. -/
noncomputable def prefixComplexity {β : Type*} (V : List Bool →. β) (y : β) : ℕ∞ :=
  ⨅ (w : List Bool) (_ : y ∈ V w), (w.length : ℕ∞)

@[inherit_doc] scoped notation "K" => prefixComplexity

variable {β : Type*} {V : List Bool →. β} {y : β}

theorem K_le_length {w : List Bool} (h : y ∈ V w) : K V y ≤ w.length := iInf₂_le w h

theorem le_K_add_iff {n c : ℕ∞} : n ≤ K V y + c ↔ ∀ w, y ∈ V w → n ≤ w.length + c := by
  rw [prefixComplexity, ENat.iInf₂_add, le_iInf₂_iff]

theorem le_K_iff {n : ℕ∞} : n ≤ K V y ↔ ∀ w, y ∈ V w → n ≤ w.length := by
  simpa using le_K_add_iff (V := V) (y := y) (n := n) (c := 0)

/-- A machine that runs `C` after the prefix `σ` needs at most `|σ|` more bits. -/
theorem K_le_of_prefix {M C : List Bool →. β} (σ : List Bool) (h : ∀ x, M (σ ++ x) = C x)
    (y : β) : K M y ≤ K C y + σ.length :=
  le_K_add_iff.2 fun w hw => (K_le_length (by rw [h]; exact hw)).trans (by simp [add_comm])

/-- A machine that runs `C` after some fixed prefix has complexity at most `K C` plus a
constant. -/
theorem K_le_of_computes {M C : List Bool →. β} (h : ∃ σ : List Bool, ∀ x, M (σ ++ x) = C x) :
    ∃ c : ℕ, ∀ y, K M y ≤ K C y + c :=
  let ⟨σ, hσ⟩ := h
  ⟨σ.length, K_le_of_prefix σ hσ⟩

end Chaitin.AIT
