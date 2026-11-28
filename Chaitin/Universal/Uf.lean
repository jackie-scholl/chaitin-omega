import Mathlib.Data.ENat.Lattice
import Mathlib.Data.PFun
import Chaitin.Bounds

/-!
# `U` as a partial function, and prefix complexity

`Uf w` is defined exactly when `w` halts, and is then `outDec` of register `a`, so a program
that halts with `outVal m` in `a` computes `m`. `K V y` is the prefix complexity of `y` for a
machine `V`.
-/

namespace Chaitin.Universal

open Chaitin

/-- `w` halts, and at the `%` that halts it, register `a` holds `y`. -/
def HaltsWith (w : Word) (y : ℕ) : Prop :=
  ∃ P d, decode w = some (P, d) ∧
    ∃ n c, run P n (P.start d) = .next c ∧ Chaitin.step P c = .halt ∧ c.get 0 = y

theorem HaltsWith.unique {w : Word} {y y' : ℕ} (h : HaltsWith w y) (h' : HaltsWith w y') :
    y = y' := by
  obtain ⟨P, d, hd, n, c, hn, hs, rfl⟩ := h
  obtain ⟨P', d', hd', n', c', hn', hs', rfl⟩ := h'
  rw [hd] at hd'
  cases hd'
  rw [(halt_config_unique hn hs hn' hs').2]

theorem HaltsWith.halts {w : Word} {y : ℕ} (h : HaltsWith w y) : Halts w := by
  obtain ⟨P, d, hd, n, c, hn, hs, -⟩ := h
  exact ⟨P, d, hd, n + 1, run_succ_halt hn hs⟩

theorem halts_iff_haltsWith {w : Word} : Halts w ↔ ∃ y, HaltsWith w y := by
  refine ⟨fun ⟨P, d, hd, n, hn⟩ => ?_, fun ⟨_, h⟩ => h.halts⟩
  obtain ⟨k, c, -, hk, hs⟩ := run_halt_split n _ hn
  exact ⟨c.get 0, P, d, hd, k, c, hk, hs, rfl⟩

/-! ## Reading the output -/

/-- The value `outVal` encodes: read base-128 digits, lowest first, as binary digits (`4` is
`1`, `3` is `0`) up to the first other digit. Every number decodes to something. -/
def outDec (y : ℕ) : ℕ :=
  if y % 128 = 3 ∨ y % 128 = 4 then 2 * outDec (y / 128) + (y % 128 - 3) else 0
decreasing_by omega

theorem outDec_eq (y : ℕ) :
    outDec y = if y % 128 = 3 ∨ y % 128 = 4 then 2 * outDec (y / 128) + (y % 128 - 3) else 0 := by
  rw [outDec]

theorem outDec_le (y : ℕ) : outDec y ≤ y := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rw [outDec_eq]
    split
    · have := ih (y / 128) (by omega)
      omega
    · omega

/-! ## `U` as a partial function -/

/-- `U` as a partial function: defined exactly when `w` halts, with value `outDec` of register
`a` at the halt. -/
noncomputable def Uf (w : Word) : Part ℕ :=
  ⟨Halts w, fun h => outDec (Classical.choose (halts_iff_haltsWith.1 h))⟩

theorem Uf_dom {w : Word} : (Uf w).Dom ↔ Halts w := Iff.rfl

theorem mem_Uf {w : Word} {m : ℕ} : m ∈ Uf w ↔ ∃ y, HaltsWith w y ∧ outDec y = m := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨_, Classical.choose_spec (halts_iff_haltsWith.1 h), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy.halts,
      congrArg outDec ((Classical.choose_spec (halts_iff_haltsWith.1 hy.halts)).unique hy)⟩

/-! ## Complexity -/

/-- The prefix complexity of `y` for the machine `V`: the length of a shortest `w` with
`V w = y`, and `⊤` when there is none. -/
noncomputable def K (V : Word →. ℕ) (y : ℕ) : ℕ∞ := ⨅ (w : Word) (_ : y ∈ V w), (w.length : ℕ∞)

end Chaitin.Universal
