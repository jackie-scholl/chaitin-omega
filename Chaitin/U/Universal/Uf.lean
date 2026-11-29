import Chaitin.Computability.Output
import Chaitin.U.Run

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# `U` as a partial function

`Uf w` is defined exactly when `w` halts, and is then `outDec` of register `a`, so a program
that halts with `outVal m` in `a` computes `m`.
-/

namespace Chaitin.U.Universal

open Chaitin Chaitin.Universal

/-- `w` halts, and at the `%` that halts it, register `a` holds `y`. -/
def HaltsWith (w : Word) (y : ℕ) : Prop :=
  ∃ P d, decode w = some (P, d) ∧
    ∃ n c, run P n (P.start d) = .next c ∧ Chaitin.U.step P c = .halt ∧ c.get 0 = y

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

/-! ## `U` as a partial function -/

/-- `U` as a partial function: defined exactly when `w` halts, with value `outDec` of register
`a` at the halt. -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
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

end Chaitin.U.Universal
