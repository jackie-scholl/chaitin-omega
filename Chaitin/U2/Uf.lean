import Chaitin.Computability.Machine
import Chaitin.Compile.PartrecTM2
import Chaitin.U2.RunFacts

/-!
# U2 as a partial function

`HaltsWith w y`: `w` halts on U2 with `y` in register `a`. `Uf w` is `outDec y` for that `y`,
and undefined when `w` does not halt (`mem_Uf`, `Uf_eq_of`).
-/

namespace Chaitin.U2

open Chaitin.Compile

/-- `w` halts on U2, and at the `%` that halts it, register `a` holds `y`. -/
def HaltsWith (w : Word) (y : ℕ) : Prop :=
  ∃ P d, decode w = some (P, d) ∧
    ∃ n c, run P n (P.start d) = .next c ∧ U2.step P c = .halt ∧ c.get 0 = y

theorem HaltsWith.unique {w : Word} {y y' : ℕ} (h : HaltsWith w y) (h' : HaltsWith w y') :
    y = y' := by
  obtain ⟨P, d, hd, n, c, hn, hs, rfl⟩ := h
  obtain ⟨P', d', hd', n', c', hn', hs', rfl⟩ := h'
  rw [hd] at hd'
  cases hd'
  rw [halt_config_unique hn hs hn' hs']

theorem HaltsWith.halts {w : Word} {y : ℕ} (h : HaltsWith w y) : Halts w := by
  obtain ⟨P, d, hd, n, c, hn, hs, -⟩ := h
  exact ⟨P, d, hd, n + 1, run_succ_halt hn hs⟩

theorem halts_iff_haltsWith {w : Word} : Halts w ↔ ∃ y, HaltsWith w y := by
  refine ⟨fun ⟨P, d, hd, n, hn⟩ => ?_, fun ⟨_, h⟩ => h.halts⟩
  obtain ⟨k, c, -, hk, hs⟩ := run_halt_split n _ hn
  exact ⟨c.get 0, P, d, hd, k, c, hk, hs, rfl⟩

/-- U2's halting behaviour. -/
def haltSpec : HaltSpec := ⟨HaltsWith, HaltsWith.unique⟩

theorem haltSpec_halts {w : Word} : haltSpec.Halts w ↔ Halts w := halts_iff_haltsWith.symm

/-- U2 as a partial function: defined exactly when `w` halts, with value `outDec` of register
`a` at the halt. -/
noncomputable def Uf : Word →. ℕ := fun w => (haltSpec.fn w).map outDec

theorem dom_Uf {w : Word} : (Uf w).Dom ↔ Halts w := haltSpec_halts

theorem mem_Uf {w : Word} {m : ℕ} : m ∈ Uf w ↔ ∃ y, HaltsWith w y ∧ outDec y = m := by
  simp only [Uf, Part.mem_map_iff, HaltSpec.mem_fn]
  rfl

theorem Uf_eq_of {w : Word} {f : Part ℕ} (h1 : Halts w ↔ f.Dom)
    (h2 : ∀ m ∈ f, HaltsWith w (outVal m)) : Uf w = f := by
  refine Part.ext fun m => ⟨fun h => ?_, fun h => mem_Uf.2 ⟨_, h2 m h, outDec_outVal m⟩⟩
  obtain ⟨y, hy, rfl⟩ := mem_Uf.1 h
  obtain ⟨m', hm'⟩ := Part.dom_iff_mem.1 (h1.1 hy.halts)
  rwa [HaltsWith.unique hy (h2 m' hm'), outDec_outVal]

end Chaitin.U2
