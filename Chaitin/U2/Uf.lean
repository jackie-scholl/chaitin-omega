module

public import Chaitin.Computability.Machine
public import Chaitin.U2.RunFacts

/-!
# U2 as a partial function

`HaltsWith w y`: `w` halts on U2 with `y` in register `a`. `Uf w` is that `y`, and undefined
when `w` does not halt (`mem_Uf`, `Uf_eq_of`).
-/

@[expose] public section

namespace Chaitin.U2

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

/-- U2 as a partial function: defined exactly when `w` halts, with value register `a` at the
halt. -/
noncomputable def Uf : Word →. ℕ := haltSpec.fn

theorem dom_Uf {w : Word} : (Uf w).Dom ↔ Halts w := haltSpec_halts

theorem mem_Uf {w : Word} {m : ℕ} : m ∈ Uf w ↔ HaltsWith w m := HaltSpec.mem_fn

theorem Uf_eq_of {w : Word} {f : Part ℕ} (h1 : Halts w ↔ f.Dom)
    (h2 : ∀ m ∈ f, HaltsWith w m) : Uf w = f :=
  HaltSpec.fn_eq_of (haltSpec_halts.trans h1) h2

end Chaitin.U2
