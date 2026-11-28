import Chaitin.U2.Universal.Sim
import Chaitin.Universal.AIT

/-!
# U2 is universal for prefix-free machines

`sim P` runs the `U` program `P` (`Chaitin.U2.Universal.Sim`), so the text of `sim P` for the
program of `U_ait_universal` gives the same result for U2: for every partial computable `C`
with a prefix-free domain there is a U2 text `σ` such that U2, on `σ` followed by any data
`x`, halts exactly when `C x` is defined, and then register `a` holds `outVal (C x)`
(`U2_ait_universal`). So `K_{U2}(y) ≤ K_C(y) + 4·|σ|` (`K_invariance`).

The output convention is `U`'s: `Uf` reads register `a` with `outDec`, and `K` is
`Chaitin.Universal.K`.
-/

namespace Chaitin.U2.Universal

open Chaitin.U2
open Chaitin.Universal (outVal outDec outDec_outVal K)

/-! ## U2 as a partial function -/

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

/-- U2 as a partial function: defined exactly when `w` halts, with value `outDec` of register
`a` at the halt. -/
noncomputable def Uf (w : Word) : Part ℕ :=
  ⟨Halts w, fun h => outDec (Classical.choose (halts_iff_haltsWith.1 h))⟩

theorem mem_Uf {w : Word} {m : ℕ} : m ∈ Uf w ↔ ∃ y, HaltsWith w y ∧ outDec y = m := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨_, Classical.choose_spec (halts_iff_haltsWith.1 h), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy.halts,
      congrArg outDec ((Classical.choose_spec (halts_iff_haltsWith.1 hy.halts)).unique hy)⟩

theorem Uf_eq_of {w : Word} {f : Part ℕ} (h1 : Halts w ↔ f.Dom)
    (h2 : ∀ m ∈ f, HaltsWith w (outVal m)) : Uf w = f := by
  refine Part.ext fun m => ⟨fun h => ?_, fun h => mem_Uf.2 ⟨_, h2 m h, outDec_outVal m⟩⟩
  obtain ⟨y, hy, rfl⟩ := mem_Uf.1 h
  obtain ⟨m', hm'⟩ := Part.dom_iff_mem.1 (h1.1 hy.halts)
  rwa [hy.unique (h2 m' hm'), outDec_outVal]

/-! ## From `U` to U2 -/

/-- The text of `sim P`, followed by `x`, halts on U2 exactly when the text of `P`, followed by
`x`, halts on `U`, and with the same register `a`. -/
theorem sim_word {P : Chaitin.Program} (hP : P.WF = true) (x : Word) :
    (Halts ((sim P).render.toBits ++ x) ↔ Chaitin.Halts (P.render.toBits ++ x)) ∧
      ∀ y, Chaitin.Universal.HaltsWith (P.render.toBits ++ x) y →
        HaltsWith ((sim P).render.toBits ++ x) y := by
  have hU := Chaitin.decode_render P hP x
  have h2 := decode_sim hP x
  refine ⟨⟨fun ⟨Q, d, hd, n, hn⟩ => ?_, fun ⟨Q, d, hd, n, hn⟩ => ?_⟩, fun y hy => ?_⟩
  · rw [h2] at hd
    cases hd
    obtain ⟨k, hk⟩ := (sim_halts_iff hP x).1 ⟨n, hn⟩
    exact ⟨P, x, hU, k, hk⟩
  · rw [hU] at hd
    cases hd
    obtain ⟨k, hk⟩ := (sim_halts_iff hP x).2 ⟨n, hn⟩
    exact ⟨sim P, x, h2, k, hk⟩
  · obtain ⟨Q, d, hd, n, c, hn, hs, rfl⟩ := hy
    rw [hU] at hd
    cases hd
    obtain ⟨k, c2, hk, hs2, hg⟩ := sim_halts_with hP hn hs
    exact ⟨sim P, x, h2, k, c2, hk, hs2, hg⟩

/-! ## Universality -/

/-- **U2 is universal for prefix-free machines.** For every partial computable `C` with a
prefix-free domain there is a U2 text `σ` such that U2 halts on `σ` followed by `x` exactly
when `C x` is defined, and then register `a` holds `outVal (C x)`. -/
theorem U2_ait_universal (C : Word →. ℕ) (hC : Partrec C)
    (hpf : PrefixFree fun x => (C x).Dom) :
    ∃ σ : Text, ∀ x : Word,
      (Halts (σ.toBits ++ x) ↔ (C x).Dom) ∧ ∀ m ∈ C x, HaltsWith (σ.toBits ++ x) (outVal m) := by
  obtain ⟨P, hP, hspec⟩ := Chaitin.Universal.U_ait_program C hC hpf
  refine ⟨(sim P).render, fun x => ?_⟩
  obtain ⟨h1, h2⟩ := sim_word hP x
  exact ⟨h1.trans (hspec x).1, fun m hm => h2 _ ((hspec x).2 m hm)⟩

/-- Universality as an equation of partial functions. -/
theorem U2_ait_computes (C : Word →. ℕ) (hC : Partrec C)
    (hpf : PrefixFree fun x => (C x).Dom) : ∃ σ : Text, ∀ x : Word, Uf (σ.toBits ++ x) = C x := by
  obtain ⟨σ, hσ⟩ := U2_ait_universal C hC hpf
  exact ⟨σ, fun x => Uf_eq_of (hσ x).1 (hσ x).2⟩

/-! ## Complexity -/

/-- **Invariance.** For every partial computable `C` with a prefix-free domain, there is a U2
text `σ` with `K_{U2}(y) ≤ K_C(y) + 4·|σ|` for every `y`. -/
theorem K_invariance (C : Word →. ℕ) (hC : Partrec C) (hpf : PrefixFree fun x => (C x).Dom) :
    ∃ σ : Text, ∀ y, K Uf y ≤ K C y + 4 * σ.length := by
  obtain ⟨σ, hσ⟩ := U2_ait_computes C hC hpf
  refine ⟨σ, fun y => ?_⟩
  rw [K, ENat.iInf₂_add]
  refine le_iInf₂ fun w hw => ?_
  refine (iInf₂_le (σ.toBits ++ w) (by rw [hσ]; exact hw)).trans ?_
  simp [U2.length_toBits, add_comm]

end Chaitin.U2.Universal
