import Chaitin.Computability.PartrecTM2
import Chaitin.U.Universal.TM2
import Chaitin.U.Universal.Uf

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# Compiling `ToPartrec.Code` machines to `U`

The `U` programs for partial computable functions run Mathlib's `PartrecToTM2` machine for a
`ToPartrec.Code`, compiled by `TM2C` with the layout `specAt`
(`Chaitin.Computability.PartrecTM2`): register `a` holds the input `enc symΓ (trList [n])`
and, when the machine stops, the output `outVal m`. `outDec` reads `outVal m` back as `m`, so a
program that halts with `outVal m` in `a` computes `m` (`Uf_eq_of`).
-/

namespace Chaitin.U.Universal

open Turing PartrecToTM2 Chaitin Chaitin.Universal Chaitin.Universal.TM2C Asm TM2C

/-! ## Running a compiled machine -/

/-- Where the machine stops with value `m`, having started at `u`: at fragment `onHalt` with
`outVal m` in `a`, the other stacks empty, and the input and the registers from `e` on
unchanged. -/
structure MachineOut (A : ℕ → ℕ) (onHalt : ℕ) (u u' : Config) (m : ℕ) : Prop where
  pc : u'.pc = A onHalt
  get_a : u'.get 0 = outVal m
  get_b : u'.get 1 = 0
  get_c : u'.get 2 = 0
  get_d : u'.get 3 = 0
  input : u'.input = u.input
  size : u'.regs.size = u.regs.size
  get_high : ∀ r, 4 ≤ r → u'.get r = u.get r

/-- The machine for a code `c` computing `g`, laid out by `specAt c base onHalt`, started at
its first block with input `[n]` and the other stacks empty: it diverges when `g n` is
undefined, and otherwise stops as `MachineOut` says. -/
theorem machine_run {c : ToPartrec.Code} {g : ℕ →. ℕ} (hc : ∀ n, c.eval [n] = pure <$> g n)
    {base onHalt : ℕ} {P : Program} {A : ℕ → ℕ}
    (hC : (specAt c base onHalt).Compiled tr P A) {u : Config} {n : ℕ}
    (hpc : u.pc = A ((specAt c base onHalt).blk (trNormal c Cont'.halt) none))
    (hsz : 4 ≤ u.regs.size) (h0 : u.get 0 = enc symΓ (trList [n]))
    (h1 : u.get 1 = 0) (h2 : u.get 2 = 0) (h3 : u.get 3 = 0) :
    (¬ (g n).Dom → Diverges P u) ∧
    ∀ m ∈ g n, ∃ u', Reach P u u' ∧ MachineOut A onHalt u u' m := by
  set S := specAt c base onHalt
  have hrel : S.Rel A u (PartrecToTM2.init c [n]) u := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl
      simp only [PartrecToTM2.init, Option.some.injEq] at hl
      subst hl
      simpa [S, specAt] using codeSupp_self c Cont'.halt (trStmts₁_self _)
    · simpa [PartrecToTM2.init, Spec.target] using hpc
    · intro k
      refine ⟨by cases k <;> simp [S, specAt, regK] <;> omega, ?_⟩
      cases k <;> simp [PartrecToTM2.init, K'.elim, S, specAt, regK, enc, h0, h1, h2, h3]
    · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  have hev := PartrecToTM2.tr_eval c [n]
  rw [hc] at hev
  refine ⟨fun hnd => ?_, fun m hm => ?_⟩
  · have hnd' : ¬ (StateTransition.eval (TM2.step tr) (PartrecToTM2.init c [n])).Dom := by
      rw [hev]; exact hnd
    exact S.diverges_sim (specAt_valid c _ _) hC hnd' hrel
  · have hmem : PartrecToTM2.halt [m] ∈
        StateTransition.eval (TM2.step tr) (PartrecToTM2.init c [n]) := by
      rw [hev]; exact Part.mem_map _ (Part.mem_map _ hm)
    obtain ⟨u', hr, _, hpc', hT, hF⟩ := S.eval_sim (specAt_valid c _ _) hC hmem hrel
    refine ⟨u', hr, ⟨by simpa [PartrecToTM2.halt, Spec.target, S, specAt] using hpc', ?_, ?_, ?_,
      ?_, hF.1, hF.2.1, fun r hr4 => hF.2.2 r ?_⟩⟩
    · simpa [PartrecToTM2.halt, S, specAt, regK, outVal] using (hT .main).2
    · simpa [PartrecToTM2.halt, S, specAt, regK, enc] using (hT .rev).2
    · simpa [PartrecToTM2.halt, S, specAt, regK, enc] using (hT .aux).2
    · simpa [PartrecToTM2.halt, S, specAt, regK, enc] using (hT .stack).2
    · intro k; cases k <;> simp [S, specAt, regK] <;> omega

/-! ## `U` as a partial function -/

theorem mem_Uf_of {w : Word} {m : ℕ} (h : HaltsWith w (outVal m)) : m ∈ Uf w :=
  mem_Uf.2 ⟨_, h, outDec_outVal m⟩

/-- `Uf w = f` when `w` halts exactly when `f` is defined, with `outVal` of its value in `a`. -/
theorem Uf_eq_of {w : Word} {f : Part ℕ} (h1 : Halts w ↔ f.Dom)
    (h2 : ∀ m ∈ f, HaltsWith w (outVal m)) : Uf w = f := by
  refine Part.ext fun m => ⟨fun h => ?_, fun h => mem_Uf_of (h2 m h)⟩
  obtain ⟨y, hy, rfl⟩ := mem_Uf.1 h
  obtain ⟨m', hm'⟩ := Part.dom_iff_mem.1 (h1.1 hy.halts)
  rwa [hy.unique (h2 m' hm'), outDec_outVal]

end Chaitin.U.Universal
