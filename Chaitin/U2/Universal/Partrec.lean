import Chaitin.Computability.PartrecTM2
import Chaitin.U2.Universal.TM2

/-!
# Compiled `ToPartrec.Code` machines on U2

The U2 programs for partial computable functions run Mathlib's `PartrecToTM2` machine for a
`ToPartrec.Code`, compiled by `Chaitin.U2.Universal.TM2C` with the layout `specAt`
(`Chaitin.Computability.PartrecTM2`): registers `a b c d` hold the stacks, `a` holds the input
`enc symΓ (trList [n])` and, when the machine stops, the output `outVal m` (`machine_run`).
-/

namespace Chaitin.U2.Universal

open Turing PartrecToTM2 Chaitin.U2 Chaitin.Universal Chaitin.Universal.TM2C
  Chaitin.U2.Universal.TM2C

/-- Where the machine stops with value `m`, having started at `u`: at piece `onHalt` with
`outVal m` in `a`, the other stacks empty, and the input and the registers from `e` up to the
scratch registers `M, M + 1, …` unchanged. -/
structure MachineOut (M : ℕ) (A : ℕ → ℕ) (onHalt : ℕ) (u u' : Config) (m : ℕ) : Prop where
  pc : u'.pc = A onHalt
  get_a : u'.get 0 = outVal m
  get_b : u'.get 1 = 0
  get_c : u'.get 2 = 0
  get_d : u'.get 3 = 0
  input : u'.input = u.input
  size : u'.regs.size = u.regs.size
  get_high : ∀ r, 4 ≤ r → r < M → u'.get r = u.get r

/-- The machine for a code `c` computing `g`, laid out by `specAt c base onHalt` with scratch
registers from `M`, started at its first block with input `[n]` and the other stacks empty: it
never halts when `g n` is undefined, and otherwise stops as `MachineOut` says. -/
theorem machine_run {c : ToPartrec.Code} {g : ℕ →. ℕ} (hc : ∀ n, c.eval [n] = pure <$> g n)
    {base onHalt M : ℕ} {P : Program} {A : ℕ → ℕ} (hM : 4 ≤ M)
    (hC : Compiled (specAt c base onHalt) M tr P A) {u : Config} {n : ℕ}
    (hpc : u.pc = A ((specAt c base onHalt).blk (trNormal c Cont'.halt) none))
    (hsz : M + 4 < u.regs.size) (h0 : u.get 0 = enc symΓ (trList [n]))
    (h1 : u.get 1 = 0) (h2 : u.get 2 = 0) (h3 : u.get 3 = 0) :
    (¬ (g n).Dom → ∀ k, run P k u ≠ .halt) ∧
    ∀ m ∈ g n, ∃ u', Reach P u u' ∧ MachineOut M A onHalt u u' m := by
  set S := specAt c base onHalt
  have hreg : ∀ k, S.reg k < M := fun k => by cases k <;> simp [S, specAt, regK] <;> omega
  have hrel : Rel S M A u (PartrecToTM2.init c [n]) u := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl
      simp only [PartrecToTM2.init, Option.some.injEq] at hl
      subst hl
      exact init_mem_labels c base onHalt
    · simpa [PartrecToTM2.init, target] using hpc
    · intro k
      refine ⟨by have := hreg k; omega, ?_⟩
      cases k <;> simp [PartrecToTM2.init, K'.elim, S, specAt, regK, enc, h0, h1, h2, h3]
    · exact ⟨rfl, rfl, fun _ _ _ => rfl⟩
  have hev := PartrecToTM2.tr_eval c [n]
  rw [hc] at hev
  refine ⟨fun hnd => ?_, fun m hm => ?_⟩
  · have hnd' : ¬ (StateTransition.eval (TM2.step tr) (PartrecToTM2.init c [n])).Dom := by
      rw [hev]; exact hnd
    exact diverges_sim (specAt_valid c _ _) hreg hsz hC hnd' hrel
  · have hmem : PartrecToTM2.halt [m] ∈
        StateTransition.eval (TM2.step tr) (PartrecToTM2.init c [n]) := by
      rw [hev]; exact Part.mem_map _ (Part.mem_map _ hm)
    obtain ⟨u', hr, _, hpc', hT, hF⟩ := eval_sim (specAt_valid c _ _) hreg hsz hC hmem hrel
    refine ⟨u', hr, ⟨by simpa [PartrecToTM2.halt, target, S, specAt] using hpc', ?_, ?_, ?_,
      ?_, hF.1, hF.2.1, fun r hr4 hrM => hF.2.2 r hrM ?_⟩⟩
    · simpa [PartrecToTM2.halt, S, specAt, regK, outVal] using (hT .main).2
    · simpa [PartrecToTM2.halt, S, specAt, regK, enc] using (hT .rev).2
    · simpa [PartrecToTM2.halt, S, specAt, regK, enc] using (hT .aux).2
    · simpa [PartrecToTM2.halt, S, specAt, regK, enc] using (hT .stack).2
    · intro k; cases k <;> simp [specAt, regK] <;> omega

end Chaitin.U2.Universal
