import Chaitin.Universal.Partrec
import Chaitin.Universal.Search

/-!
# `U` is universal for prefix-free machines

For every partial computable `C : Word →. ℕ` with a prefix-free domain there is a program text
`σ` such that `U`, on `σ` followed by any data `x`, halts exactly when `C x` is defined, and
then register `a` holds `outVal (C x)` (`U_ait_universal`). So `K_U(y) ≤ K_C(y) + 7·|σ|`
(`K_invariance`).

The program keeps the prefix `p` read so far in register `e`, as the stack `trList [num p]`,
and loops:

1. copy `e` to `a` and run the compiled domain search on `num p` (`exists_domSearch`); it halts
   at the test fragment, with `outVal m` in `a`;
2. if `m = 0`, `p` is in the domain of `C`: copy `e` to `a` and run the compiled machine for
   `C ∘ pre` on `num p`, which halts at the final `%`;
3. otherwise read one bit `b` into `f`, push it on `e` (giving `num (p ++ [b])`) and loop.

Prefix-freeness makes the search on a proper prefix of a word in the domain answer "read more",
so the program reads exactly that word.
-/

namespace Chaitin.Universal

open Turing PartrecToTM2 Chaitin Asm TM2C

/-! ## Running a compiled machine -/

/-- The machine for code `c`, laid out by `specAt c base onHalt`, started at its first block
with input `[n]` and the other stacks empty: it diverges when `c.eval [n]` is undefined, and
otherwise reaches fragment `onHalt` with the result on `a`, the other stacks empty, and the
input and registers from `e` on unchanged. -/
theorem machine_run {c : ToPartrec.Code} {base onHalt : ℕ} {P : Program} {A : ℕ → ℕ}
    (hC : (specAt c base onHalt).Compiled tr P A) {u : Config} {n : ℕ}
    (hpc : u.pc = A ((specAt c base onHalt).blk (trNormal c Cont'.halt) none))
    (hsz : 4 ≤ u.regs.size) (h0 : u.get 0 = enc symΓ (trList [n]))
    (h1 : u.get 1 = 0) (h2 : u.get 2 = 0) (h3 : u.get 3 = 0) :
    (¬ (c.eval [n]).Dom → Diverges P u) ∧
    ∀ v ∈ c.eval [n], ∃ u', Reach P u u' ∧ u'.pc = A onHalt ∧
      u'.get 0 = enc symΓ (trList v) ∧ u'.get 1 = 0 ∧ u'.get 2 = 0 ∧ u'.get 3 = 0 ∧
      u'.input = u.input ∧ u'.regs.size = u.regs.size ∧ ∀ r, 4 ≤ r → u'.get r = u.get r := by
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
  refine ⟨fun hnd => ?_, fun v hv => ?_⟩
  · have hnd' : ¬ (StateTransition.eval (TM2.step tr) (PartrecToTM2.init c [n])).Dom := by
      rw [hev]; exact hnd
    exact S.diverges_sim (specAt_valid c _ _) hC hnd' hrel
  · have hmem : PartrecToTM2.halt v ∈
        StateTransition.eval (TM2.step tr) (PartrecToTM2.init c [n]) := by
      rw [hev]; exact Part.mem_map _ hv
    obtain ⟨u', hr, _, hpc', hT, hF⟩ := S.eval_sim (specAt_valid c _ _) hC hmem hrel
    refine ⟨u', hr, by simpa [PartrecToTM2.halt, Spec.target, S, specAt] using hpc', ?_, ?_, ?_, ?_,
      hF.1, hF.2.1, fun r hr4 => hF.2.2 r ?_⟩
    · simpa [PartrecToTM2.halt, S, specAt, regK] using (hT .main).2
    · simpa [PartrecToTM2.halt, S, specAt, regK, enc] using (hT .rev).2
    · simpa [PartrecToTM2.halt, S, specAt, regK, enc] using (hT .aux).2
    · simpa [PartrecToTM2.halt, S, specAt, regK, enc] using (hT .stack).2
    · intro k; cases k <;> simp [S, specAt, regK] <;> omega

/-- `machine_run` for a code computing `g : ℕ →. ℕ`. -/
theorem machine_run' {c : ToPartrec.Code} {g : ℕ →. ℕ} (hc : ∀ n, c.eval [n] = pure <$> g n)
    {base onHalt : ℕ} {P : Program} {A : ℕ → ℕ}
    (hC : (specAt c base onHalt).Compiled tr P A) {u : Config} {n : ℕ}
    (hpc : u.pc = A ((specAt c base onHalt).blk (trNormal c Cont'.halt) none))
    (hsz : 4 ≤ u.regs.size) (h0 : u.get 0 = enc symΓ (trList [n]))
    (h1 : u.get 1 = 0) (h2 : u.get 2 = 0) (h3 : u.get 3 = 0) :
    (¬ (g n).Dom → Diverges P u) ∧
    ∀ m ∈ g n, ∃ u', Reach P u u' ∧ u'.pc = A onHalt ∧
      u'.get 0 = outVal m ∧ u'.get 1 = 0 ∧ u'.get 2 = 0 ∧ u'.get 3 = 0 ∧
      u'.input = u.input ∧ u'.regs.size = u.regs.size ∧ ∀ r, 4 ≤ r → u'.get r = u.get r := by
  obtain ⟨hd, hv⟩ := machine_run hC hpc hsz h0 h1 h2 h3
  refine ⟨fun hnd => hd (by rw [hc]; exact hnd), fun m hm => ?_⟩
  exact hv [m] (by rw [hc]; exact Part.mem_map _ hm)

/-! ## Encodings -/

theorem outVal_mod (m : ℕ) : outVal m % 128 = 2 ↔ m = 0 := by
  rw [outVal, enc_mod symΓ_lt, trList, trNat_eq]
  rcases m with _ | m
  · simp [topCode, symΓ]
  · have hb : (m + 1).bits ≠ [] := by
      intro h
      have := Nat.eq_of_testBit_eq (x := m + 1) (y := 0) fun i => by
        rw [Nat.testBit_eq_inth, h]; simp [List.getI]
      omega
    obtain ⟨b, l, hbl⟩ := List.exists_cons_of_ne_nil hb
    rw [hbl]
    cases b <;> simp [topCode, symΓ, bitΓ]

theorem trList_push (N : ℕ) (b : Bool) (hN : 1 ≤ N) :
    enc symΓ (trList [2 * N + b.toNat]) = enc symΓ (trList [N]) * 128 + symΓ (bitΓ b) % 128 := by
  rw [enc_cons symΓ_lt]
  simp only [trList, trNat_eq]
  cases b
  · simp [Nat.bit0_bits N (by omega), bitΓ]
  · simp [bitΓ]

theorem enc_num (p : Word) (b : Bool) :
    enc symΓ (trList [num (p ++ [b])]) = enc symΓ (trList [num p]) * 128 + symΓ (bitΓ b) % 128 := by
  rw [num_append, trList_push _ _ (one_le_num p)]

@[simp] theorem get_adv (c : Config) (r : ℕ) : c.adv.get r = c.get r := rfl
@[simp] theorem regs_adv (c : Config) : c.adv.regs = c.regs := rfl
@[simp] theorem input_adv (c : Config) : c.adv.input = c.input := rfl
@[simp] theorem pc_adv (c : Config) : c.adv.pc = c.pc + 1 := rfl
@[simp] theorem get_withPc (c : Config) (q r : ℕ) : ({ c with pc := q } : Config).get r = c.get r :=
  rfl

/-! ## Not halting -/

/-- The run from `c` never halts (it may diverge, read past the data, or fail). -/
def NoHalt (P : Program) (c : Config) : Prop := ∀ n, run P n c ≠ .halt

theorem NoHalt.of_reach {P : Program} {c c' : Config} (h : Reach P c c') (h' : NoHalt P c') :
    NoHalt P c := by
  obtain ⟨j, hj⟩ := h
  intro n hn
  by_cases hnj : n ≤ j
  · have := run_stopped (by simp) hn hnj
    rw [hj] at this; cases this
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hnj)
    rw [run_add, hj] at hn
    exact h' i hn

theorem Diverges.noHalt {P : Program} {c : Config} (h : Diverges P c) : NoHalt P c := h.not_halt

theorem noHalt_of_step {P : Program} {c : Config} (h : Chaitin.step P c = .fatal ∨ Chaitin.step P c = .eof) :
    NoHalt P c := by
  rcases h with h | h
  · exact never_halts_of_stop (by simp) (by simp) (show run P 1 c = .fatal by simp [run, h])
  · exact never_halts_of_stop (by simp) (by simp) (show run P 1 c = .eof by simp [run, h])

/-! ## The program -/

/-- The number of blocks of the compiled machine for `c`. -/
noncomputable def nblk (c : ToPartrec.Code) : ℕ :=
  (codeSupp c Cont'.halt).toList.length * statesΓ.length

/-- Fragment 0: `e := trList [num []]`, then the loop (fragment 1). -/
def aitStart : Frag := [.left 4 (.const 2), .left 4 (.const 4), .goto (.ext 1)]

/-- Copy `e` to `a` and start the machine for `c` laid out by `S`. -/
noncomputable def aitCall (S : Spec K' Γ' Λ' (Option Γ')) (c : ToPartrec.Code) : Frag :=
  [.set 0 (.reg 4), .goto (.ext (S.blk (trNormal c Cont'.halt) none))]

/-- Fragment 2, where the search halts: if it returned `0`, go to fragment 3; otherwise read a
bit into `f`, push it on `e`, and loop. -/
def aitTest : Frag :=
  [.eq 0 (.const 2) (.ext 3), .read 5, .eq 5 (.const 1) (.loc 5), .left 4 (.const 3),
   .goto (.ext 1), .left 4 (.const 4), .goto (.ext 1)]

/-- The search machine: blocks from fragment 4, halting to the test. -/
noncomputable def spec₁ (c₁ : ToPartrec.Code) : Spec K' Γ' Λ' (Option Γ') := specAt c₁ 4 2

/-- The output machine: blocks after the search's, halting to the final `%`. -/
noncomputable def spec₂ (c₁ c₂ : ToPartrec.Code) : Spec K' Γ' Λ' (Option Γ') :=
  specAt c₂ (4 + nblk c₁) (4 + nblk c₁ + nblk c₂)

noncomputable def aitFrags (c₁ c₂ : ToPartrec.Code) : List Frag :=
  [aitStart, aitCall (spec₁ c₁) c₁, aitTest, aitCall (spec₂ c₁ c₂) c₂] ++
    (spec₁ c₁).blocks tr ++ (spec₂ c₁ c₂).blocks tr

/-- The `U` program for search code `c₁` and output code `c₂`. -/
noncomputable def aitProg (c₁ c₂ : ToPartrec.Code) : Program := Asm.program 6 (aitFrags c₁ c₂)

section Prog

variable (c₁ c₂ : ToPartrec.Code)

theorem length_blocks_specAt (c : ToPartrec.Code) (b h : ℕ) :
    ((specAt c b h).blocks tr).length = nblk c :=
  (length_blocks (specAt c b h) tr).trans rfl

theorem length_aitFrags : (aitFrags c₁ c₂).length = 4 + nblk c₁ + nblk c₂ := by
  simp [aitFrags, spec₁, spec₂, length_blocks_specAt]; omega

theorem aitProg_WF : (aitProg c₁ c₂).WF = true := by
  have hlen := length_aitFrags c₁ c₂
  have hb₁ := (spec₁ c₁).blk_le (trNormal c₁ Cont'.halt) none
  have hb₂ := (spec₂ c₁ c₂).blk_le (trNormal c₂ Cont'.halt) none
  have hl₁ : (spec₁ c₁).base + (spec₁ c₁).labels.length * (spec₁ c₁).states.length =
      4 + nblk c₁ := rfl
  have hl₂ : (spec₂ c₁ c₂).base + (spec₂ c₁ c₂).labels.length * (spec₂ c₁ c₂).states.length =
      4 + nblk c₁ + nblk c₂ := rfl
  refine Asm.program_WF (by decide) _ (fun f hf => ?_) (by simp [aitFrags, aitStart, AInstr.isSet])
  simp only [aitFrags, List.cons_append, List.mem_cons, List.nil_append, List.mem_append] at hf
  rcases hf with rfl | rfl | rfl | rfl | hf | hf
  · simp [aitStart, Frag.ok, AInstr.okIn, Lbl.okIn, Operand.ok, hlen]; omega
  · simp [aitCall, Frag.ok, AInstr.okIn, Lbl.okIn, Operand.ok, hlen]; omega
  · simp [aitTest, Frag.ok, AInstr.okIn, Lbl.okIn, Operand.ok, hlen]; omega
  · simp [aitCall, Frag.ok, AInstr.okIn, Lbl.okIn, Operand.ok, hlen]; omega
  · exact (spec₁ c₁).blocks_ok tr (fun k => by cases k <;> simp [spec₁, specAt, regK]) symΓ_lt
      (by rw [hl₁, hlen]; omega) (by simp [spec₁, specAt, hlen]; omega) f hf
  · exact (spec₂ c₁ c₂).blocks_ok tr (fun k => by cases k <;> simp [spec₂, specAt, regK]) symΓ_lt
      (by rw [hl₂, hlen]) (by simp [spec₂, specAt, hlen]) f hf

theorem supports_specAt (c : ToPartrec.Code) (b h : ℕ) :
    ∀ l ∈ (specAt c b h).labels, TM2.SupportsStmt (specAt c b h).labels.toFinset (tr l) := by
  intro l hl
  simp only [specAt, Finset.toList_toFinset, Finset.mem_toList] at hl ⊢
  exact (tr_supports c Cont'.halt).2 l hl

theorem compiled₁ : (spec₁ c₁).Compiled tr (aitProg c₁ c₂) (addr (aitFrags c₁ c₂)) := by
  have h := (spec₁ c₁).compiled_program (specAt_valid c₁ _ _) tr 6
    [aitStart, aitCall (spec₁ c₁) c₁, aitTest, aitCall (spec₂ c₁ c₂) c₂]
    ((spec₂ c₁ c₂).blocks tr) rfl (supports_specAt c₁ _ _)
  simpa [aitProg, aitFrags] using h

theorem compiled₂ : (spec₂ c₁ c₂).Compiled tr (aitProg c₁ c₂) (addr (aitFrags c₁ c₂)) := by
  have h := (spec₂ c₁ c₂).compiled_program (specAt_valid c₂ _ _) tr 6
    ([aitStart, aitCall (spec₁ c₁) c₁, aitTest, aitCall (spec₂ c₁ c₂) c₂] ++ (spec₁ c₁).blocks tr)
    [] (by
      have := length_blocks_specAt c₁ 4 2
      simp only [spec₁] at this ⊢
      simp only [List.length_append, List.length_cons, List.length_nil, this]
      simp [spec₂, specAt])
    (supports_specAt c₂ _ _)
  simpa [aitProg, aitFrags] using h

theorem codeAt_ait (i : ℕ) (hi : i < 4) :
    CodeAt (aitProg c₁ c₂).body.toList (addr (aitFrags c₁ c₂)) (addr (aitFrags c₁ c₂) i)
      ([aitStart, aitCall (spec₁ c₁) c₁, aitTest, aitCall (spec₂ c₁ c₂) c₂][i]'(by simpa using hi)) := by
  have h := codeAt_program 6 (aitFrags c₁ c₂) i (by rw [length_aitFrags]; omega)
  have he : (aitFrags c₁ c₂)[i]'(by rw [length_aitFrags]; omega) =
      [aitStart, aitCall (spec₁ c₁) c₁, aitTest, aitCall (spec₂ c₁ c₂) c₂][i]'(by simpa using hi) := by
    simp only [aitFrags, List.append_assoc]
    rw [List.getElem_append_left]
  rw [he] at h
  exact h

end Prog

end Chaitin.Universal
