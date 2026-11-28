import Chaitin.Universal.Partrec
import Chaitin.Universal.Search
import Mathlib.Data.ENat.Lattice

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
  rotate_left 4
  · exact (spec₁ c₁).blocks_ok tr (fun k => by cases k <;> simp [spec₁, specAt, regK]) symΓ_lt
      (by rw [hl₁, hlen]; omega) (by simp [spec₁, specAt, hlen]; omega) f hf
  · exact (spec₂ c₁ c₂).blocks_ok tr (fun k => by cases k <;> simp [spec₂, specAt, regK]) symΓ_lt
      (by rw [hl₂, hlen]) (by simp [spec₂, specAt, hlen]) f hf
  all_goals (simp [aitStart, aitCall, aitTest, Frag.ok, AInstr.okIn, Lbl.okIn, Operand.ok, hlen]; omega)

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
  exact he ▸ h

end Prog

/-! ## Runs of the program -/

/-- Copy `e` to `a`, then jump to fragment `k`. -/
theorem call_step {P : Program} {A : ℕ → ℕ} {p k : ℕ}
    (hcode : CodeAt P.body.toList A p [.set 0 (.reg 4), .goto (.ext k)]) {u : Config}
    (hpc : u.pc = p) (hsz : 4 < u.regs.size) :
    ∃ u', Reach P u u' ∧ u'.pc = A k ∧ u'.get 0 = u.get 4 ∧ (∀ r, r ≠ 0 → u'.get r = u.get r) ∧
      u'.input = u.input ∧ u'.regs.size = u.regs.size := by
  have s0 := step_frag hcode (j := 0) rfl (c := u) (by simp [hpc])
  simp only [AInstr.resolve, exec, Config.val, Operand.eval] at s0
  set u1 := (u.put 0 (u.regs.getD 4 0)).adv
  have s1 := step_frag hcode (j := 1) rfl (c := u1) (by simp [u1, hpc])
  simp only [AInstr.resolve, Lbl.resolve, exec] at s1
  refine ⟨{ u1 with pc := A k }, Reach.step s0 (Reach.step s1 (Reach.refl _ _)), rfl, ?_, ?_, rfl,
    by simp [u1]⟩
  · simp only [get_withPc, u1, get_adv]
    exact get_put_self (by omega)
  · intro r hr
    simp only [get_withPc, u1, get_adv]
    exact get_put_ne (Ne.symm hr)

/-- At the loop (fragment 1), having read `p`, with `rest` still to read. -/
def AtLoop (A : ℕ → ℕ) (u : Config) (p rest : Word) : Prop :=
  u.pc = A 1 ∧ u.input = rest ∧ u.regs.size = 6 ∧ u.get 1 = 0 ∧ u.get 2 = 0 ∧ u.get 3 = 0 ∧
    u.get 4 = enc symΓ (trList [num p])

/-- At the test (fragment 2), after the search on `p` returned `m`. -/
def AtTest (A : ℕ → ℕ) (u : Config) (p rest : Word) (m : ℕ) : Prop :=
  u.pc = A 2 ∧ u.input = rest ∧ u.regs.size = 6 ∧ u.get 1 = 0 ∧ u.get 2 = 0 ∧ u.get 3 = 0 ∧
    u.get 4 = enc symΓ (trList [num p]) ∧ u.get 0 = outVal m

section Run

variable {c₁ c₂ : ToPartrec.Code}

theorem ait_start (x : Word) :
    ∃ u, Reach (aitProg c₁ c₂) ((aitProg c₁ c₂).start x) u ∧
      AtLoop (addr (aitFrags c₁ c₂)) u [] x := by
  set P := aitProg c₁ c₂
  have hcode : CodeAt P.body.toList (addr (aitFrags c₁ c₂)) (addr (aitFrags c₁ c₂) 0) aitStart :=
    codeAt_ait c₁ c₂ 0 (by omega)
  have hA0 : addr (aitFrags c₁ c₂) 0 = 0 := by simp [addr, offset]
  have hinit : P.init = Array.replicate 6 0 := rfl
  have hz : ∀ r, (P.start x).get r = 0 := by
    intro r
    simp [Program.start, Config.get, hinit, Array.getElem?_replicate]
    split <;> rfl
  have hsz : (P.start x).regs.size = 6 := by simp [Program.start, hinit]
  have s0 := step_frag hcode (j := 0) rfl (c := P.start x) (by simp [Program.start, hA0])
  simp only [AInstr.resolve, exec, Config.val, Operand.eval] at s0
  set u1 := ((P.start x).put 4 ((P.start x).get 4 * 128 + 2 % 128)).adv
  have s1 := step_frag hcode (j := 1) rfl (c := u1) (by simp [u1, Program.start, hA0])
  simp only [AInstr.resolve, exec, Config.val, Operand.eval] at s1
  set u2 := (u1.put 4 (u1.get 4 * 128 + 4 % 128)).adv
  have s2 := step_frag hcode (j := 2) rfl (c := u2) (by simp [u2, u1, Program.start, hA0])
  simp only [AInstr.resolve, Lbl.resolve, exec] at s2
  have h1sz : u1.regs.size = 6 := by simp [u1, hsz]
  have h14 : u1.get 4 = 2 := by
    simp only [u1, get_adv]; rw [get_put_self (by omega), hz]
  have h1r : ∀ r, r ≠ 4 → u1.get r = 0 := by
    intro r hr; simp only [u1, get_adv]; rw [get_put_ne (Ne.symm hr), hz]
  have h2r : ∀ r, r ≠ 4 → u2.get r = 0 := by
    intro r hr; simp only [u2, get_adv]; rw [get_put_ne (Ne.symm hr), h1r r hr]
  refine ⟨{ u2 with pc := addr (aitFrags c₁ c₂) 1 },
    Reach.step s0 (Reach.step s1 (Reach.step s2 (Reach.refl _ _))), rfl, by simp [u2, u1, P]; rfl,
    by simp [u2, h1sz], by simpa using h2r 1 (by decide), by simpa using h2r 2 (by decide),
    by simpa using h2r 3 (by decide), ?_⟩
  simp only [get_withPc, u2, get_adv]
  rw [get_put_self (by omega), h14]
  decide

variable {s : ℕ →. ℕ} {C : Word →. ℕ}

/-- The search on `p`: it diverges when `s (num p)` is undefined, and otherwise reaches the test
with its result. -/
theorem loop_search (h₁ : ∀ n, c₁.eval [n] = pure <$> s n) {u : Config} {p rest : Word}
    (hu : AtLoop (addr (aitFrags c₁ c₂)) u p rest) :
    (¬ (s (num p)).Dom → NoHalt (aitProg c₁ c₂) u) ∧
    ∀ m ∈ s (num p), ∃ u', Reach (aitProg c₁ c₂) u u' ∧
      AtTest (addr (aitFrags c₁ c₂)) u' p rest m := by
  obtain ⟨hpc, hin, hsz, h1, h2, h3, h4⟩ := hu
  obtain ⟨u1, r1, pc1, g0, gr, in1, sz1⟩ :=
    call_step (codeAt_ait c₁ c₂ 1 (by omega)) hpc (by omega)
  obtain ⟨hd, hv⟩ := machine_run' h₁ (base := 4) (onHalt := 2) (compiled₁ c₁ c₂) (u := u1)
    (n := num p) pc1 (by omega) (by rw [g0, h4]) (by rw [gr 1 (by decide), h1])
    (by rw [gr 2 (by decide), h2]) (by rw [gr 3 (by decide), h3])
  refine ⟨fun hnd => NoHalt.of_reach r1 (Diverges.noHalt (hd hnd)), fun m hm => ?_⟩
  obtain ⟨u2, r2, pc2, g0', g1', g2', g3', in2, sz2, gr'⟩ := hv m hm
  exact ⟨u2, r1.trans r2, pc2, by rw [in2, in1, hin], by rw [sz2, sz1, hsz], g1', g2', g3',
    by rw [gr' 4 le_rfl, gr 4 (by decide), h4], g0'⟩

/-- The search returned `0`: run the machine for `C ∘ pre` on `num p`. -/
theorem test_zero (h₂ : ∀ n, c₂.eval [n] = pure <$> C (pre n)) {u : Config} {p rest : Word}
    (hu : AtTest (addr (aitFrags c₁ c₂)) u p rest 0) :
    (¬ (C p).Dom → NoHalt (aitProg c₁ c₂) u) ∧
    ∀ v ∈ C p, ∃ u', Reach (aitProg c₁ c₂) u u' ∧
      u'.pc = addr (aitFrags c₁ c₂) (aitFrags c₁ c₂).length ∧ u'.input = rest ∧
      u'.get 0 = outVal v := by
  obtain ⟨hpc, hin, hsz, h1, h2, h3, h4, h0⟩ := hu
  have hcode : CodeAt (aitProg c₁ c₂).body.toList (addr (aitFrags c₁ c₂))
      (addr (aitFrags c₁ c₂) 2) aitTest := codeAt_ait c₁ c₂ 2 (by omega)
  have s0 := step_frag hcode (j := 0) rfl (c := u) (by simp [hpc])
  simp only [AInstr.resolve, Lbl.resolve, exec, Config.val, Operand.eval] at s0
  rw [h0, (outVal_mod 0).2 rfl] at s0
  simp only [Nat.reduceMod, ↓reduceIte] at s0
  obtain ⟨u1, r1, pc1, g0, gr, in1, sz1⟩ :=
    call_step (u := { u with pc := addr (aitFrags c₁ c₂) 3 }) (codeAt_ait c₁ c₂ 3 (by omega)) rfl
      (by simp; omega)
  simp only [get_withPc] at g0 gr
  obtain ⟨hd, hv⟩ := machine_run' h₂ (base := 4 + nblk c₁) (onHalt := 4 + nblk c₁ + nblk c₂)
    (compiled₂ c₁ c₂) (u := u1) (n := num p) pc1 (by simp at sz1; omega) (by rw [g0, h4])
    (by rw [gr 1 (by decide), h1]) (by rw [gr 2 (by decide), h2]) (by rw [gr 3 (by decide), h3])
  rw [pre_num] at hd hv
  have r0 : Reach (aitProg c₁ c₂) u u1 := Reach.step s0 r1
  refine ⟨fun hnd => NoHalt.of_reach r0 (Diverges.noHalt (hd hnd)), fun v hv' => ?_⟩
  obtain ⟨u2, r2, pc2, g0', -, -, -, in2, -, -⟩ := hv v hv'
  exact ⟨u2, r0.trans r2, by rw [pc2, length_aitFrags], by rw [in2, in1]; exact hin, g0'⟩

/-- The search returned `m ≠ 0`: read one more bit. -/
theorem test_more {u : Config} {p rest : Word} {m : ℕ} (hm : m ≠ 0)
    (hu : AtTest (addr (aitFrags c₁ c₂)) u p rest m) :
    (rest = [] → NoHalt (aitProg c₁ c₂) u) ∧
    ∀ b rest', rest = b :: rest' → ∃ u', Reach (aitProg c₁ c₂) u u' ∧
      AtLoop (addr (aitFrags c₁ c₂)) u' (p ++ [b]) rest' := by
  obtain ⟨hpc, hin, hsz, h1, h2, h3, h4, h0⟩ := hu
  set A := addr (aitFrags c₁ c₂)
  have hcode : CodeAt (aitProg c₁ c₂).body.toList A (A 2) aitTest := codeAt_ait c₁ c₂ 2 (by omega)
  have s0 := step_frag hcode (j := 0) rfl (c := u) (by simp [hpc])
  simp only [AInstr.resolve, Lbl.resolve, exec, Config.val, Operand.eval] at s0
  have hne : ¬ u.get 0 % 128 = 2 % 128 := by rw [h0]; exact fun h => hm ((outVal_mod m).1 h)
  simp only [hne, ↓reduceIte] at s0
  have s1 := step_frag hcode (j := 1) rfl (c := u.adv) (by simp [hpc])
  simp only [AInstr.resolve, exec, input_adv, hin] at s1
  refine ⟨fun hr => ?_, fun b rest' hr => ?_⟩
  · subst hr
    exact NoHalt.of_reach (Reach.step s0 (Reach.refl _ _)) (noHalt_of_step (Or.inr s1))
  subst hr
  simp only at s1
  set u2 : Config := { (u.adv.put 5 (if b = true then 1 else 0)).adv with input := rest' }
  have g5 : u2.get 5 = if b = true then 1 else 0 := by
    simp only [u2, Config.get]
    exact get_put_self (by simp; omega)
  have gr : ∀ r, r ≠ 5 → u2.get r = u.get r := by
    intro r hr
    simp only [u2, Config.get]
    exact get_put_ne (Ne.symm hr)
  have sz2 : u2.regs.size = 6 := by simp [u2, hsz]
  have s2 := step_frag hcode (j := 2) rfl (c := u2) (by simp [u2, hpc])
  simp only [AInstr.resolve, Lbl.resolve, exec, Config.val, Operand.eval, g5] at s2
  have fin : ∀ (u3 : Config) (j : ℕ), Chaitin.step (aitProg c₁ c₂) u2 = .next u3 →
      u3.pc = A 2 + j → u3.regs = u2.regs → u3.input = rest' →
      aitTest[j]? = some (.left 4 (.const (symΓ (bitΓ b)))) →
      aitTest[j + 1]? = some (.goto (.ext 1)) →
      ∃ u', Reach (aitProg c₁ c₂) u u' ∧ AtLoop A u' (p ++ [b]) rest' := by
    intro u3 j s2' pc3 rg3 in3 hj hj1
    have s3 := step_frag hcode hj (c := u3) pc3
    simp only [AInstr.resolve, exec, Config.val, Operand.eval] at s3
    set u4 := (u3.put 4 (u3.get 4 * 128 + symΓ (bitΓ b) % 128)).adv
    have s4 := step_frag hcode hj1 (c := u4) (by simp [u4, pc3]; omega)
    simp only [AInstr.resolve, Lbl.resolve, exec] at s4
    have g3 : ∀ r, u3.get r = u2.get r := fun r => by simp [Config.get, rg3]
    have sz3 : u3.regs.size = 6 := by rw [rg3, sz2]
    refine ⟨{ u4 with pc := A 1 }, Reach.step s0 (Reach.step s1 (Reach.step s2'
      (Reach.step s3 (Reach.step s4 (Reach.refl _ _))))), rfl, by simp [u4, in3],
      by simp [u4, sz3], ?_, ?_, ?_, ?_⟩
    · simp only [get_withPc, u4, get_adv]
      rw [get_put_ne (by decide), g3, gr 1 (by decide), h1]
    · simp only [get_withPc, u4, get_adv]
      rw [get_put_ne (by decide), g3, gr 2 (by decide), h2]
    · simp only [get_withPc, u4, get_adv]
      rw [get_put_ne (by decide), g3, gr 3 (by decide), h3]
    · simp only [get_withPc, u4, get_adv]
      rw [get_put_self (by omega), g3, gr 4 (by decide), h4, enc_num]
  cases b with
  | true =>
    simp only [↓reduceIte, Nat.one_mod] at s2
    exact fin _ 5 s2 rfl rfl rfl rfl rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mod, Nat.one_mod, Nat.zero_ne_one] at s2
    exact fin _ 3 s2 (by simp [u2, hpc]) rfl rfl rfl rfl

/-- The final `%`: it halts exactly when all the data has been read. -/
theorem final_step {u : Config} (hpc : u.pc = addr (aitFrags c₁ c₂) (aitFrags c₁ c₂).length) :
    Chaitin.step (aitProg c₁ c₂) u = if u.input = [] then .halt else .fatal := by
  have hh := Asm.program_halt 6 (aitFrags c₁ c₂)
  simp only [Chaitin.step, hpc, aitProg, hh, exec]

/-- From the loop, having read `p` with `rest` to come: if `C (p ++ rest)` is defined, `U`
reads exactly `rest` and halts with its value in `a`; if not, `U` never halts. -/
theorem from_loop (h₁ : ∀ n, c₁.eval [n] = pure <$> s n)
    (h₂ : ∀ n, c₂.eval [n] = pure <$> C (pre n)) (hpf : PrefixFree fun x => (C x).Dom)
    (hs : ∀ N, (s N).Dom ↔ ∃ u, (C (pre N ++ u)).Dom)
    (hs0 : ∀ N m, m ∈ s N → (m = 0 ↔ (C (pre N)).Dom)) :
    ∀ rest p u, AtLoop (addr (aitFrags c₁ c₂)) u p rest →
      (∀ v ∈ C (p ++ rest), ∃ u', Reach (aitProg c₁ c₂) u u' ∧
        Chaitin.step (aitProg c₁ c₂) u' = .halt ∧ u'.get 0 = outVal v) ∧
      (¬ (C (p ++ rest)).Dom → NoHalt (aitProg c₁ c₂) u) := by
  intro rest
  induction rest with
  | nil =>
    intro p u hu
    simp only [List.append_nil]
    obtain ⟨hsd, hsv⟩ := loop_search (c₂ := c₂) h₁ hu
    refine ⟨fun v hv => ?_, fun hnd => ?_⟩
    · have hd : (s (num p)).Dom := (hs _).2 ⟨[], by rw [pre_num]; simpa using Part.dom_iff_mem.2 ⟨v, hv⟩⟩
      obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 hd
      obtain ⟨u1, r1, hu1⟩ := hsv m hm
      have hm0 : m = 0 := (hs0 _ m hm).2 (by rw [pre_num]; exact Part.dom_iff_mem.2 ⟨v, hv⟩)
      subst hm0
      obtain ⟨u2, r2, pc2, in2, g2⟩ := (test_zero h₂ hu1).2 v hv
      exact ⟨u2, r1.trans r2, by rw [final_step pc2, in2]; rfl, g2⟩
    · by_cases hd : (s (num p)).Dom
      · obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 hd
        obtain ⟨u1, r1, hu1⟩ := hsv m hm
        have hm0 : m ≠ 0 := fun h => hnd (by rw [← pre_num p]; exact (hs0 _ m hm).1 h)
        exact NoHalt.of_reach r1 ((test_more hm0 hu1).1 rfl)
      · exact hsd hd
  | cons b rest ih =>
    intro p u hu
    obtain ⟨hsd, hsv⟩ := loop_search (c₂ := c₂) h₁ hu
    refine ⟨fun v hv => ?_, fun hnd => ?_⟩
    · have hd : (s (num p)).Dom :=
        (hs _).2 ⟨b :: rest, by rw [pre_num]; exact Part.dom_iff_mem.2 ⟨v, hv⟩⟩
      obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 hd
      obtain ⟨u1, r1, hu1⟩ := hsv m hm
      have hm0 : m ≠ 0 := by
        intro h
        have hpd := (hs0 _ m hm).1 h
        rw [pre_num] at hpd
        exact List.cons_ne_nil b rest (hpf p _ hpd (Part.dom_iff_mem.2 ⟨v, hv⟩))
      obtain ⟨u2, r2, hu2⟩ := (test_more hm0 hu1).2 b rest rfl
      obtain ⟨u3, r3, h3, g3⟩ := (ih (p ++ [b]) u2 hu2).1 v (by simpa using hv)
      exact ⟨u3, r1.trans (r2.trans r3), h3, g3⟩
    · by_cases hd : (s (num p)).Dom
      · obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 hd
        obtain ⟨u1, r1, hu1⟩ := hsv m hm
        refine NoHalt.of_reach r1 ?_
        by_cases hm0 : m = 0
        · subst hm0
          have hpd := (hs0 _ 0 hm).1 rfl
          rw [pre_num] at hpd
          obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 hpd
          obtain ⟨u2, r2, pc2, in2, -⟩ := (test_zero h₂ hu1).2 v hv
          refine NoHalt.of_reach r2 (noHalt_of_step (Or.inl ?_))
          rw [final_step pc2, in2]; rfl
        · obtain ⟨u2, r2, hu2⟩ := (test_more hm0 hu1).2 b rest rfl
          exact NoHalt.of_reach r2 ((ih (p ++ [b]) u2 hu2).2 (by simpa using hnd))
      · exact hsd hd

end Run

/-- The program for search code `c₁` and output code `c₂`, on data `x`. -/
theorem aitProg_spec {c₁ c₂ : ToPartrec.Code} {s : ℕ →. ℕ} {C : Word →. ℕ}
    (h₁ : ∀ n, c₁.eval [n] = pure <$> s n) (h₂ : ∀ n, c₂.eval [n] = pure <$> C (pre n))
    (hpf : PrefixFree fun x => (C x).Dom) (hs : ∀ N, (s N).Dom ↔ ∃ u, (C (pre N ++ u)).Dom)
    (hs0 : ∀ N m, m ∈ s N → (m = 0 ↔ (C (pre N)).Dom)) (x : Word) :
    (Halts ((aitProg c₁ c₂).render.toBits ++ x) ↔ (C x).Dom) ∧
      ∀ v ∈ C x, HaltsWith ((aitProg c₁ c₂).render.toBits ++ x) (outVal v) := by
  have hdec := decode_render _ (aitProg_WF c₁ c₂) x
  obtain ⟨u, ⟨j, hj⟩, hu⟩ := ait_start (c₁ := c₁) (c₂ := c₂) x
  obtain ⟨hv, hnd⟩ := from_loop h₁ h₂ hpf hs hs0 x [] u hu
  simp only [List.nil_append] at hv hnd
  have hout : ∀ v ∈ C x, HaltsWith ((aitProg c₁ c₂).render.toBits ++ x) (outVal v) := by
    intro v hvx
    obtain ⟨u', ⟨k, hk⟩, hs', hg⟩ := hv v hvx
    exact ⟨_, _, hdec, j + k, u', by rw [run_add, hj]; exact hk, hs', hg⟩
  refine ⟨⟨fun hh => ?_, fun hd => ?_⟩, hout⟩
  · by_contra hnd'
    obtain ⟨P, d, hd, k, hk⟩ := hh
    rw [hdec] at hd
    cases hd
    exact NoHalt.of_reach ⟨j, hj⟩ (hnd hnd') k hk
  · obtain ⟨v, hvx⟩ := Part.dom_iff_mem.1 hd
    obtain ⟨P, d, hd', k, u', hk, hs', _⟩ := hout v hvx
    exact ⟨P, d, hd', k + 1, by rw [run_add, hk]; simp [run, hs']⟩

/-! ## Universality -/

/-- **`U` is universal for prefix-free machines.** For every partial computable `C` with a
prefix-free domain there is a program text `σ` such that `U` halts on `σ` followed by `x`
exactly when `C x` is defined, and then register `a` holds `outVal (C x)`. -/
theorem U_ait_universal (C : Word →. ℕ) (hC : Partrec C) (hpf : PrefixFree fun x => (C x).Dom) :
    ∃ σ : Text, ∀ x : Word,
      (Halts (σ.toBits ++ x) ↔ (C x).Dom) ∧ ∀ m ∈ C x, HaltsWith (σ.toBits ++ x) (outVal m) := by
  obtain ⟨s, hsp, hs, hs0⟩ := exists_domSearch hC hpf
  have hg : Partrec fun N => C (pre N) := hC.comp pre_computable
  obtain ⟨c₁, hc₁⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 hsp)
  obtain ⟨c₂, hc₂⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 hg)
  refine ⟨(aitProg c₁ c₂).render, aitProg_spec (fun n => ?_) (fun n => ?_) hpf hs hs0⟩
  · exact hc₁ ⟨[n], rfl⟩
  · exact hc₂ ⟨[n], rfl⟩

/-- Milestone 2 as an equation of partial functions. -/
theorem U_ait_computes (C : Word →. ℕ) (hC : Partrec C) (hpf : PrefixFree fun x => (C x).Dom) :
    ∃ σ : Text, ∀ x : Word, Uf (σ.toBits ++ x) = C x := by
  obtain ⟨σ, hσ⟩ := U_ait_universal C hC hpf
  exact ⟨σ, fun x => Uf_eq_of (hσ x).1 (hσ x).2⟩

/-! ## Turing universality

A partial computable `g : ℕ →. ℕ` read from the data `encIn n` is a partial computable
function with a prefix-free domain, so `U_ait_universal` gives a program for it. -/

/-- The words `encIn n` are `pairs` of the digits of `n`. -/
def pairs (L : Word) : Word := L.flatMap (fun b => [true, b]) ++ [false]

theorem pairs_append_inj : ∀ {L L' u u' : Word}, pairs L ++ u = pairs L' ++ u' → L = L' ∧ u = u'
  | [], [], _, _, h => by simpa [pairs] using h
  | [], _ :: _, _, _, h => by simp [pairs] at h
  | _ :: _, [], _, _, h => by simp [pairs] at h
  | b :: L, b' :: L', u, u', h => by
    simp only [pairs, List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
      List.cons.injEq, true_and] at h
    obtain ⟨rfl, h⟩ := h
    have := pairs_append_inj (L := L) (L' := L') (u := u) (u' := u') (by simpa [pairs] using h)
    exact ⟨by rw [this.1], this.2⟩

theorem encIn_eq (n : ℕ) : encIn n = pairs (Nat.bits n).reverse := by simp [encIn, pairs]

theorem bits_reverse_pre : ∀ N, 1 ≤ N → (Nat.bits N).reverse = true :: pre N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    rcases Nat.lt_or_ge 1 N with h1 | h1
    · have hd : 1 ≤ N.div2 := by rw [Nat.div2_val]; omega
      have hb : N.bits = N.bodd :: N.div2.bits := by
        conv_lhs => rw [← Nat.bit_bodd_div2 N]
        exact Nat.bits_append_bit _ _ (by omega)
      rw [pre, hb, List.reverse_cons, ih _ (by rw [Nat.div2_val]; omega) hd]
      simp [show ¬ N ≤ 1 by omega]
    · obtain rfl : N = 1 := by omega
      simp [pre]

theorem encIn_computable : Computable encIn := by
  have hb : Computable fun n : ℕ => (Nat.bits n).reverse := by
    have : (fun n : ℕ => (Nat.bits n).reverse) = fun n => bif n == 0 then [] else true :: pre n := by
      funext n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rfl
      · simp [bits_reverse_pre n hn, Nat.ne_of_gt hn]
    rw [this]
    exact Computable.cond (Primrec.beq.comp Primrec.id (Primrec.const 0)).to_comp
      (Computable.const []) (Computable.list_cons.comp (Computable.const true) pre_computable)
  have hp : Primrec pairs :=
    Primrec.list_append.comp (Primrec.list_flatMap Primrec.id
      (Primrec.list_cons.comp (Primrec.const true)
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to₂)
      (Primrec.const [false])
  simpa [Function.comp_def, ← encIn_eq] using hp.to_comp.comp hb

theorem encIn_injective : Function.Injective encIn := by
  intro n m h
  rw [encIn_eq, encIn_eq] at h
  have h' := List.reverse_injective (pairs_append_inj (u := []) (u' := []) (by simpa using h)).1
  exact Nat.eq_of_testBit_eq fun i => by rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth, h']

/-- `g` read from the data `encIn n`; undefined on other words. -/
noncomputable def onEncIn (g : ℕ →. ℕ) (x : Word) : Part ℕ :=
  (Nat.rfind fun n => Part.some (decide (encIn n = x))).bind g

theorem onEncIn_encIn (g : ℕ →. ℕ) (n : ℕ) : onEncIn g (encIn n) = g n := by
  have : Nat.rfind (fun k => Part.some (decide (encIn k = encIn n))) = Part.some n := by
    refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨by simp, fun {k} hk => ?_⟩)
    simpa using fun h => (Nat.ne_of_lt hk) (encIn_injective h)
  rw [onEncIn, this]
  exact Part.bind_some _ _

theorem onEncIn_dom {g : ℕ →. ℕ} {x : Word} (h : (onEncIn g x).Dom) : ∃ n, x = encIn n := by
  obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 h
  obtain ⟨n, hn, -⟩ := Part.mem_bind_iff.1 hm
  exact ⟨n, (by simpa using (Nat.mem_rfind.1 hn).1 : encIn n = x).symm⟩

theorem onEncIn_partrec {g : ℕ →. ℕ} (hg : Partrec g) : Partrec (onEncIn g) := by
  have hp : Computable₂ fun (x : Word) (n : ℕ) => decide (encIn n = x) :=
    (Primrec.eq.decide.to_comp.comp (encIn_computable.comp Computable.snd) Computable.fst).to₂
  exact (Partrec.rfind hp.partrec₂).bind (hg.comp Computable.snd).to₂

theorem onEncIn_prefixFree (g : ℕ →. ℕ) : PrefixFree fun x => (onEncIn g x).Dom := by
  intro u v hu huv
  obtain ⟨n, rfl⟩ := onEncIn_dom hu
  obtain ⟨m, hm⟩ := onEncIn_dom huv
  rw [encIn_eq, encIn_eq] at hm
  exact (pairs_append_inj (hm.trans (List.append_nil _).symm)).2

/-- **`U` is Turing universal.** Every partial computable `g : ℕ →. ℕ` has a program text `t`
such that `U` halts on `t` followed by the data `encIn n` exactly when `g n` is defined, and
then register `a` holds `outVal (g n)`. -/
theorem U_turing_universal (g : ℕ →. ℕ) (hg : Partrec g) :
    ∃ t : Text, ∀ n : ℕ,
      (Halts (t.toBits ++ encIn n) ↔ (g n).Dom) ∧
      ∀ m ∈ g n, HaltsWith (t.toBits ++ encIn n) (outVal m) := by
  obtain ⟨σ, hσ⟩ := U_ait_universal _ (onEncIn_partrec hg) (onEncIn_prefixFree g)
  exact ⟨σ, fun n => by simpa [onEncIn_encIn] using hσ (encIn n)⟩

/-- Milestone 1 as an equation of partial functions. -/
theorem U_computes (g : ℕ →. ℕ) (hg : Partrec g) :
    ∃ t : Text, ∀ n : ℕ, Uf (t.toBits ++ encIn n) = g n := by
  obtain ⟨σ, hσ⟩ := U_ait_computes _ (onEncIn_partrec hg) (onEncIn_prefixFree g)
  exact ⟨σ, fun n => by rw [hσ, onEncIn_encIn]⟩

/-! ## Complexity -/

/-- The prefix complexity of `y` for the machine `V`: the length of a shortest `w` with
`V w = y`, and `⊤` when there is none. -/
noncomputable def K (V : Word →. ℕ) (y : ℕ) : ℕ∞ := ⨅ (w : Word) (_ : y ∈ V w), (w.length : ℕ∞)

/-- **Invariance.** For every partial computable `C` with a prefix-free domain, there is a
program text `σ` with `K_U(y) ≤ K_C(y) + 7·|σ|` for every `y`. -/
theorem K_invariance (C : Word →. ℕ) (hC : Partrec C) (hpf : PrefixFree fun x => (C x).Dom) :
    ∃ σ : Text, ∀ y, K Uf y ≤ K C y + 7 * σ.length := by
  obtain ⟨σ, hσ⟩ := U_ait_computes C hC hpf
  refine ⟨σ, fun y => ?_⟩
  rw [K, ENat.iInf₂_add]
  refine le_iInf₂ fun w hw => ?_
  refine (iInf₂_le (σ.toBits ++ w) (by rw [hσ]; exact hw)).trans ?_
  simp [length_toBits, add_comm]

end Chaitin.Universal
