import Chaitin.Computability.Machine
import Chaitin.Computability.Complexity
import Chaitin.Computability.Search
import Chaitin.U2.Universal.Partrec

/-!
# U2 is universal for prefix-free machines

For every partial computable `C : Word →. ℕ` with a prefix-free domain there is a U2 text `σ`
such that U2, on `σ` followed by any data `x`, halts exactly when `C x` is defined, and then
register `a` holds `outVal (C x)` (`U2_ait_universal`). So `K_{U2}(y) ≤ K_C(y) + 4·|σ|`
(`K_invariance`). The output convention is the one of `Chaitin.Compile.PartrecTM2`: `Uf`
reads register `a` with `outDec`.

The program keeps the prefix `p` read so far in register `e`, as the stack `trList [num p]`,
and loops:

1. copy `e` to `a` and run the compiled domain search on `num p` (`exists_domSearch`); it stops
   at the test piece, with `outVal m` in `a`;
2. if `m = 0` (that is, `a = 2`), `p` is in the domain of `C`: copy `e` to `a` and run the
   compiled machine for `C ∘ pre` on `num p`, which stops at the final `%`;
3. otherwise read one bit `b` into `f` with `!f`, push it on `e` (giving `num (p ++ [b])`) and
   loop.

| piece | code | role |
|---|---|---|
| 0 | `&e,260`, jump to piece 1 | `e := trList [num []]` |
| 1 | `&a,e`, jump to the search | loop head |
| 2 | `&M,⟨3⟩ =a,2,M !f &M,⟨+15⟩ =f,1,M`, then push `0` or `1` on `e` and jump to piece 1 | test |
| 3 | `&a,e`, jump to the output machine | `p` is in the domain |
| 4… | the search's blocks, stopping at piece 2 | |
| … | the output machine's blocks, stopping at the final `%` | |

Registers `a b c d` are the machines' stacks, `e` the prefix, `f` the bit read, and the
scratch registers of the compiled code start at `M = g`. Prefix-freeness is used twice: the
search on a proper prefix of a word in the domain never answers `0`, and when it answers `0` on
`p`, unread data makes the final `%` fail.
-/

namespace Chaitin.U2.Universal

open Turing PartrecToTM2 Chaitin.U2 Chaitin.Universal Chaitin.Universal.TM2C
  Chaitin.U2.Universal.TM2C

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

/-- U2's halting behaviour. -/
def haltSpec : HaltSpec := ⟨Halts, HaltsWith, fun _ => halts_iff_haltsWith, HaltsWith.unique⟩

/-- U2 as a partial function: defined exactly when `w` halts, with value `outDec` of register
`a` at the halt. -/
noncomputable def Uf : Word →. ℕ := haltSpec.fn outDec

theorem mem_Uf {w : Word} {m : ℕ} : m ∈ Uf w ↔ ∃ y, HaltsWith w y ∧ outDec y = m :=
  HaltSpec.mem_fn

theorem Uf_eq_of {w : Word} {f : Part ℕ} (h1 : Halts w ↔ f.Dom)
    (h2 : ∀ m ∈ f, HaltsWith w (outVal m)) : Uf w = f :=
  HaltSpec.fn_eq_of outDec_outVal h1 h2

/-! ## The program -/

/-- Register `e`: the prefix read so far. -/
abbrev regE : ℕ := 4

/-- Register `f`: the bit just read. -/
abbrev regF : ℕ := 5

/-- The first scratch register of the compiled code, `M = g`. -/
abbrev regM : ℕ := 6

/-- The number of registers: the scratch registers `M` to `M + 4` are the last ones. -/
abbrev aitRegs : ℕ := regM + 5

/-- Piece 0: `e := trList [num []]`, then the loop (piece 1). -/
def aitStart : Piece := fun A _ => [.set regE (.const 260)] ++ jmpTo regM (A 1)

/-- Copy `e` to `a` and jump to piece `k`, the first block of a machine. -/
def aitCall (k : ℕ) : Piece := fun A _ => [.set 0 (.reg regE)] ++ jmpTo regM (A k)

/-- Push the digit `s` on `e` and jump to the loop. -/
def pushBit (s : ℕ) (A : ℕ → ℕ) : List Instr :=
  dbl7 regE ++ ([.add regE (.const s)] ++ jmpTo regM (A 1))

/-- Piece 2, where the search stops: if it returned `0`, go to piece 3; otherwise read a bit
into `f`, push it on `e`, and loop. -/
def aitTest : Piece := fun A p =>
  [.set regM (.const (A 3)), .eq 0 (.const 2) regM, .read regF, .set regM (.const (p + 15)),
    .eq regF (.const 1) regM] ++ (pushBit 3 A ++ pushBit 4 A)

/-- The search machine: blocks from piece 4, stopping at the test. -/
noncomputable def spec₁ (c₁ : ToPartrec.Code) : Spec K' Γ' Λ' (Option Γ') := specAt c₁ 4 2

/-- The output machine: blocks after the search's, stopping at the final `%`. -/
noncomputable def spec₂ (c₁ c₂ : ToPartrec.Code) : Spec K' Γ' Λ' (Option Γ') :=
  specAt c₂ (4 + nblk c₁) (4 + nblk c₁ + nblk c₂)

/-- The loop: pieces 0–3, then the blocks of the two machines. -/
noncomputable def aitPieces (c₁ c₂ : ToPartrec.Code) : List Piece :=
  [aitStart, aitCall ((spec₁ c₁).blk (trNormal c₁ Cont'.halt) none), aitTest,
    aitCall ((spec₂ c₁ c₂).blk (trNormal c₂ Cont'.halt) none)] ++
    blocks (spec₁ c₁) regM tr ++ blocks (spec₂ c₁ c₂) regM tr

/-- The U2 program for search code `c₁` and output code `c₂`, with `aitRegs` registers. -/
noncomputable def aitProg (c₁ c₂ : ToPartrec.Code) : Program := layout aitRegs (aitPieces c₁ c₂)

section Prog

variable (c₁ c₂ : ToPartrec.Code)

theorem length_aitPieces : (aitPieces c₁ c₂).length = 4 + nblk c₁ + nblk c₂ := by
  simp only [aitPieces, blocks, List.length_append, length_blocksOf_specAt, spec₁, spec₂]
  rfl

theorem lenOK_head : LenOK [aitStart, aitCall ((spec₁ c₁).blk (trNormal c₁ Cont'.halt) none),
    aitTest, aitCall ((spec₂ c₁ c₂).blk (trNormal c₂ Cont'.halt) none)] := by
  intro f hf A p
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> rfl

theorem lenOK_ait : LenOK (aitPieces c₁ c₂) :=
  ((lenOK_head c₁ c₂).append (lenOK_blocks _ _ _)).append (lenOK_blocks _ _ _)

theorem aitProg_WF : (aitProg c₁ c₂).WF = true := by
  refine layout_WF 11 fun f hf A p => ?_
  simp only [aitPieces, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hf
  have hreg : ∀ k, regK k < 11 := fun k => by cases k <;> decide
  rcases hf with ((rfl | rfl | rfl | rfl) | hf) | hf
  · exact List.all_eq_true.1 (by simp [aitStart, jmpTo, Instr.ok, Arg.ok, regE, regM])
  · exact List.all_eq_true.1 (by simp [aitCall, jmpTo, Instr.ok, Arg.ok, regE, regM])
  · exact List.all_eq_true.1 (by simp [aitTest, pushBit, dbl7, jmpTo, Instr.ok, Arg.ok, regE, regF, regM])
  · exact List.all_eq_true.1 (by simp [aitCall, jmpTo, Instr.ok, Arg.ok, regE, regM])
  · exact blocks_ok _ tr hreg (by decide) f hf A p
  · exact blocks_ok _ tr hreg (by decide) f hf A p

theorem compiled₁ : Compiled (spec₁ c₁) 6 tr (aitProg c₁ c₂) (addrs 11 (aitPieces c₁ c₂)) :=
  compiled_layout (specAt_valid c₁ _ _) 11 _ _ rfl (supports_specAt c₁ _ _) (lenOK_ait c₁ c₂)

theorem compiled₂ : Compiled (spec₂ c₁ c₂) 6 tr (aitProg c₁ c₂) (addrs 11 (aitPieces c₁ c₂)) := by
  have h := compiled_layout (S := spec₂ c₁ c₂) (M := 6) (TM := tr) (specAt_valid c₂ _ _) 11
    ([aitStart, aitCall ((spec₁ c₁).blk (trNormal c₁ Cont'.halt) none), aitTest,
      aitCall ((spec₂ c₁ c₂).blk (trNormal c₂ Cont'.halt) none)] ++ blocks (spec₁ c₁) 6 tr) []
    (by simp only [List.length_append, blocks, length_blocksOf_specAt, spec₁]; rfl)
    (supports_specAt c₂ _ _) (by simpa [aitPieces] using lenOK_ait c₁ c₂)
  simpa [aitProg, aitPieces] using h

theorem codeAt_ait (i : ℕ) (hi : i < 4) :
    CodeAt (aitProg c₁ c₂) (addrs 11 (aitPieces c₁ c₂) i)
      (((aitPieces c₁ c₂)[i]'(by rw [length_aitPieces]; omega)) (addrs 11 (aitPieces c₁ c₂))
        (addrs 11 (aitPieces c₁ c₂) i)) :=
  codeAt_layout 11 (lenOK_ait c₁ c₂) i _

end Prog

/-! ## Runs of the program -/

theorem enc_num_nil : enc symΓ (trList [num []]) = 260 := by
  simp [num, trList, trNat_eq, enc, symΓ, bitΓ]

theorem outVal_ne_two {m : ℕ} (hm : m ≠ 0) : outVal m ≠ 2 := fun h =>
  hm ((outVal_mod m).1 (by rw [h]))

theorem outVal_zero : outVal 0 = 2 := by
  simp [outVal, trList, trNat_eq, enc, symΓ]

/-- Registers `b c d` are empty, `e` holds `trList [num p]` for the prefix `p` read so far, and
`rest` is still to read. -/
def Clean (u : Config) (p rest : Word) : Prop :=
  u.input = rest ∧ u.regs.size = 11 ∧ u.get 1 = 0 ∧ u.get 2 = 0 ∧ u.get 3 = 0 ∧
    u.get 4 = enc symΓ (trList [num p])

/-- At the loop (piece 1). -/
def AtLoop (A : ℕ → ℕ) (u : Config) (p rest : Word) : Prop := u.pc = A 1 ∧ Clean u p rest

/-- At the test (piece 2), after the search on `p` returned `m`. -/
def AtTest (A : ℕ → ℕ) (u : Config) (p rest : Word) (m : ℕ) : Prop :=
  u.pc = A 2 ∧ u.get 0 = outVal m ∧ Clean u p rest

/-- Copy `e` to `a` and run the machine for `g` on `num p`: it never halts when `g (num p)` is
undefined, and otherwise stops at piece `onHalt` with `outVal` of its value in `a`. -/
theorem call_run {c : ToPartrec.Code} {g : ℕ →. ℕ} (hc : ∀ n, c.eval [n] = pure <$> g n)
    {base onHalt : ℕ} {P : Program} {A : ℕ → ℕ} (hC : Compiled (specAt c base onHalt) 6 tr P A)
    {q : ℕ} (hcode : CodeAt P q
      (aitCall ((specAt c base onHalt).blk (trNormal c Cont'.halt) none) A q))
    {u : Config} {p rest : Word} (hpc : u.pc = q) (hu : Clean u p rest) :
    (¬ (g (num p)).Dom → ∀ n, run P n u ≠ .halt) ∧
    ∀ m ∈ g (num p), ∃ u', Reach P u u' ∧ u'.pc = A onHalt ∧ u'.get 0 = outVal m ∧
      Clean u' p rest := by
  obtain ⟨hin, hsz, h1, h2, h3, h4⟩ := hu
  set k := (specAt c base onHalt).blk (trNormal c Cont'.halt) none
  set u1 := (u.put 0 (Config.val u (.reg 4))).adv
  have r1 : Reach P u u1 := Reach.at hcode (j := 0) rfl (by simp [hpc]) (exec_set _ _ _ _)
    (Reach.refl _ _)
  have r2 := jmpTo_run (M := regM) (v := A k) (codeAt_right hcode rfl) (c := u1)
    (by simp [u1, hpc]) (by simp [u1, hsz, regM]) (hC.blk_lt _ _)
  set u2 : Config := { u1.put 6 (A k) with pc := A k }
  have g : ∀ r, r ≠ 0 → r ≠ 6 → u2.get r = u.get r := fun r h0 h6 => by
    simp only [u2, u1, get_mk]; regs
  have g0 : u2.get 0 = u.get 4 := by simp only [u2, u1, get_mk]; regs
  have z2 : u2.regs.size = 11 := by simp [u2, u1, hsz]
  obtain ⟨hd, hv⟩ := machine_run hc (M := 6) (by omega) hC (u := u2) (n := num p) rfl
    (by rw [z2]; omega) (by rw [g0, h4]) (by rw [g 1 (by omega) (by omega), h1])
    (by rw [g 2 (by omega) (by omega), h2]) (by rw [g 3 (by omega) (by omega), h3])
  have r12 : Reach P u u2 := r1.trans (Reach.of_reach1 r2)
  refine ⟨fun hnd => r12.not_halts (hd hnd), fun m hm => ?_⟩
  obtain ⟨u', r3, ho⟩ := hv m hm
  exact ⟨u', r12.trans r3, ho.pc, ho.get_a, by rw [ho.input]; simp [u2, u1, hin],
    by rw [ho.size, z2], ho.get_b, ho.get_c, ho.get_d,
    by rw [ho.get_high 4 (by omega) (by omega), g 4 (by omega) (by omega), h4]⟩

/-- Push the digit `s` on `e` and jump to the loop. -/
theorem pushBit_run {P : Program} {A : ℕ → ℕ} {q s : ℕ} (h : CodeAt P q (pushBit s A))
    (hA : A 1 < P.body.size) {u : Config} (hpc : u.pc = q) (hsz : u.regs.size = 11) :
    ∃ u', Reach P u u' ∧ u'.pc = A 1 ∧ u'.input = u.input ∧ u'.regs.size = 11 ∧
      u'.get 4 = u.get 4 * 128 + s ∧ ∀ r, r ≠ 4 → r ≠ 6 → u'.get r = u.get r := by
  obtain ⟨u1, r1, p1, i1, z1, g1, k1⟩ := dbl_run 7 q h.left u hpc (by simp only [regE]; omega)
  simp only [regE] at g1 k1
  have hrest := codeAt_right h rfl
  set u2 := (u1.put 4 (u1.get 4 + Config.val u1 (.const s))).adv
  have r2 : Reach P u1 u2 := Reach.at hrest.left (j := 0) rfl (by simp [p1, dbl7])
    (exec_add _ _ _ _) (Reach.refl _ _)
  have r3 := jmpTo_run (M := regM) (v := A 1) (codeAt_right hrest rfl) (c := u2)
    (by simp [u2, p1, dbl7]) (by simp [u2, z1, hsz, regM]) hA
  refine ⟨_, r1.trans (r2.trans (Reach.of_reach1 r3)), rfl, by simp [u2, i1],
    by simp [u2, z1, hsz], ?_, fun r h4 h6 => ?_⟩ <;> simp only [regM] at r3 ⊢
  · simp only [get_mk, u2]
    rw [get_put_ne (by omega), get_adv, get_put_self (by rw [z1, hsz]; omega), g1, val_const]
  · simp only [get_mk, u2]
    rw [get_put_ne (Ne.symm h6), get_adv, get_put_ne (Ne.symm h4), k1 r h4]

section Run

variable {c₁ c₂ : ToPartrec.Code}

theorem ait_start (x : Word) :
    ∃ u, Reach (aitProg c₁ c₂) ((aitProg c₁ c₂).start x) u ∧
      AtLoop (addrs 11 (aitPieces c₁ c₂)) u [] x := by
  set A := addrs 11 (aitPieces c₁ c₂)
  obtain ⟨u0, r0, p0, i0, z0, g0⟩ := layout_start 11 (aitPieces c₁ c₂) x
  have hcode : CodeAt (aitProg c₁ c₂) (A 0) (aitStart A (A 0)) := codeAt_ait c₁ c₂ 0 (by omega)
  have hA0 : A 0 = 11 := rfl
  set u1 := (u0.put 4 (Config.val u0 (.const 260))).adv
  have r1 : Reach (aitProg c₁ c₂) u0 u1 := Reach.at hcode (j := 0) rfl (by simp [hA0, p0])
    (exec_set _ _ _ _) (Reach.refl _ _)
  have r2 := jmpTo_run (M := regM) (v := A 1) (codeAt_right hcode rfl) (c := u1)
    (by simp [u1, p0, hA0]) (by simp [u1, z0, regM]) (addrs_lt 11 (lenOK_ait c₁ c₂) 1)
  refine ⟨_, r0.trans (r1.trans (Reach.of_reach1 r2)), rfl, by simp [u1, i0],
    by simp [u1, z0], ?_, ?_, ?_, ?_⟩ <;> simp only [get_mk, u1, regM] <;> regs
  · exact g0 1
  · exact g0 2
  · exact g0 3
  · rw [enc_num_nil]

variable {s : ℕ →. ℕ} {C : Word →. ℕ}

/-- The search on `p`: it never halts when `s (num p)` is undefined, and otherwise reaches the
test with its result. -/
theorem loop_search (h₁ : ∀ n, c₁.eval [n] = pure <$> s n) {u : Config} {p rest : Word}
    (hu : AtLoop (addrs 11 (aitPieces c₁ c₂)) u p rest) :
    (¬ (s (num p)).Dom → ∀ n, run (aitProg c₁ c₂) n u ≠ .halt) ∧
    ∀ m ∈ s (num p), ∃ u', Reach (aitProg c₁ c₂) u u' ∧
      AtTest (addrs 11 (aitPieces c₁ c₂)) u' p rest m :=
  call_run h₁ (compiled₁ c₁ c₂) (codeAt_ait c₁ c₂ 1 (by omega)) hu.1 hu.2

/-- The search returned `0`: run the machine for `C ∘ pre` on `num p`. -/
theorem test_zero (h₂ : ∀ n, c₂.eval [n] = pure <$> C (pre n)) {u : Config} {p rest : Word}
    (hu : AtTest (addrs 11 (aitPieces c₁ c₂)) u p rest 0) :
    (¬ (C p).Dom → ∀ n, run (aitProg c₁ c₂) n u ≠ .halt) ∧
    ∀ v ∈ C p, ∃ u', Reach (aitProg c₁ c₂) u u' ∧
      u'.pc = addrs 11 (aitPieces c₁ c₂) (aitPieces c₁ c₂).length ∧ u'.input = rest ∧
      u'.get 0 = outVal v := by
  obtain ⟨hpc, h0, hu⟩ := hu
  set A := addrs 11 (aitPieces c₁ c₂)
  have hcode : CodeAt (aitProg c₁ c₂) (A 2) (aitTest A (A 2)) := codeAt_ait c₁ c₂ 2 (by omega)
  set u1 := (u.put 6 (Config.val u (.const (A 3)))).adv
  have g1 : u1.get 6 = A 3 := by
    simp only [u1, get_adv, val_const]; exact get_put_self (by rw [hu.2.1]; omega)
  have hj : exec (aitProg c₁ c₂) (.eq 0 (.const 2) 6) u1 = .next { u1 with pc := A 3 } := by
    rw [← g1]
    exact exec_eq_jump _ (x := .const 2) (by simp only [u1]; regs; rw [h0, outVal_zero])
      (by rw [g1]; exact addrs_lt 11 (lenOK_ait c₁ c₂) 3)
  have r0 : Reach (aitProg c₁ c₂) u { u1 with pc := A 3 } :=
    Reach.at hcode (j := 0) rfl (by simp [hpc]) (exec_set _ _ _ _) <|
      Reach.at hcode (j := 1) rfl (by simp [hpc]) hj (Reach.refl _ _)
  have hcl : Clean { u1 with pc := A 3 } p rest := by
    obtain ⟨hin, hsz, h1, h2, h3, h4⟩ := hu
    refine ⟨by simp [u1, hin], by simp [u1, hsz], ?_, ?_, ?_, ?_⟩ <;> simp only [get_mk, u1] <;>
      regs <;> assumption
  obtain ⟨hd, hv⟩ := call_run h₂ (compiled₂ c₁ c₂) (codeAt_ait c₁ c₂ 3 (by omega))
    (u := { u1 with pc := A 3 }) rfl hcl
  rw [pre_num] at hd hv
  refine ⟨fun hnd => r0.not_halts (hd hnd), fun v hv' => ?_⟩
  obtain ⟨u', r1, pc1, g0, hin, -⟩ := hv v hv'
  refine ⟨u', r0.trans r1, ?_, hin, g0⟩
  rw [pc1, length_aitPieces]

/-- The search returned `m ≠ 0`: read one more bit. -/
theorem test_more {u : Config} {p rest : Word} {m : ℕ} (hm : m ≠ 0)
    (hu : AtTest (addrs 11 (aitPieces c₁ c₂)) u p rest m) :
    (rest = [] → ∀ n, run (aitProg c₁ c₂) n u ≠ .halt) ∧
    ∀ b rest', rest = b :: rest' → ∃ u', Reach (aitProg c₁ c₂) u u' ∧
      AtLoop (addrs 11 (aitPieces c₁ c₂)) u' (p ++ [b]) rest' := by
  obtain ⟨hpc, h0, hin, hsz, h1, h2, h3, h4⟩ := hu
  set A := addrs 11 (aitPieces c₁ c₂)
  have hcode : CodeAt (aitProg c₁ c₂) (A 2) (aitTest A (A 2)) := codeAt_ait c₁ c₂ 2 (by omega)
  have hhead := hcode.left
  set u1 := (u.put 6 (Config.val u (.const (A 3)))).adv
  have hne : u1.get 0 ≠ Config.val u1 (.const 2) := by
    simp only [u1]; regs; rw [h0]; exact outVal_ne_two hm
  have r0 : Reach (aitProg c₁ c₂) u u1.adv :=
    Reach.at hhead (j := 0) rfl (by simp [hpc]) (exec_set _ _ _ _) <|
      Reach.at hhead (j := 1) rfl (by simp [hpc]) (exec_eq_next _ hne) (Reach.refl _ _)
  have s2 := step_at hhead (j := 2) rfl (c := u1.adv) (by simp [u1, hpc])
  have hin1 : u1.adv.input = rest := by simp [u1, hin]
  have hin1' : u1.input = rest := by simp [u1, hin]
  refine ⟨fun hr => r0.not_halts (not_halts_of_step (by simp [s2, exec, hin1', hr])
    (by simp [s2, exec, hin1', hr])), fun b rest' hr => ?_⟩
  set u2 : Config := { (u1.adv.put 5 b.toNat).adv with input := rest' }
  have s2' : U2.step (aitProg c₁ c₂) u1.adv = .next u2 := by
    rw [s2]; simp [exec, hin1', hr, u2]
  set u3 := (u2.put 6 (Config.val u2 (.const (A 2 + 15)))).adv
  have g3 : u3.get 6 = A 2 + 15 := by simp only [u3, u2, u1]; regs
  have g35 : u3.get 5 = b.toNat := by simp only [u3, u2, u1]; regs
  have gr : ∀ r, r ≠ 5 → r ≠ 6 → u3.get r = u.get r := fun r h5 h6 => by
    simp only [u3, u2, u1]; regs
  have z3 : u3.regs.size = 11 := by simp [u3, u2, u1, hsz]
  have i3 : u3.input = rest' := by simp [u3, u2]
  have hp3 : u3.pc = A 2 + 4 := by simp [u3, u2, u1, hpc]
  have hpush4 : CodeAt (aitProg c₁ c₂) (A 2 + 15) (pushBit 4 A) :=
    codeAt_right (codeAt_right hcode rfl) (by simp [pushBit, dbl7, jmpTo])
  have hpush3 : CodeAt (aitProg c₁ c₂) (A 2 + 5) (pushBit 3 A) :=
    (codeAt_right hcode rfl).left
  set q := if b then A 2 + 15 else A 2 + 5
  have r1 : Reach (aitProg c₁ c₂) u2 ⟨q, u3.regs, u3.input⟩ := by
    refine Reach.at hhead (j := 3) rfl (by simp [u2, u1, hpc]) (exec_set _ _ _ _) ?_
    cases b
    · refine Reach.at hhead (j := 4) rfl (by simp [u2, u1, hpc]) (exec_eq_next _ ?_) ?_
      · rw [g35]; simp
      · have : u3.adv = ⟨q, u3.regs, u3.input⟩ := by simp [q, Config.adv, hp3]
        rw [← this]; exact Reach.refl _ _
    · have hj := exec_eq_jump (aitProg c₁ c₂) (r := 5) (x := .const 1) (t := 6) (c := u3)
        (by rw [g35]; rfl) (by rw [g3]; exact hpush4.lt_size (j := 0) (by simp [pushBit, dbl7]))
      rw [g3] at hj
      exact Reach.at hhead (j := 4) rfl (by simp [u2, u1, hpc]) hj (Reach.refl _ _)
  have hpush : CodeAt (aitProg c₁ c₂) q (pushBit (symΓ (bitΓ b)) A) := by
    cases b
    · exact hpush3
    · exact hpush4
  obtain ⟨u4, r4, p4, i4, z4, g44, k4⟩ := pushBit_run hpush (addrs_lt 11 (lenOK_ait c₁ c₂) 1)
    (u := ⟨q, u3.regs, u3.input⟩) rfl z3
  refine ⟨u4, r0.trans (Reach.step s2' (r1.trans r4)), p4, by rw [i4]; exact i3, z4, ?_,
    ?_, ?_, ?_⟩
  · rw [k4 1 (by omega) (by omega), get_mk, gr 1 (by omega) (by omega), h1]
  · rw [k4 2 (by omega) (by omega), get_mk, gr 2 (by omega) (by omega), h2]
  · rw [k4 3 (by omega) (by omega), get_mk, gr 3 (by omega) (by omega), h3]
  · rw [g44, get_mk, gr 4 (by omega) (by omega), h4, enc_num, Nat.mod_eq_of_lt (symΓ_lt _)]

/-- The final `%`: it halts exactly when all the data has been read. -/
theorem final_step {u : Config}
    (hpc : u.pc = addrs 11 (aitPieces c₁ c₂) (aitPieces c₁ c₂).length) :
    U2.step (aitProg c₁ c₂) u = if u.input = [] then .halt else .fatal := by
  simp only [U2.step, hpc, aitProg, layout_halt 11 (lenOK_ait c₁ c₂), exec]

/-- One round of the loop, having read `p` with `rest` to come. If `C p` is defined, U2 reaches
the final `%` with its value in `a`. If not, U2 never halts when no extension of `p` is in the
domain or no data is left, and otherwise it reads one more bit and loops. -/
theorem loop_step (h₁ : ∀ n, c₁.eval [n] = pure <$> s n)
    (h₂ : ∀ n, c₂.eval [n] = pure <$> C (pre n)) (hs : DomSearch C s) {u : Config}
    {p rest : Word} (hu : AtLoop (addrs 11 (aitPieces c₁ c₂)) u p rest) :
    (∀ v ∈ C p, ∃ u', Reach (aitProg c₁ c₂) u u' ∧
      u'.pc = addrs 11 (aitPieces c₁ c₂) (aitPieces c₁ c₂).length ∧ u'.input = rest ∧
      u'.get 0 = outVal v) ∧
    (¬ (C p).Dom → (rest = [] ∨ ¬ ∃ w, (C (p ++ w)).Dom) →
      ∀ n, run (aitProg c₁ c₂) n u ≠ .halt) ∧
    (¬ (C p).Dom → (∃ w, (C (p ++ w)).Dom) → ∀ b rest', rest = b :: rest' →
      ∃ u', Reach (aitProg c₁ c₂) u u' ∧
        AtLoop (addrs 11 (aitPieces c₁ c₂)) u' (p ++ [b]) rest') := by
  obtain ⟨hsd, hsv⟩ := loop_search (c₂ := c₂) h₁ hu
  have hdom : (s (num p)).Dom ↔ ∃ w, (C (p ++ w)).Dom := by rw [hs.dom, pre_num]
  have hzero : ∀ m ∈ s (num p), (m = 0 ↔ (C p).Dom) := by
    intro m hm; rw [hs.zero _ m hm, pre_num]
  refine ⟨fun v hv => ?_, fun hnd hr => ?_, fun hnd hw b rest' hr => ?_⟩
  · have hd := Part.dom_iff_mem.2 ⟨v, hv⟩
    obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 (hdom.2 ⟨[], by simpa using hd⟩)
    obtain ⟨u1, r1, hu1⟩ := hsv m hm
    rw [(hzero m hm).2 hd] at hu1
    obtain ⟨u2, r2, h⟩ := (test_zero h₂ hu1).2 v hv
    exact ⟨u2, r1.trans r2, h⟩
  · by_cases hd : (s (num p)).Dom
    · obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 hd
      obtain ⟨u1, r1, hu1⟩ := hsv m hm
      exact r1.not_halts ((test_more (mt (hzero m hm).1 hnd) hu1).1
        (hr.resolve_right (not_not.2 (hdom.1 hd))))
    · exact hsd hd
  · obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 (hdom.2 hw)
    obtain ⟨u1, r1, hu1⟩ := hsv m hm
    obtain ⟨u2, r2, hu2⟩ := (test_more (mt (hzero m hm).1 hnd) hu1).2 b rest' hr
    exact ⟨u2, r1.trans r2, hu2⟩

/-- From the loop, having read `p` with `rest` to come: if `C (p ++ rest)` is defined, U2
reads exactly `rest` and halts with its value in `a`; if not, U2 never halts. -/
theorem from_loop (h₁ : ∀ n, c₁.eval [n] = pure <$> s n)
    (h₂ : ∀ n, c₂.eval [n] = pure <$> C (pre n)) (hpf : PrefixFree fun x => (C x).Dom)
    (hs : DomSearch C s) :
    ∀ rest p u, AtLoop (addrs 11 (aitPieces c₁ c₂)) u p rest →
      (∀ v ∈ C (p ++ rest), ∃ u', Reach (aitProg c₁ c₂) u u' ∧
        U2.step (aitProg c₁ c₂) u' = .halt ∧ u'.get 0 = outVal v) ∧
      (¬ (C (p ++ rest)).Dom → ∀ n, run (aitProg c₁ c₂) n u ≠ .halt) := by
  intro rest
  induction rest with
  | nil =>
    intro p u hu
    obtain ⟨hfin, hnh, -⟩ := loop_step h₁ h₂ hs hu
    simp only [List.append_nil]
    refine ⟨fun v hv => ?_, fun hnd => hnh hnd (.inl rfl)⟩
    obtain ⟨u', r, pc', in', g⟩ := hfin v hv
    exact ⟨u', r, by rw [final_step pc', in']; rfl, g⟩
  | cons b rest ih =>
    intro p u hu
    obtain ⟨hfin, hnh, hmore⟩ := loop_step h₁ h₂ hs hu
    have hpd : (C (p ++ b :: rest)).Dom → ¬ (C p).Dom := fun h hp =>
      List.cons_ne_nil b rest (hpf p _ hp h)
    have ih' : ∀ u', AtLoop (addrs 11 (aitPieces c₁ c₂)) u' (p ++ [b]) rest → _ := fun u' h => by
      simpa using ih (p ++ [b]) u' h
    refine ⟨fun v hv => ?_, fun hnd => ?_⟩
    · have hd := Part.dom_iff_mem.2 ⟨v, hv⟩
      obtain ⟨u2, r2, hu2⟩ := hmore (hpd hd) ⟨_, hd⟩ b rest rfl
      obtain ⟨u3, r3, h3⟩ := (ih' u2 hu2).1 v hv
      exact ⟨u3, r2.trans r3, h3⟩
    · by_cases hp : (C p).Dom
      · obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 hp
        obtain ⟨u', r, pc', in', -⟩ := hfin v hv
        exact r.not_halts
          (not_halts_of_step (by simp [final_step pc', in']) (by simp [final_step pc', in']))
      by_cases hw : ∃ w, (C (p ++ w)).Dom
      · obtain ⟨u2, r2, hu2⟩ := hmore hp hw b rest rfl
        exact r2.not_halts ((ih' u2 hu2).2 hnd)
      · exact hnh hp (.inr hw)

end Run

/-- The program for search code `c₁` and output code `c₂`, on data `x`. -/
theorem aitProg_spec {c₁ c₂ : ToPartrec.Code} {s : ℕ →. ℕ} {C : Word →. ℕ}
    (h₁ : ∀ n, c₁.eval [n] = pure <$> s n) (h₂ : ∀ n, c₂.eval [n] = pure <$> C (pre n))
    (hpf : PrefixFree fun x => (C x).Dom) (hs : DomSearch C s) (x : Word) :
    (Halts ((aitProg c₁ c₂).render.toBits ++ x) ↔ (C x).Dom) ∧
      ∀ v ∈ C x, HaltsWith ((aitProg c₁ c₂).render.toBits ++ x) (outVal v) := by
  have hdec := decode_render _ (aitProg_WF c₁ c₂) x
  obtain ⟨u, ⟨j, hj⟩, hu⟩ := ait_start (c₁ := c₁) (c₂ := c₂) x
  obtain ⟨hv, hnd⟩ := from_loop h₁ h₂ hpf hs x [] u hu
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
    exact Reach.not_halts ⟨j, hj⟩ (hnd hnd') k hk
  · obtain ⟨v, hvx⟩ := Part.dom_iff_mem.1 hd
    exact (hout v hvx).halts

/-! ## Universality -/

/-- **U2 is universal for prefix-free machines.** For every partial computable `C` with a
prefix-free domain there is a U2 text `σ` such that U2 halts on `σ` followed by `x` exactly
when `C x` is defined, and then register `a` holds `outVal (C x)`. -/
theorem U2_ait_universal (C : Word →. ℕ) (hC : Partrec C)
    (hpf : PrefixFree fun x => (C x).Dom) :
    ∃ σ : Text, ∀ x : Word,
      (Halts (σ.toBits ++ x) ↔ (C x).Dom) ∧ ∀ m ∈ C x, HaltsWith (σ.toBits ++ x) (outVal m) := by
  obtain ⟨s, hsp, hs⟩ := exists_domSearch hC hpf
  have hg : Partrec fun N => C (pre N) := hC.comp pre_computable
  obtain ⟨c₁, hc₁⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 hsp)
  obtain ⟨c₂, hc₂⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 hg)
  exact ⟨(aitProg c₁ c₂).render, aitProg_spec (fun n => hc₁ ⟨[n], rfl⟩)
    (fun n => hc₂ ⟨[n], rfl⟩) hpf hs⟩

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
  exact ⟨σ, fun y => by simpa [U2.length_toBits] using K_le_of_prefix _ hσ y⟩

end Chaitin.U2.Universal
