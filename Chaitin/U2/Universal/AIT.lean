import Chaitin.Computability.Complexity
import Chaitin.Computability.Search
import Chaitin.U2.Uf
import Chaitin.U2.Universal.Partrec

/-!
# U2 is universal for prefix-free machines

For every partial computable `C : Word →. ℕ` with a prefix-free domain there is a U2 text `σ`
such that U2, on `σ` followed by any data `x`, halts exactly when `C x` is defined, and then
register `a` holds `C x` (`U2_ait_haltsWith`), that is, `Uf (σ.toBits ++ x) = C x`
(`U2_ait_universal`). So `K_{U2}(y) ≤ K_C(y) + 4·|σ|` (`U2_K_invariance`).

The program keeps the prefix `p` read so far in register `e`, as the stack `trList [num p]`,
and loops:

1. copy `e` to `a` and run the compiled domain search on `num p` (`exists_domSearch`); it stops
   at the test piece, with `outVal m` in `a`;
2. if `m = 0` (that is, `a = 2`), `p` is in the domain of `C`: copy `e` to `a` and run the
   compiled machine for `C ∘ pre` on `num p`, which stops at `aitOut` with `outVal v` in `a`;
   `aitOut` turns it into `v` and falls through to the final `%`;
3. otherwise read one bit `b` into `f` with `!f`, push it on `e` (giving `num (p ++ [b])`) and
   loop.

| piece | code | role |
|---|---|---|
| 0 | `&e,260`, jump to piece 1 | `e := trList [num []]` |
| 1 | `&a,e`, jump to the search | loop head |
| 2 | `&M,⟨5⟩ =a,2,M !f &M,⟨4⟩ =f,1,M`, falling through to piece 3 | test |
| 3 | seven doublings of `e`, `+e,3`, jump to piece 1 | push the bit `0` on `e` |
| 4 | seven doublings of `e`, `+e,4`, jump to piece 1 | push the bit `1` on `e` |
| 5 | `&a,e`, jump to the output machine | `p` is in the domain |
| 6… | the search's blocks, stopping at piece 2 | |
| … | the output machine's blocks, stopping at `aitOut` | |
| `pOut` | `aitOut`, falling through to the final `%` | `a := v` from `outVal v` |

Registers `a b c d` are the machines' stacks, `e` the prefix, `f` the bit read (in `aitOut`,
the value read so far and the current power of two), and the scratch registers of the compiled
code start at `M = g`. Prefix-freeness is used twice: the search on a proper prefix of a word in
the domain never answers `0`, and when it answers `0` on `p`, unread data makes the final `%`
fail.
-/

namespace Chaitin.U2.Universal

open Turing PartrecToTM2 Chaitin.U2 Chaitin.Compile Chaitin.Compile.TM2C
  Chaitin.U2.Universal.TM2ToU2

/-! ## The program -/

/-- Register `e`: the prefix read so far. -/
local macro "regE" : term => `((4 : ℕ))

/-- Register `f`: the bit just read. -/
local macro "regF" : term => `((5 : ℕ))

/-- The first scratch register of the compiled code, `M = g`. -/
local macro "regM" : term => `((6 : ℕ))

/-- The number of registers, `M + 5`: the scratch registers `M` to `M + 4` are the last ones. -/
local macro "aitRegs" : term => `((11 : ℕ))

/-- Piece 1: the loop head. -/
local macro "pLoop" : term => `((1 : ℕ))

/-- Piece 2: the test, where the search stops. -/
local macro "pTest" : term => `((2 : ℕ))

/-- Piece 3: push the bit `0`. -/
local macro "pPush0" : term => `((3 : ℕ))

/-- Piece 4: push the bit `1`. -/
local macro "pPush1" : term => `((4 : ℕ))

/-- Piece 5: `p` is in the domain; run the output machine. -/
local macro "pFound" : term => `((5 : ℕ))

/-- Piece 6: the first block of the search. -/
local macro "pBlocks" : term => `((6 : ℕ))

/-- Piece 0: `e := trList [num []]`, then the loop. -/
def aitStart : Piece := fun A _ => [.set regE (.const 260)] ++ jmpTo regM (A pLoop)

/-- Copy `e` to `a` and jump to piece `k`, the first block of a machine. -/
def aitCall (k : ℕ) : Piece := fun A _ => [.set 0 (.reg regE)] ++ jmpTo regM (A k)

/-- The test: if the search returned `0`, go to `pFound`; otherwise read a bit into `f` and go
on to `pPush0` (`f = 0`) or jump to `pPush1` (`f = 1`). -/
def aitTest : Piece := fun A _ =>
  [.set regM (.const (A pFound)), .eq 0 (.const 2) regM, .read regF,
    .set regM (.const (A pPush1)), .eq regF (.const 1) regM]

/-- Push the digit `s` on `e` and jump to the loop. -/
def pushBit (s : ℕ) : Piece := fun A _ =>
  dbl7 regE ++ ([.add regE (.const s)] ++ jmpTo regM (A pLoop))

/-- The output loop of `aitOut` at label `q`: `divmod` of `a`; on the digit `2`, jump to `exit`;
unless the digit is `3` (then jump to `f := 2 f` at `q + 20`), `e := e + f`; then `f := 2 f`,
`a := Q` and loop. -/
def outLoop (q exit : ℕ) : List Instr :=
  divmod regM q 0 ++
    [.set regM (.const exit), .eq (regM + 3) (.const 2) regM,
      .set regM (.const (q + 20)), .eq (regM + 3) (.const 3) regM,
      .add regE (.reg regF)] ++
    [.add regF (.reg regF), .set 0 (.reg (regM + 2))] ++ jmpTo regM q

/-- The last piece, falling through to the final `%`: turn `outVal m` in `a` into `m`. With
`e := 0` and `f := 1`, `outLoop` adds `f` to `e` for each digit `4` while doubling `f`, up to
the digit `2`; then `a := e`. -/
def aitOut : Piece := fun _ p =>
  [.set regE (.const 0), .set regF (.const 1)] ++
    outLoop (p + 2) (p + 2 + (outLoop 0 0).length) ++ [.set 0 (.reg regE)]

@[simp] theorem length_outLoop (q exit : ℕ) : (outLoop q exit).length = 24 := rfl

/-- The search machine: blocks from `pBlocks`, stopping at the test. -/
noncomputable def spec₁ (c₁ : ToPartrec.Code) : Spec K' Γ' Λ' (Option Γ') :=
  specAt c₁ pBlocks pTest

/-- The index of `aitOut`, after the blocks of both machines. -/
noncomputable def pOut (c₁ c₂ : ToPartrec.Code) : ℕ := pBlocks + nblk c₁ + nblk c₂

/-- The output machine: blocks after the search's, stopping at `aitOut`. -/
noncomputable def spec₂ (c₁ c₂ : ToPartrec.Code) : Spec K' Γ' Λ' (Option Γ') :=
  specAt c₂ (pBlocks + nblk c₁) (pOut c₁ c₂)

/-- Pieces 0–5. -/
noncomputable def aitHead (c₁ c₂ : ToPartrec.Code) : List Piece :=
  [aitStart, aitCall ((spec₁ c₁).blk (trNormal c₁ Cont'.halt) none), aitTest, pushBit 3,
    pushBit 4, aitCall ((spec₂ c₁ c₂).blk (trNormal c₂ Cont'.halt) none)]

/-- The loop: pieces 0–5, the blocks of the two machines, then `aitOut`. -/
noncomputable def aitPieces (c₁ c₂ : ToPartrec.Code) : List Piece :=
  aitHead c₁ c₂ ++ blocks (spec₁ c₁) regM tr ++ blocks (spec₂ c₁ c₂) regM tr ++ [aitOut]

/-- The U2 program for search code `c₁` and output code `c₂`, with `aitRegs` registers. -/
noncomputable def aitProg (c₁ c₂ : ToPartrec.Code) : Program := layout aitRegs (aitPieces c₁ c₂)

section Prog

variable (c₁ c₂ : ToPartrec.Code)

theorem length_before_out :
    (aitHead c₁ c₂ ++ blocks (spec₁ c₁) regM tr ++ blocks (spec₂ c₁ c₂) regM tr).length =
      pOut c₁ c₂ := by
  simp only [blocks, List.length_append, length_blocksOf_specAt, spec₁, spec₂, pOut]
  rfl

theorem length_aitPieces : (aitPieces c₁ c₂).length = pOut c₁ c₂ + 1 := by
  rw [aitPieces, List.length_append, length_before_out]; rfl

theorem lenOK_head : LenOK (aitHead c₁ c₂) := by
  intro f hf A p
  simp only [aitHead, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem lenOK_out : LenOK [aitOut] := by
  intro f hf A p
  simp only [List.mem_singleton] at hf
  subst hf; rfl

theorem lenOK_ait : LenOK (aitPieces c₁ c₂) :=
  (((lenOK_head c₁ c₂).append (lenOK_blocks _ _ _)).append (lenOK_blocks _ _ _)).append lenOK_out

theorem aitProg_WF : (aitProg c₁ c₂).WF = true := by
  refine layout_WF aitRegs fun f hf A p => ?_
  simp only [aitPieces, aitHead, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hf
  have hreg : ∀ k, regK k < aitRegs := fun k => by cases k <;> decide
  rcases hf with (((rfl | rfl | rfl | rfl | rfl | rfl) | hf) | hf) | rfl
  all_goals first
    | exact blocks_ok _ tr hreg (by decide) f hf A p
    | exact List.all_eq_true.1 (by simp [aitStart, aitCall, aitTest, pushBit, aitOut, outLoop,
        divmod, dbl7, jmpTo, Instr.ok, Arg.ok])

theorem compiled₁ :
    Compiled (spec₁ c₁) regM tr (aitProg c₁ c₂) (addrs aitRegs (aitPieces c₁ c₂)) := by
  have h := compiled_layout (S := spec₁ c₁) (M := regM) (TM := tr) (specAt_valid c₁ _ _)
    aitRegs (aitHead c₁ c₂) (blocks (spec₂ c₁ c₂) regM tr ++ [aitOut]) rfl
    (supports_specAt c₁ _ _) (by simpa [aitPieces] using lenOK_ait c₁ c₂)
  simpa [aitProg, aitPieces] using h

theorem compiled₂ :
    Compiled (spec₂ c₁ c₂) regM tr (aitProg c₁ c₂) (addrs aitRegs (aitPieces c₁ c₂)) := by
  have h := compiled_layout (S := spec₂ c₁ c₂) (M := regM) (TM := tr) (specAt_valid c₂ _ _)
    aitRegs (aitHead c₁ c₂ ++ blocks (spec₁ c₁) regM tr) [aitOut]
    (by simp only [List.length_append, blocks, length_blocksOf_specAt, spec₁]; rfl)
    (supports_specAt c₂ _ _) (by simpa [aitPieces] using lenOK_ait c₁ c₂)
  simpa [aitProg, aitPieces] using h

theorem codeAt_ait (i : ℕ) (hi : i < pBlocks) :
    CodeAt (aitProg c₁ c₂) (addrs aitRegs (aitPieces c₁ c₂) i)
      (((aitPieces c₁ c₂)[i]'(by rw [length_aitPieces, pOut]; omega))
        (addrs aitRegs (aitPieces c₁ c₂)) (addrs aitRegs (aitPieces c₁ c₂) i)) :=
  codeAt_layout aitRegs (lenOK_ait c₁ c₂) i _

theorem codeAt_test :
    CodeAt (aitProg c₁ c₂) (addrs aitRegs (aitPieces c₁ c₂) pTest)
      (aitTest (addrs aitRegs (aitPieces c₁ c₂)) (addrs aitRegs (aitPieces c₁ c₂) pTest)) :=
  codeAt_ait c₁ c₂ pTest (by omega)

/-- `pPush0` pushes the bit `0`, `pPush1` the bit `1`. -/
theorem codeAt_push (b : Bool) :
    CodeAt (aitProg c₁ c₂) (if b then addrs aitRegs (aitPieces c₁ c₂) pPush1 else
        addrs aitRegs (aitPieces c₁ c₂) pPush0)
      (pushBit (symΓ (bitΓ b)) (addrs aitRegs (aitPieces c₁ c₂))
        (if b then addrs aitRegs (aitPieces c₁ c₂) pPush1 else
          addrs aitRegs (aitPieces c₁ c₂) pPush0)) := by
  cases b
  exacts [codeAt_ait c₁ c₂ pPush0 (by omega), codeAt_ait c₁ c₂ pPush1 (by omega)]

/-- The test falls through to `pPush0`. -/
theorem addrs_ait_push0 :
    addrs aitRegs (aitPieces c₁ c₂) pPush0 = addrs aitRegs (aitPieces c₁ c₂) pTest + 5 :=
  addrs_succ aitRegs _ pTest (by rw [length_aitPieces, pOut]; omega)

theorem codeAt_out :
    CodeAt (aitProg c₁ c₂) (addrs aitRegs (aitPieces c₁ c₂) (pOut c₁ c₂))
      (aitOut (addrs aitRegs (aitPieces c₁ c₂))
        (addrs aitRegs (aitPieces c₁ c₂) (pOut c₁ c₂))) := by
  have h := codeAt_layout aitRegs (lenOK_ait c₁ c₂) (pOut c₁ c₂)
    (by rw [length_aitPieces]; omega)
  have he : (aitPieces c₁ c₂)[pOut c₁ c₂]'(by rw [length_aitPieces]; omega) = aitOut := by
    simp only [aitPieces]
    rw [List.getElem_append_right (by rw [length_before_out])]
    simp
  rwa [he] at h

/-- `aitOut` falls through to the final `%`. -/
theorem addrs_ait_end :
    addrs aitRegs (aitPieces c₁ c₂) (aitPieces c₁ c₂).length =
      addrs aitRegs (aitPieces c₁ c₂) (pOut c₁ c₂) + 27 := by
  rw [length_aitPieces, addrs_succ aitRegs _ _ (by rw [length_aitPieces]; omega)]
  have he : (aitPieces c₁ c₂)[pOut c₁ c₂]'(by rw [length_aitPieces]; omega) = aitOut := by
    simp only [aitPieces]
    rw [List.getElem_append_right (by rw [length_before_out])]
    simp
  rw [he]; rfl

end Prog

/-! ## Reading the output -/

/-- The output loop at `q`, with `a` holding `bitDigits l`: it reaches `exit` with
`e + f · ofBits l` in `e`. -/
theorem outLoop_run {P : Program} {q exit : ℕ} (h : CodeAt P q (outLoop q exit))
    (hex : exit < P.body.size) :
    ∀ (l : List Bool) (c : Config), c.pc = q → c.regs.size = aitRegs →
      c.get 0 = bitDigits l →
      ∃ c', Reach P c c' ∧ c'.pc = exit ∧ c'.input = c.input ∧ c'.regs.size = aitRegs ∧
        c'.get regE = c.get regE + c.get regF * ofBits l := by
  have hq : q + 23 < P.body.size := h.lt_size (j := 23) (by simp)
  have hd : CodeAt P q (divmod regM q 0) := h.left.left.left
  have hj : CodeAt P (q + 22) (jmpTo regM q) := codeAt_right h (by simp)
  intro l
  induction l with
  | nil =>
    intro c hpc hsz h0
    obtain ⟨c1, r1, ho⟩ := divmod_run hd (by omega) (by omega) hpc (by omega)
    have hD : c1.get (regM + 3) = 2 := by rw [ho.digit, h0]; rfl
    have hz := ho.size
    refine ⟨_, (Reach.of_reach1 r1).trans <|
      Reach.at h (j := 15) rfl (by simp [ho.pc]) (exec_set _ _ _ _) <|
      Reach.at h (j := 16) rfl (by simp [ho.pc])
        (exec_eq_jump _ (by regs; exact hD) (by regs; exact hex)) (Reach.refl _ _),
      by regs, by simp [ho.input], by simp [hz, hsz], ?_⟩
    simp only [get_mk]; regs
    rw [ho.kept regE (by simp [Kept])]
    simp [ofBits]
  | cons b l ih =>
    intro c hpc hsz h0
    obtain ⟨c1, r1, ho⟩ := divmod_run hd (by omega) (by omega) hpc (by omega)
    have hD : c1.get (regM + 3) = if b then 4 else 3 := by
      rw [ho.digit, h0, bitDigits, List.foldr_cons, ← bitDigits]
      cases b <;> simp [Nat.add_mul_mod_self_left]
    have hQ : c1.get (regM + 2) = bitDigits l := by
      rw [ho.quot, h0, bitDigits, List.foldr_cons, ← bitDigits]
      cases b <;> simp [Nat.add_mul_div_left]
    have hE := ho.kept regE (by simp [Kept])
    have hF := ho.kept regF (by simp [Kept])
    have hz := ho.size
    have hne2 : c1.get (regM + 3) ≠ 2 := by rw [hD]; cases b <;> simp
    set c2 := (c1.put regM (c1.val (.const exit))).adv.adv
    have r2 : Reach P c1 c2 :=
      Reach.at h (j := 15) rfl (by simp [ho.pc]) (exec_set _ _ _ _) <|
      Reach.at h (j := 16) rfl (by simp [ho.pc]) (exec_eq_next _ (by regs; exact hne2))
        (Reach.refl _ _)
    -- at `q + 17`, `M := q + 20`, then the test of the digit `3`; both ways reach `q + 20` with
    -- `e` increased by `f` exactly when the digit is `4`
    obtain ⟨c3, r3, p3, i3, z3, e3, k3⟩ : ∃ c3, Reach P c2 c3 ∧ c3.pc = q + 20 ∧
        c3.input = c.input ∧ c3.regs.size = aitRegs ∧
        c3.get regE = c.get regE + (if b then c.get regF else 0) ∧
        ∀ r, r ≠ regE → r ≠ regM → c3.get r = c1.get r := by
      set c2' := (c2.put regM (c2.val (.const (q + 20)))).adv
      have g6 : c2'.get regM = q + 20 := by simp only [c2', c2]; regs
      have g9 : c2'.get (regM + 3) = if b then 4 else 3 := by simp only [c2', c2]; regs; exact hD
      cases b with
      | false =>
        have hjmp := exec_eq_jump P (r := regM + 3) (x := .const 3) (t := regM) (c := c2')
          (by rw [g9]; rfl) (by rw [g6]; omega)
        rw [g6] at hjmp
        refine ⟨_, Reach.at h (j := 17) rfl (by simp [c2, ho.pc]) (exec_set _ _ _ _) <|
          Reach.at h (j := 18) rfl (by simp [c2, ho.pc]) hjmp (Reach.refl _ _),
          rfl, by simp [c2', c2, ho.input], by simp [c2', c2, hz, hsz], ?_, fun r h4 h6 => ?_⟩
        · simp only [get_mk, c2', c2]; regs; simp [hE]
        · simp only [get_mk, c2', c2]; regs
      | true =>
        refine ⟨_, Reach.at h (j := 17) rfl (by simp [c2, ho.pc]) (exec_set _ _ _ _) <|
          Reach.at h (j := 18) rfl (by simp [c2, ho.pc])
            (exec_eq_next _ (by rw [g9]; simp)) <|
          Reach.at h (j := 19) rfl (by simp [c2, ho.pc]) (exec_add _ _ _ _)
            (Reach.refl _ _), by simp [c2, ho.pc], by simp [c2, ho.input],
          by simp [c2, hz, hsz], ?_, fun r h4 h6 => ?_⟩
        · simp only [c2]; regs; simp [hE, hF]
        · simp only [c2]; regs
    set c4 := execStraight [.add regF (.reg regF), .set 0 (.reg (regM + 2))] c3
    have r4 : Reach P c3 c4 := straight_run (codeAt_right h.left (by simp)) rfl p3
    have r5 := jmpTo_run hj (c := c4) (by simp [c4, p3]) (by simp [c4, z3]) (by omega)
    obtain ⟨c', r6, p6, i6, z6, e6⟩ := ih { c4.put regM q with pc := q } rfl
      (by simp [c4, z3])
      (by simp only [get_mk, c4]; regs; rw [k3 (regM + 2) (by omega) (by omega), hQ])
    refine ⟨c', (Reach.of_reach1 r1).trans (r2.trans (r3.trans (r4.trans
      ((Reach.of_reach1 r5).trans r6)))), p6,
      by rw [i6]; simp [c4, i3], z6, ?_⟩
    rw [e6]
    simp only [get_mk, c4]; regs
    rw [e3, k3 regF (by omega) (by omega), hF]
    cases b <;> simp only [ofBits, List.foldr_cons, Bool.toNat_true, Bool.toNat_false,
      Bool.false_eq_true, ↓reduceIte] <;> ring

/-- `aitOut` at `p` turns `outVal m` in `a` into `m`, and falls through to `p + 27`. -/
theorem aitOut_run {P : Program} {A : ℕ → ℕ} {p : ℕ} (h : CodeAt P p (aitOut A p))
    (hsz : p + 27 < P.body.size) {c : Config} (hpc : c.pc = p) (hz : c.regs.size = aitRegs)
    {m : ℕ} (h0 : c.get 0 = outVal m) :
    ∃ c', Reach P c c' ∧ c'.pc = p + 27 ∧ c'.input = c.input ∧ c'.get 0 = m := by
  have r1 := straight_run h.left.left (by rfl) hpc
  set c1 := execStraight [.set regE (.const 0), .set regF (.const 1)] c
  obtain ⟨c2, r2, p2, i2, z2, e2⟩ :=
    outLoop_run (codeAt_right h.left rfl) (by simp; omega) m.bits c1
    (by simp [c1, hpc]) (by simp [c1, hz]) (by simp only [c1]; regs; rw [h0, outVal_eq])
  have g : c1.get regE = 0 ∧ c1.get regF = 1 := by simp only [c1]; regs; simp
  refine ⟨_, r1.trans (r2.trans (Reach.at h (j := 26) rfl (by rw [p2, length_outLoop])
    (exec_set _ _ _ _) (Reach.refl _ _))), by simp [p2], by simp [i2, c1], ?_⟩
  regs
  rw [e2, g.1, g.2, ofBits_bits]; simp

/-! ## Runs of the program -/

/-- Registers `b c d` are empty, `e` holds `trList [num p]` for the prefix `p` read so far, and
`rest` is still to read. -/
def Clean (u : Config) (p rest : Word) : Prop :=
  u.input = rest ∧ u.regs.size = aitRegs ∧ u.get 1 = 0 ∧ u.get 2 = 0 ∧ u.get 3 = 0 ∧
    u.get regE = enc symΓ (trList [num p])

/-- At the loop (piece 1). -/
def AtLoop (A : ℕ → ℕ) (u : Config) (p rest : Word) : Prop := u.pc = A pLoop ∧ Clean u p rest

/-- At the test (piece 2), after the search on `p` returned `m`. -/
def AtTest (A : ℕ → ℕ) (u : Config) (p rest : Word) (m : ℕ) : Prop :=
  u.pc = A pTest ∧ u.get 0 = outVal m ∧ Clean u p rest

/-- Copy `e` to `a` and run the machine for `g` on `num p`: it never halts when `g (num p)` is
undefined, and otherwise stops at piece `onHalt` with `outVal` of its value in `a`. -/
theorem call_run {c : ToPartrec.Code} {g : ℕ →. ℕ} (hc : ∀ n, c.eval [n] = pure <$> g n)
    {base onHalt : ℕ} {P : Program} {A : ℕ → ℕ} (hC : Compiled (specAt c base onHalt) regM tr P A)
    {q : ℕ} (hcode : CodeAt P q
      (aitCall ((specAt c base onHalt).blk (trNormal c Cont'.halt) none) A q))
    {u : Config} {p rest : Word} (hpc : u.pc = q) (hu : Clean u p rest) :
    (¬ (g (num p)).Dom → ∀ n, run P n u ≠ .halt) ∧
    ∀ m ∈ g (num p), ∃ u', Reach P u u' ∧ u'.pc = A onHalt ∧ u'.get 0 = outVal m ∧
      Clean u' p rest := by
  obtain ⟨hin, hsz, h1, h2, h3, h4⟩ := hu
  set k := (specAt c base onHalt).blk (trNormal c Cont'.halt) none
  set u1 := (u.put 0 (Config.val u (.reg regE))).adv
  have r1 : Reach P u u1 := Reach.at hcode (j := 0) rfl (by simp [hpc]) (exec_set _ _ _ _)
    (Reach.refl _ _)
  have r2 := jmpTo_run (M := regM) (v := A k) (codeAt_right hcode rfl) (c := u1)
    (by simp [u1, hpc]) (by simp [u1, hsz]) (hC.blk_lt _ _)
  set u2 : Config := { u1.put regM (A k) with pc := A k }
  have g : ∀ r, r ≠ 0 → r ≠ regM → u2.get r = u.get r := fun r h0 h6 => by
    simp only [u2, u1, get_mk]; regs
  have g0 : u2.get 0 = u.get regE := by simp only [u2, u1, get_mk]; regs
  have z2 : u2.regs.size = aitRegs := by simp [u2, u1, hsz]
  obtain ⟨hd, hv⟩ := machine_run hc (M := regM) (by omega) hC (u := u2) (n := num p) rfl
    (by rw [z2]; omega) (by rw [g0, h4]) (by rw [g 1 (by omega) (by omega), h1])
    (by rw [g 2 (by omega) (by omega), h2]) (by rw [g 3 (by omega) (by omega), h3])
  have r12 : Reach P u u2 := r1.trans (Reach.of_reach1 r2)
  refine ⟨fun hnd => run_ne_halt_of_next r12.choose_spec (hd hnd), fun m hm => ?_⟩
  obtain ⟨u', r3, ho⟩ := hv m hm
  exact ⟨u', r12.trans r3, ho.pc, ho.get_a, by rw [ho.input]; simp [u2, u1, hin],
    by rw [ho.size, z2], ho.get_b, ho.get_c, ho.get_d,
    by rw [ho.get_high regE (by omega) (by omega), g regE (by omega) (by omega), h4]⟩

/-- Push the digit `s` on `e` and jump to the loop. -/
theorem pushBit_run {P : Program} {A : ℕ → ℕ} {q s : ℕ} (h : CodeAt P q (pushBit s A q))
    (hA : A pLoop < P.body.size) {u : Config} (hpc : u.pc = q) (hsz : u.regs.size = aitRegs) :
    ∃ u', Reach P u u' ∧ u'.pc = A pLoop ∧ u'.input = u.input ∧ u'.regs.size = aitRegs ∧
      u'.get regE = u.get regE * 128 + s ∧ ∀ r, r ≠ regE → r ≠ regM → u'.get r = u.get r := by
  have h' : CodeAt P q ((dbl7 regE ++ [.add regE (.const s)]) ++ jmpTo regM (A 1)) := by
    simpa [pushBit] using h
  set u1 := execStraight (dbl7 regE ++ [.add regE (.const s)]) u
  have r1 := straight_run h'.left (by simp [dbl7, Instr.straight]) hpc
  have r2 := jmpTo_run (codeAt_right h' rfl) (c := u1) (by simp [u1, hpc, dbl7])
    (by simp [u1, hsz]) hA
  refine ⟨_, r1.trans (Reach.of_reach1 r2), rfl, by simp [u1], by simp [u1, hsz], ?_,
    fun r h4 h6 => ?_⟩ <;> simp only [get_mk, u1] <;> regs
  · rw [dbl7, get_execStraight_dbl (c := u) 7 (by omega)]; simp
  · rw [dbl7, get_execStraight_dbl (c := u) 7 (by omega)]; simp [h4]

section Run

variable {c₁ c₂ : ToPartrec.Code}

theorem ait_start (x : Word) :
    ∃ u, Reach (aitProg c₁ c₂) ((aitProg c₁ c₂).start x) u ∧
      AtLoop (addrs aitRegs (aitPieces c₁ c₂)) u [] x := by
  set A := addrs aitRegs (aitPieces c₁ c₂)
  obtain ⟨u0, r0, p0, i0, z0, g0⟩ := layout_start aitRegs (aitPieces c₁ c₂) x
  have hcode : CodeAt (aitProg c₁ c₂) (A 0) (aitStart A (A 0)) := codeAt_ait c₁ c₂ 0 (by omega)
  have hA0 : A 0 = aitRegs := rfl
  set u1 := (u0.put regE (Config.val u0 (.const 260))).adv
  have r1 : Reach (aitProg c₁ c₂) u0 u1 := Reach.at hcode (j := 0) rfl (by simp [hA0, p0])
    (exec_set _ _ _ _) (Reach.refl _ _)
  have r2 := jmpTo_run (M := regM) (v := A pLoop) (codeAt_right hcode rfl) (c := u1)
    (by simp [u1, p0, hA0]) (by simp [u1, z0]) (addrs_lt aitRegs (lenOK_ait c₁ c₂) pLoop)
  refine ⟨_, r0.trans (r1.trans (Reach.of_reach1 r2)), rfl, by simp [u1, i0],
    by simp [u1, z0], ?_, ?_, ?_, ?_⟩ <;> simp only [get_mk, u1] <;> regs
  · exact g0 1
  · exact g0 2
  · exact g0 3
  · rw [enc_num_nil]

variable {s : ℕ →. ℕ} {C : Word →. ℕ}

/-- The search on `p`: it never halts when `s (num p)` is undefined, and otherwise reaches the
test with its result. -/
theorem loop_search (h₁ : ∀ n, c₁.eval [n] = pure <$> s n) {u : Config} {p rest : Word}
    (hu : AtLoop (addrs aitRegs (aitPieces c₁ c₂)) u p rest) :
    (¬ (s (num p)).Dom → ∀ n, run (aitProg c₁ c₂) n u ≠ .halt) ∧
    ∀ m ∈ s (num p), ∃ u', Reach (aitProg c₁ c₂) u u' ∧
      AtTest (addrs aitRegs (aitPieces c₁ c₂)) u' p rest m :=
  call_run h₁ (compiled₁ c₁ c₂) (codeAt_ait c₁ c₂ pLoop (by omega)) hu.1 hu.2

/-- The search returned `0`: run the machine for `C ∘ pre` on `num p`. -/
theorem test_zero (h₂ : ∀ n, c₂.eval [n] = pure <$> C (pre n)) {u : Config} {p rest : Word}
    (hu : AtTest (addrs aitRegs (aitPieces c₁ c₂)) u p rest 0) :
    (¬ (C p).Dom → ∀ n, run (aitProg c₁ c₂) n u ≠ .halt) ∧
    ∀ v ∈ C p, ∃ u', Reach (aitProg c₁ c₂) u u' ∧
      u'.pc = addrs aitRegs (aitPieces c₁ c₂) (aitPieces c₁ c₂).length ∧ u'.input = rest ∧
      u'.get 0 = v := by
  obtain ⟨hpc, h0, hu⟩ := hu
  have hcode := codeAt_test c₁ c₂
  set A := addrs aitRegs (aitPieces c₁ c₂)
  set u1 := (u.put regM (Config.val u (.const (A pFound)))).adv
  have g1 : u1.get regM = A pFound := by
    simp only [u1, get_adv, val_const]; exact get_put_self (by rw [hu.2.1]; omega)
  have hj : exec (aitProg c₁ c₂) (.eq 0 (.const 2) regM) u1 = .next { u1 with pc := A pFound } := by
    rw [← g1]
    exact exec_eq_jump _ (x := .const 2) (by simp only [u1]; regs; rw [h0, outVal_zero])
      (by rw [g1]; exact addrs_lt aitRegs (lenOK_ait c₁ c₂) pFound)
  have r0 : Reach (aitProg c₁ c₂) u { u1 with pc := A pFound } :=
    Reach.at hcode (j := 0) rfl (by simp [hpc]) (exec_set _ _ _ _) <|
      Reach.at hcode (j := 1) rfl (by simp [hpc]) hj (Reach.refl _ _)
  have hcl : Clean { u1 with pc := A pFound } p rest := by
    obtain ⟨hin, hsz, h1, h2, h3, h4⟩ := hu
    refine ⟨by simp [u1, hin], by simp [u1, hsz], ?_, ?_, ?_, ?_⟩ <;> simp only [get_mk, u1] <;>
      regs <;> assumption
  obtain ⟨hd, hv⟩ := call_run h₂ (compiled₂ c₁ c₂) (codeAt_ait c₁ c₂ pFound (by omega))
    (u := { u1 with pc := A pFound }) rfl hcl
  rw [pre_num] at hd hv
  refine ⟨fun hnd => run_ne_halt_of_next r0.choose_spec (hd hnd), fun v hv' => ?_⟩
  obtain ⟨u', r1, pc1, g0, hin, hsz, -⟩ := hv v hv'
  have hlt := addrs_lt aitRegs (lenOK_ait c₁ c₂) (aitPieces c₁ c₂).length
  rw [addrs_ait_end] at hlt
  obtain ⟨u'', r2, pc2, i2, g2⟩ := aitOut_run (codeAt_out c₁ c₂) hlt pc1 hsz g0
  exact ⟨u'', r0.trans (r1.trans r2), by rw [pc2]; exact (addrs_ait_end c₁ c₂).symm,
    by rw [i2, hin], g2⟩

/-- The search returned `m ≠ 0`: read one more bit. -/
theorem test_more {u : Config} {p rest : Word} {m : ℕ} (hm : m ≠ 0)
    (hu : AtTest (addrs aitRegs (aitPieces c₁ c₂)) u p rest m) :
    (rest = [] → ∀ n, run (aitProg c₁ c₂) n u ≠ .halt) ∧
    ∀ b rest', rest = b :: rest' → ∃ u', Reach (aitProg c₁ c₂) u u' ∧
      AtLoop (addrs aitRegs (aitPieces c₁ c₂)) u' (p ++ [b]) rest' := by
  obtain ⟨hpc, h0, hin, hsz, h1, h2, h3, h4⟩ := hu
  have hcode := codeAt_test c₁ c₂
  set A := addrs aitRegs (aitPieces c₁ c₂)
  set u1 := (u.put regM (Config.val u (.const (A pFound)))).adv
  have hne : u1.get 0 ≠ Config.val u1 (.const 2) := by
    simp only [u1]; regs; rw [h0]; exact outVal_ne_two hm
  have r0 : Reach (aitProg c₁ c₂) u u1.adv :=
    Reach.at hcode (j := 0) rfl (by simp [hpc]) (exec_set _ _ _ _) <|
      Reach.at hcode (j := 1) rfl (by simp [hpc]) (exec_eq_next _ hne) (Reach.refl _ _)
  have s2 := step_at hcode (j := 2) rfl (c := u1.adv) (by simp [u1, hpc])
  have hin1 : u1.input = rest := by simp [u1, hin]
  refine ⟨fun hr => run_ne_halt_of_next r0.choose_spec (run_ne_halt_of_final (n := 1)
    (by simp [run, s2, exec, hin1, hr]) (.inr rfl)), fun b rest' hr => ?_⟩
  set u2 : Config := { (u1.adv.put regF b.toNat).adv with input := rest' }
  have s2' : U2.step (aitProg c₁ c₂) u1.adv = .next u2 := by
    rw [s2]; simp [exec, hin1, hr, u2]
  set u3 := (u2.put regM (Config.val u2 (.const (A pPush1)))).adv
  have g3 : u3.get regM = A pPush1 := by simp only [u3, u2, u1]; regs
  have g35 : u3.get regF = b.toNat := by simp only [u3, u2, u1]; regs
  have gr : ∀ r, r ≠ regF → r ≠ regM → u3.get r = u.get r := fun r h5 h6 => by
    simp only [u3, u2, u1]; regs
  have z3 : u3.regs.size = aitRegs := by simp [u3, u2, u1, hsz]
  have i3 : u3.input = rest' := by simp [u3, u2]
  have hp3 : u3.pc = A pTest + 4 := by simp [u3, u2, u1, hpc]
  set q := if b then A pPush1 else A pPush0
  have r1 : Reach (aitProg c₁ c₂) u2 ⟨q, u3.regs, u3.input⟩ := by
    refine Reach.at hcode (j := 3) rfl (by simp [u2, u1, hpc]) (exec_set _ _ _ _) ?_
    cases b
    · refine Reach.at hcode (j := 4) rfl (by simp [u2, u1, hpc]) (exec_eq_next _ ?_) ?_
      · rw [g35]; simp
      · have : u3.adv = ⟨q, u3.regs, u3.input⟩ := by
          simp [q, Config.adv, hp3, A, addrs_ait_push0]
        rw [← this]; exact Reach.refl _ _
    · have hj := exec_eq_jump (aitProg c₁ c₂) (r := regF) (x := .const 1) (t := regM) (c := u3)
        (by rw [g35]; rfl) (by rw [g3]; exact addrs_lt aitRegs (lenOK_ait c₁ c₂) pPush1)
      rw [g3] at hj
      exact Reach.at hcode (j := 4) rfl (by simp [u2, u1, hpc]) hj (Reach.refl _ _)
  obtain ⟨u4, r4, p4, i4, z4, g44, k4⟩ := pushBit_run (codeAt_push c₁ c₂ b)
    (addrs_lt aitRegs (lenOK_ait c₁ c₂) pLoop) (u := ⟨q, u3.regs, u3.input⟩) rfl z3
  refine ⟨u4, r0.trans (Reach.step s2' (r1.trans r4)), p4, by rw [i4]; exact i3, z4, ?_,
    ?_, ?_, ?_⟩
  · rw [k4 1 (by omega) (by omega), get_mk, gr 1 (by omega) (by omega), h1]
  · rw [k4 2 (by omega) (by omega), get_mk, gr 2 (by omega) (by omega), h2]
  · rw [k4 3 (by omega) (by omega), get_mk, gr 3 (by omega) (by omega), h3]
  · rw [g44, get_mk, gr regE (by omega) (by omega), h4, enc_num, Nat.mod_eq_of_lt (symΓ_lt _)]

/-- The final `%`: it halts exactly when all the data has been read. -/
theorem final_step {u : Config}
    (hpc : u.pc = addrs aitRegs (aitPieces c₁ c₂) (aitPieces c₁ c₂).length) :
    U2.step (aitProg c₁ c₂) u = if u.input = [] then .halt else .fatal := by
  simp only [U2.step, hpc, aitProg, layout_halt aitRegs (lenOK_ait c₁ c₂), exec]

/-- One round of the loop, having read `p` with `rest` to come. If `C p` is defined, U2 reaches
the final `%` with its value in `a`. If not, U2 never halts when no extension of `p` is in the
domain or no data is left, and otherwise it reads one more bit and loops. -/
theorem loop_step (h₁ : ∀ n, c₁.eval [n] = pure <$> s n)
    (h₂ : ∀ n, c₂.eval [n] = pure <$> C (pre n)) (hs : DomSearch C s) {u : Config}
    {p rest : Word} (hu : AtLoop (addrs aitRegs (aitPieces c₁ c₂)) u p rest) :
    (∀ v ∈ C p, ∃ u', Reach (aitProg c₁ c₂) u u' ∧
      u'.pc = addrs aitRegs (aitPieces c₁ c₂) (aitPieces c₁ c₂).length ∧ u'.input = rest ∧
      u'.get 0 = v) ∧
    (¬ (C p).Dom → (rest = [] ∨ ¬ ∃ w, (C (p ++ w)).Dom) →
      ∀ n, run (aitProg c₁ c₂) n u ≠ .halt) ∧
    (¬ (C p).Dom → (∃ w, (C (p ++ w)).Dom) → ∀ b rest', rest = b :: rest' →
      ∃ u', Reach (aitProg c₁ c₂) u u' ∧
        AtLoop (addrs aitRegs (aitPieces c₁ c₂)) u' (p ++ [b]) rest') := by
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
      exact run_ne_halt_of_next r1.choose_spec ((test_more (mt (hzero m hm).1 hnd) hu1).1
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
    ∀ rest p u, AtLoop (addrs aitRegs (aitPieces c₁ c₂)) u p rest →
      (∀ v ∈ C (p ++ rest), ∃ u', Reach (aitProg c₁ c₂) u u' ∧
        U2.step (aitProg c₁ c₂) u' = .halt ∧ u'.get 0 = v) ∧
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
    have ih' : ∀ u', AtLoop (addrs aitRegs (aitPieces c₁ c₂)) u' (p ++ [b]) rest → _ :=
      fun u' h => by simpa using ih (p ++ [b]) u' h
    refine ⟨fun v hv => ?_, fun hnd => ?_⟩
    · have hd := Part.dom_iff_mem.2 ⟨v, hv⟩
      obtain ⟨u2, r2, hu2⟩ := hmore (hpd hd) ⟨_, hd⟩ b rest rfl
      obtain ⟨u3, r3, h3⟩ := (ih' u2 hu2).1 v hv
      exact ⟨u3, r2.trans r3, h3⟩
    · by_cases hp : (C p).Dom
      · obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 hp
        obtain ⟨u', r, pc', in', -⟩ := hfin v hv
        exact run_ne_halt_of_next r.choose_spec (run_ne_halt_of_final (n := 1)
          (by simp [run, final_step pc', in']) (.inl rfl))
      by_cases hw : ∃ w, (C (p ++ w)).Dom
      · obtain ⟨u2, r2, hu2⟩ := hmore hp hw b rest rfl
        exact run_ne_halt_of_next r2.choose_spec ((ih' u2 hu2).2 hnd)
      · exact hnh hp (.inr hw)

end Run

/-- The program for search code `c₁` and output code `c₂`, on data `x`. -/
theorem aitProg_spec {c₁ c₂ : ToPartrec.Code} {s : ℕ →. ℕ} {C : Word →. ℕ}
    (h₁ : ∀ n, c₁.eval [n] = pure <$> s n) (h₂ : ∀ n, c₂.eval [n] = pure <$> C (pre n))
    (hpf : PrefixFree fun x => (C x).Dom) (hs : DomSearch C s) (x : Word) :
    (Halts ((aitProg c₁ c₂).render.toBits ++ x) ↔ (C x).Dom) ∧
      ∀ v ∈ C x, HaltsWith ((aitProg c₁ c₂).render.toBits ++ x) v := by
  have hdec := decode_render _ (aitProg_WF c₁ c₂) x
  obtain ⟨u, ⟨j, hj⟩, hu⟩ := ait_start (c₁ := c₁) (c₂ := c₂) x
  obtain ⟨hv, hnd⟩ := from_loop h₁ h₂ hpf hs x [] u hu
  simp only [List.nil_append] at hv hnd
  have hout : ∀ v ∈ C x, HaltsWith ((aitProg c₁ c₂).render.toBits ++ x) v := by
    intro v hvx
    obtain ⟨u', ⟨k, hk⟩, hs', hg⟩ := hv v hvx
    exact ⟨_, _, hdec, j + k, u', by rw [run_add, hj]; exact hk, hs', hg⟩
  refine ⟨⟨fun hh => ?_, fun hd => ?_⟩, hout⟩
  · by_contra hnd'
    obtain ⟨P, d, hd, k, hk⟩ := hh
    rw [hdec] at hd
    cases hd
    exact run_ne_halt_of_next hj (hnd hnd') k hk
  · obtain ⟨v, hvx⟩ := Part.dom_iff_mem.1 hd
    exact (hout v hvx).halts

/-! ## Universality -/

/-- For every partial computable `C` with a prefix-free domain there is a U2 text `σ` such that
U2 halts on `σ` followed by `x` exactly when `C x` is defined, and then register `a` holds
`C x`. -/
theorem U2_ait_haltsWith (C : Word →. ℕ) (hC : Partrec C)
    (hpf : PrefixFree fun x => (C x).Dom) :
    ∃ σ : Text, ∀ x : Word,
      (Halts (σ.toBits ++ x) ↔ (C x).Dom) ∧ ∀ m ∈ C x, HaltsWith (σ.toBits ++ x) m := by
  obtain ⟨s, hsp, hs⟩ := exists_domSearch hC hpf
  have hg : Partrec fun N => C (pre N) := hC.comp pre_computable
  obtain ⟨c₁, hc₁⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 hsp)
  obtain ⟨c₂, hc₂⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 hg)
  exact ⟨(aitProg c₁ c₂).render, aitProg_spec (fun n => hc₁ ⟨[n], rfl⟩)
    (fun n => hc₂ ⟨[n], rfl⟩) hpf hs⟩

/-- **U2 is universal for prefix-free machines.** For every partial computable `C` with a
prefix-free domain there is a U2 text `σ` with `Uf (σ.toBits ++ x) = C x` for every `x`. -/
theorem U2_ait_universal (C : Word →. ℕ) (hC : Partrec C)
    (hpf : PrefixFree fun x => (C x).Dom) : ∃ σ : Text, ∀ x : Word, Uf (σ.toBits ++ x) = C x := by
  obtain ⟨σ, hσ⟩ := U2_ait_haltsWith C hC hpf
  exact ⟨σ, fun x => Uf_eq_of (hσ x).1 (hσ x).2⟩

/-! ## Complexity -/

/-- **Invariance.** For every partial computable `C` with a prefix-free domain, there is a U2
text `σ` with `K_{U2}(y) ≤ K_C(y) + 4·|σ|` for every `y`. -/
theorem U2_K_invariance (C : Word →. ℕ) (hC : Partrec C) (hpf : PrefixFree fun x => (C x).Dom) :
    ∃ σ : Text, ∀ y, K Uf y ≤ K C y + 4 * σ.length := by
  obtain ⟨σ, hσ⟩ := U2_ait_universal C hC hpf
  exact ⟨σ, fun y => by simpa [U2.length_toBits] using K_le_of_prefix _ hσ y⟩

end Chaitin.U2.Universal
