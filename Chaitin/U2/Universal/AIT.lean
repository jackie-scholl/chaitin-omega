module

public import Chaitin.Computability.Complexity
public import Chaitin.Computability.Search
public import Chaitin.U2.Uf
public import Chaitin.U2.Universal.Partrec

/-!
# U2 is universal for prefix-free machines

For every partial computable `C : Word →. ℕ` with a prefix-free domain there is a U2 text `σ`
such that U2, on `σ` followed by any data `x`, halts exactly when `C x` is defined, and then
register `a` holds `C x` (`ait_haltsWith`), that is, `Uf (σ.toBits ++ x) = C x`
(`ait_universal`). So `K_{U2}(y) ≤ K_C(y) + 4·|σ|` (`K_invariance`).

The program keeps the prefix `p` read so far in register `e`, as the stack
`trList [prefixNum p]`, and loops:

1. copy `e` to `a` and run the compiled domain search on `prefixNum p` (`exists_domSearch`); it
   stops at the test piece, with `outVal m` in `a`;
2. if `m = 0` (that is, `a = 2`), `p` is in the domain of `C`: copy `e` to `a` and run the
   compiled machine for `C ∘ prefixOfNum` on `prefixNum p`, which stops at `aitOut` with
   `outVal v` in `a`; `aitOut` turns it into `v` and falls through to the final `%`;
3. otherwise read one bit `b` into `f` with `!f`, push it on `e` (giving `prefixNum (p ++ [b])`)
   and loop.

| piece | code | role |
|---|---|---|
| 0 | `&e,260`, jump to piece 1 | `e := trList [prefixNum []]` |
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

@[expose] public section

namespace Chaitin.U2.Universal

open InformationTheory (IsPrefixFree)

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

/-- Piece 0: `e := trList [prefixNum []]`, then the loop. -/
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

/-- The digit test of `outLoop`: on the digit `2`, jump to `exit`; on `3`, jump to `next`; on
`4`, `e := e + f`, falling through to `next`. -/
def outTest (exit next : ℕ) : List Instr :=
  [.set regM (.const exit), .eq (regM + 3) (.const 2) regM,
    .set regM (.const next), .eq (regM + 3) (.const 3) regM,
    .add regE (.reg regF)]

@[simp] theorem length_outTest (exit next : ℕ) : (outTest exit next).length = 5 := rfl

/-- `f := 2 f` and `a := Q`, in the output loop. -/
def outDbl : List Instr := [.add regF (.reg regF), .set 0 (.reg (regM + 2))]

/-- The label of the digit test in the output loop at `q`. -/
def outTestAt (q : ℕ) : ℕ := q + (divmod regM q 0).length

/-- The label of `outDbl` in the output loop at `q`. -/
def outDblAt (q : ℕ) : ℕ := outTestAt q + (outTest 0 0).length

/-- The label of the jump back in the output loop at `q`. -/
def outJmpAt (q : ℕ) : ℕ := outDblAt q + outDbl.length

/-- The output loop of `aitOut` at label `q`: `divmod` of `a`, the digit test, then `f := 2 f`,
`a := Q` and loop. -/
def outLoop (q exit : ℕ) : List Instr :=
  divmod regM q 0 ++ outTest exit (outDblAt q) ++ outDbl ++ jmpTo regM q

@[simp] theorem length_outLoop (q exit : ℕ) : (outLoop q exit).length = 24 := rfl

/-- The start of `aitOut`: `e := 0` and `f := 1`. -/
def outInit : List Instr := [.set regE (.const 0), .set regF (.const 1)]

/-- The label of the output loop in `aitOut` at `p`. -/
def outLoopAt (p : ℕ) : ℕ := p + outInit.length

/-- The label of the last instruction of `aitOut` at `p`. -/
def outLastAt (p : ℕ) : ℕ := outLoopAt p + (outLoop 0 0).length

/-- The last piece, falling through to the final `%`: turn `outVal m` in `a` into `m`. With
`e := 0` and `f := 1`, `outLoop` adds `f` to `e` for each digit `4` while doubling `f`, up to
the digit `2`; then `a := e`. -/
def aitOut : Piece := fun _ p =>
  outInit ++ outLoop (outLoopAt p) (outLastAt p) ++ [.set 0 (.reg regE)]

theorem outLastAt_succ (p : ℕ) : outLastAt p + 1 = p + plen aitOut := rfl

/-- The search machine: blocks from `pBlocks`, stopping at the test. -/
def spec₁ (c₁ : ToPartrec.Code) : Spec K' Γ' Λ' (Option Γ') :=
  specAt c₁ pBlocks pTest

/-- The index of `aitOut`, after the blocks of both machines. -/
def pOut (c₁ c₂ : ToPartrec.Code) : ℕ := pBlocks + nblk c₁ + nblk c₂

/-- The output machine: blocks after the search's, stopping at `aitOut`. -/
def spec₂ (c₁ c₂ : ToPartrec.Code) : Spec K' Γ' Λ' (Option Γ') :=
  specAt c₂ (pBlocks + nblk c₁) (pOut c₁ c₂)

/-- Pieces 0–5. -/
def aitHead (c₁ c₂ : ToPartrec.Code) : List Piece :=
  [aitStart, aitCall ((spec₁ c₁).blk (trNormal c₁ Cont'.halt) none), aitTest, pushBit 3,
    pushBit 4, aitCall ((spec₂ c₁ c₂).blk (trNormal c₂ Cont'.halt) none)]

/-- The loop: pieces 0–5, the blocks of the two machines, then `aitOut`. -/
def aitPieces (c₁ c₂ : ToPartrec.Code) : List Piece :=
  aitHead c₁ c₂ ++ blocks (spec₁ c₁) regM tr ++ blocks (spec₂ c₁ c₂) regM tr ++ [aitOut]

/-- The U2 program for search code `c₁` and output code `c₂`, with `aitRegs` registers. -/
def aitProg (c₁ c₂ : ToPartrec.Code) : Program := layout aitRegs (aitPieces c₁ c₂)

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
    | exact List.all_eq_true.1 (by simp [aitStart, aitCall, aitTest, pushBit, aitOut, outInit,
        outLoop, outDbl, outTest, divmod, divInit, divStep, divCarry, dbl7, jmpTo, Instr.ok,
        Arg.ok])

theorem compiled₁ :
    Compiled (spec₁ c₁) regM tr (aitProg c₁ c₂) (addrs aitRegs (aitPieces c₁ c₂)) := by
  have h := compiled_layout (S := spec₁ c₁) (M := regM) (TM := tr) (specAt_valid c₁ _ _)
    aitRegs (aitHead c₁ c₂) (blocks (spec₂ c₁ c₂) regM tr ++ [aitOut]) rfl
    (by simpa [aitPieces] using lenOK_ait c₁ c₂)
  simpa [aitProg, aitPieces] using h

theorem compiled₂ :
    Compiled (spec₂ c₁ c₂) regM tr (aitProg c₁ c₂) (addrs aitRegs (aitPieces c₁ c₂)) := by
  have h := compiled_layout (S := spec₂ c₁ c₂) (M := regM) (TM := tr) (specAt_valid c₂ _ _)
    aitRegs (aitHead c₁ c₂ ++ blocks (spec₁ c₁) regM tr) [aitOut]
    (by simp only [List.length_append, blocks, length_blocksOf_specAt, spec₁]; rfl)
    (by simpa [aitPieces] using lenOK_ait c₁ c₂)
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

/-- The test falls through to `pPush0`. -/
theorem addrs_ait_push0 :
    addrs aitRegs (aitPieces c₁ c₂) pPush0 = addrs aitRegs (aitPieces c₁ c₂) pTest + plen aitTest :=
  addrs_succ aitRegs _ pTest (by rw [length_aitPieces, pOut]; omega)

theorem getElem_aitPieces_out :
    (aitPieces c₁ c₂)[pOut c₁ c₂]'(by rw [length_aitPieces]; omega) = aitOut := by
  simp only [aitPieces]
  rw [List.getElem_append_right (by rw [length_before_out])]
  simp

theorem codeAt_out :
    CodeAt (aitProg c₁ c₂) (addrs aitRegs (aitPieces c₁ c₂) (pOut c₁ c₂))
      (aitOut (addrs aitRegs (aitPieces c₁ c₂))
        (addrs aitRegs (aitPieces c₁ c₂) (pOut c₁ c₂))) := by
  have h := codeAt_layout aitRegs (lenOK_ait c₁ c₂) (pOut c₁ c₂)
    (by rw [length_aitPieces]; omega)
  rwa [getElem_aitPieces_out] at h

/-- `aitOut` falls through to the final `%`. -/
theorem addrs_ait_end :
    addrs aitRegs (aitPieces c₁ c₂) (aitPieces c₁ c₂).length =
      addrs aitRegs (aitPieces c₁ c₂) (pOut c₁ c₂) + plen aitOut := by
  rw [length_aitPieces, addrs_succ aitRegs _ _ (by rw [length_aitPieces]; omega),
    getElem_aitPieces_out]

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
  have hd : CodeAt P q (divmod regM q 0) := h.left.left.left
  have ht : CodeAt P (outTestAt q) (outTest exit (outDblAt q)) := codeAt_right h.left.left rfl
  have hb : CodeAt P (outDblAt q) outDbl := codeAt_right h.left rfl
  have hj : CodeAt P (outJmpAt q) (jmpTo regM q) := codeAt_right h rfl
  have hq : outJmpAt q + 1 < P.body.size := hj.lt_size (j := 1) (by simp [jmpTo])
  have l1 : outTestAt q = q + (divmod regM q 0).length := rfl
  have l2 : outDblAt q = outTestAt q + (outTest 0 0).length := rfl
  have l3 : outJmpAt q = outDblAt q + outDbl.length := rfl
  intro l
  induction l with
  | nil =>
    intro c hpc hsz h0
    obtain ⟨c1, r1, ho⟩ := divmod_run hd (by omega) (by omega) hpc (by omega)
    have hD : c1.get (regM + 3) = 2 := by rw [ho.digit, h0]; rfl
    have hz := ho.agree.size
    refine ⟨_, (r1.trans (jmpIf_yes (ht.slice 0 rfl) ho.pc
      (by omega) (by regs; exact hD) hex)).to_reflTransGen, rfl, ho.agree.input,
      by simp [hz, hsz], ?_⟩
    simp only [Config.get_mk]; regs
    rw [ho.get_lt (by omega)]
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
    have hE : c1.get regE = c.get regE := ho.get_lt (by omega)
    have hF : c1.get regF = c.get regF := ho.get_lt (by omega)
    have hz := ho.agree.size
    have r2 := jmpIf_no (ht.slice 0 rfl) ho.pc (by regs; rw [hD]; cases b <;> simp)
    set c2 : Config := { c1.put regM exit with pc := outTestAt q + 0 + 2 }
    -- the test of the digit `3`: both ways reach the doubling of `f`, with `e` increased by `f`
    -- exactly when the digit is `4`
    obtain ⟨c3, r3, p3, e3, a3⟩ : ∃ c3, Reach P c2 c3 ∧ c3.pc = outDblAt q ∧
        c3.get regE = c.get regE + (if b then c.get regF else 0) ∧
        Agree c1 c3 fun r => r = regE ∨ r = regM := by
      have g9 : ∀ t, (c2.put regM t).get (regM + 3) = if b then 4 else 3 := fun t => by
        simp only [c2]; regs; exact hD
      cases b with
      | false =>
        refine ⟨_, (jmpIf_yes (ht.slice 2 rfl) rfl (by simp [c2]; omega)
          (by rw [g9]; rfl) (by omega)).to_reflTransGen, rfl, ?_,
          ⟨rfl, by simp [c2], fun r hr => ?_⟩⟩
        · simp only [Config.get_mk, c2]; regs; simp [hE]
        · simp only [Config.get_mk, c2]; regs
      | true =>
        have r := jmpIf_no (ht.slice 2 rfl) (c := c2) rfl (by rw [g9]; simp)
        refine ⟨_, r.to_reflTransGen.trans
          (straight_run (is := [.add regE (.reg regF)]) (ht.slice 4 rfl) rfl rfl), by simp [l2], ?_,
          ⟨by simp [c2], by simp [c2], fun r hr => ?_⟩⟩
        · simp only [c2]; regs; simp [hE, hF]
        · simp only [c2]; regs
    set c4 := execStraight [.add regF (.reg regF), .set 0 (.reg (regM + 2))] c3
    have r4 : Reach P c3 c4 := straight_run hb rfl p3
    have z3 : c3.regs.size = aitRegs := by rw [a3.size, hz, hsz]
    have r5 := jmpTo_run hj (c := c4) (by simp [c4, p3, l3, outDbl]) (by simp [c4, z3]) (by omega)
    obtain ⟨c', r6, p6, i6, z6, e6⟩ := ih { c4.put regM q with pc := q } rfl
      (by simp [c4, z3])
      (by simp only [Config.get_mk, c4]; regs; rw [a3.get (regM + 2) (by omega), hQ])
    refine ⟨c', (r1.trans r2).to_reflTransGen.trans
      (r3.trans (r4.trans (r5.to_reflTransGen.trans r6))), p6,
      by rw [i6]; simp [c4, a3.input, ho.agree.input], z6, ?_⟩
    rw [e6]
    simp only [Config.get_mk, c4]; regs
    rw [e3, a3.get regF (by omega), hF]
    cases b <;> simp only [ofBits, List.foldr_cons, Bool.toNat_true, Bool.toNat_false,
      Bool.false_eq_true, ↓reduceIte] <;> ring

/-- `aitOut` at `p` turns `outVal m` in `a` into `m`, and falls through to `p + plen aitOut`. -/
theorem aitOut_run {P : Program} {A : ℕ → ℕ} {p : ℕ} (h : CodeAt P p (aitOut A p))
    {c : Config} (hpc : c.pc = p) (hz : c.regs.size = aitRegs) {m : ℕ} (h0 : c.get 0 = outVal m) :
    ∃ c', Reach P c c' ∧ c'.pc = p + plen aitOut ∧ c'.input = c.input ∧ c'.get 0 = m := by
  have hl : CodeAt P (outLastAt p) [.set 0 (.reg regE)] := codeAt_right h rfl
  have r1 := straight_run h.left.left (by rfl) hpc
  set c1 := execStraight outInit c
  obtain ⟨c2, r2, p2, i2, z2, e2⟩ :=
    outLoop_run (codeAt_right h.left rfl) (hl.lt_size (j := 0) (by simp)) m.bits c1
    (by simp [c1, hpc, outInit, outLoopAt]) (by simp [c1, hz, outInit])
    (by simp only [c1, outInit]; regs; rw [h0, outVal_eq])
  have g : c1.get regE = 0 ∧ c1.get regF = 1 := by simp only [c1, outInit]; regs; simp
  refine ⟨_, r1.trans (r2.trans (Reach.at hl (j := 0) rfl p2 (exec_set _ _ _ _)
    (.refl))), by simpa [p2] using outLastAt_succ p, by simp [i2, c1, outInit], ?_⟩
  regs
  rw [e2, g.1, g.2, ofBits_bits]; simp

/-! ## Runs of the program -/

/-- Registers `b c d` are empty, `e` holds `trList [prefixNum p]` for the prefix `p` read so far,
and `rest` is still to read. -/
structure Clean (u : Config) (p rest : Word) : Prop where
  input : u.input = rest
  size : u.regs.size = aitRegs
  get_b : u.get 1 = 0
  get_c : u.get 2 = 0
  get_d : u.get 3 = 0
  get_e : u.get regE = enc symΓ (trList [prefixNum p])

/-- `Clean` survives changes to `a` and to the registers from `f` on. -/
theorem Clean.of_agree {u u' : Config} {p rest : Word} (hu : Clean u p rest)
    (hA : Agree u u' fun r => r = 0 ∨ regF ≤ r) : Clean u' p rest :=
  ⟨hA.input.trans hu.input, hA.size.trans hu.size, (hA.get 1 (by omega)).trans hu.get_b,
    (hA.get 2 (by omega)).trans hu.get_c, (hA.get 3 (by omega)).trans hu.get_d,
    (hA.get regE (by omega)).trans hu.get_e⟩

/-- At the loop (piece 1). -/
def AtLoop (A : ℕ → ℕ) (u : Config) (p rest : Word) : Prop := u.pc = A pLoop ∧ Clean u p rest

/-- At the test (piece 2), after the search on `p` returned `m`. -/
def AtTest (A : ℕ → ℕ) (u : Config) (p rest : Word) (m : ℕ) : Prop :=
  u.pc = A pTest ∧ u.get 0 = outVal m ∧ Clean u p rest

/-- Copy `e` to `a` and run the machine for `g` on `prefixNum p`: it never halts when
`g (prefixNum p)` is undefined, and otherwise stops at piece `onHalt` with `outVal` of its value
in `a`. -/
theorem call_run {c : ToPartrec.Code} {g : ℕ →. ℕ} (hc : ∀ n, c.eval [n] = pure <$> g n)
    {base onHalt : ℕ} {P : Program} {A : ℕ → ℕ} (hC : Compiled (specAt c base onHalt) regM tr P A)
    {q : ℕ} (hcode : CodeAt P q
      (aitCall ((specAt c base onHalt).blk (trNormal c Cont'.halt) none) A q))
    {u : Config} {p rest : Word} (hpc : u.pc = q) (hu : Clean u p rest) :
    (¬ (g (prefixNum p)).Dom → ∀ n, run P n u ≠ .halt) ∧
    ∀ m ∈ g (prefixNum p), ∃ u', Reach P u u' ∧ u'.pc = A onHalt ∧ u'.get 0 = outVal m ∧
      Clean u' p rest := by
  set k := (specAt c base onHalt).blk (trNormal c Cont'.halt) none
  set u1 := execStraight [.set 0 (.reg regE)] u
  have r1 : Reach P u u1 := straight_run hcode.left rfl hpc
  have r2 := jmpTo_run (M := regM) (v := A k) (codeAt_right hcode rfl) (c := u1)
    (by simp [u1, hpc]) (by simp [u1, hu.size]) (hC.blk_lt _ _)
  set u2 : Config := { u1.put regM (A k) with pc := A k }
  have hu2 : Clean u2 p rest := hu.of_agree ⟨by simp [u2, u1], by simp [u2, u1], fun r hr => by
    simp only [u2, u1, Config.get_mk]; regs⟩
  have g0 : u2.get 0 = u.get regE := by have := hu.size; simp only [u2, u1, Config.get_mk]; regs
  obtain ⟨hd, hv⟩ := machine_run hc (M := regM) (by omega) hC (u := u2) (n := prefixNum p) rfl
    (by rw [hu2.size]; omega) (by rw [g0, hu.get_e]) hu2.get_b hu2.get_c hu2.get_d
  have r12 : Reach P u u2 := r1.trans (r2.to_reflTransGen)
  refine ⟨fun hnd => run_ne_halt_of_next (reach_iff_run.1 r12).choose_spec (hd hnd), fun m hm => ?_⟩
  obtain ⟨u', r3, ho⟩ := hv m hm
  exact ⟨u', r12.trans r3, ho.pc, ho.get_a, ho.input.trans hu2.input, ho.size.trans hu2.size,
    ho.get_b, ho.get_c, ho.get_d, (ho.get_high regE (by omega) (by omega)).trans hu2.get_e⟩

/-- Push the digit `s` on `e` and jump to the loop. -/
theorem pushBit_run {P : Program} {A : ℕ → ℕ} {q s : ℕ} (h : CodeAt P q (pushBit s A q))
    (hA : A pLoop < P.body.size) {u : Config} (hpc : u.pc = q) (hsz : u.regs.size = aitRegs) :
    ∃ u', Reach P u u' ∧ u'.pc = A pLoop ∧ u'.get regE = u.get regE * 128 + s ∧
      Agree u u' fun r => r = regE ∨ r = regM := by
  have h' : CodeAt P q ((dbl7 regE ++ [.add regE (.const s)]) ++ jmpTo regM (A 1)) := by
    simpa [pushBit] using h
  set u1 := execStraight (dbl7 regE ++ [.add regE (.const s)]) u
  have r1 := straight_run h'.left (by simp [dbl7, Instr.straight]) hpc
  have r2 := jmpTo_run (codeAt_right h' rfl) (c := u1) (by simp [u1, hpc, dbl7])
    (by simp [u1, hsz]) hA
  refine ⟨_, r1.trans (r2.to_reflTransGen), rfl, ?_, ⟨by simp [u1], by simp [u1],
    fun r hr => ?_⟩⟩ <;> simp only [Config.get_mk, u1] <;> regs
  · rw [dbl7, get_execStraight_dbl (c := u) 7 (by omega)]; simp
  · rw [dbl7, get_execStraight_dbl (c := u) 7 (by omega)]; simp only [not_or] at hr; simp [hr.1]

section Run

variable {c₁ c₂ : ToPartrec.Code}

theorem ait_start (x : Word) :
    ∃ u, Reach (aitProg c₁ c₂) ((aitProg c₁ c₂).start x) u ∧
      AtLoop (addrs aitRegs (aitPieces c₁ c₂)) u [] x := by
  set A := addrs aitRegs (aitPieces c₁ c₂)
  obtain ⟨u0, r0, p0, i0, z0, g0⟩ := layout_start aitRegs (aitPieces c₁ c₂) x
  have hcode : CodeAt (aitProg c₁ c₂) (A 0) (aitStart A (A 0)) := codeAt_ait c₁ c₂ 0 (by omega)
  set u1 := execStraight [.set regE (.const 260)] u0
  have r1 : Reach (aitProg c₁ c₂) u0 u1 := straight_run hcode.left rfl p0
  have r2 := jmpTo_run (codeAt_right hcode rfl) (c := u1) (by simp [u1, p0, A, addrs])
    (by simp [u1, z0]) (addrs_lt aitRegs (lenOK_ait c₁ c₂) pLoop)
  refine ⟨_, r0.trans (r1.trans (r2.to_reflTransGen)), rfl, by simp [u1, i0],
    by simp [u1, z0], ?_, ?_, ?_, ?_⟩ <;> simp only [Config.get_mk, u1] <;> regs
  · exact g0 1
  · exact g0 2
  · exact g0 3
  · rw [enc_prefixNum_nil]

variable {s : ℕ →. ℕ} {C : Word →. ℕ}

/-- The search on `p`: it never halts when `s (prefixNum p)` is undefined, and otherwise reaches the
test with its result. -/
theorem loop_search (h₁ : ∀ n, c₁.eval [n] = pure <$> s n) {u : Config} {p rest : Word}
    (hu : AtLoop (addrs aitRegs (aitPieces c₁ c₂)) u p rest) :
    (¬ (s (prefixNum p)).Dom → ∀ n, run (aitProg c₁ c₂) n u ≠ .halt) ∧
    ∀ m ∈ s (prefixNum p), ∃ u', Reach (aitProg c₁ c₂) u u' ∧
      AtTest (addrs aitRegs (aitPieces c₁ c₂)) u' p rest m :=
  call_run h₁ (compiled₁ c₁ c₂) (codeAt_ait c₁ c₂ pLoop (by omega)) hu.1 hu.2

/-- The search returned `0`: run the machine for `C ∘ prefixOfNum` on `prefixNum p`. -/
theorem test_zero (h₂ : ∀ n, c₂.eval [n] = pure <$> C (prefixOfNum n)) {u : Config} {p rest : Word}
    (hu : AtTest (addrs aitRegs (aitPieces c₁ c₂)) u p rest 0) :
    (¬ (C p).Dom → ∀ n, run (aitProg c₁ c₂) n u ≠ .halt) ∧
    ∀ v ∈ C p, ∃ u', Reach (aitProg c₁ c₂) u u' ∧
      u'.pc = addrs aitRegs (aitPieces c₁ c₂) (aitPieces c₁ c₂).length ∧ u'.input = rest ∧
      u'.get 0 = v := by
  obtain ⟨hpc, h0, hu⟩ := hu
  set A := addrs aitRegs (aitPieces c₁ c₂)
  have hz := hu.size
  have r0 := jmpIf_yes ((codeAt_test c₁ c₂).slice 0 rfl) hpc (by omega)
    (by regs; rw [h0, outVal_zero]) (addrs_lt aitRegs (lenOK_ait c₁ c₂) pFound)
  obtain ⟨hd, hv⟩ := call_run h₂ (compiled₂ c₁ c₂) (codeAt_ait c₁ c₂ pFound (by omega))
    (u := { u.put regM (A pFound) with pc := A pFound }) rfl
    (hu.of_agree (agree_put u _ (by omega) _))
  rw [prefixOfNum_prefixNum] at hd hv
  refine ⟨fun hnd => run_ne_halt_of_next (reach_iff_run.1 r0.to_reflTransGen).choose_spec (hd hnd),
    fun v hv' => ?_⟩
  obtain ⟨u', r1, pc1, g0, hcl⟩ := hv v hv'
  obtain ⟨u'', r2, pc2, i2, g2⟩ := aitOut_run (codeAt_out c₁ c₂) pc1 hcl.size g0
  exact ⟨u'', r0.to_reflTransGen.trans (r1.trans r2),
    by rw [pc2]; exact (addrs_ait_end c₁ c₂).symm, by rw [i2, hcl.input], g2⟩

/-- The search returned `m ≠ 0`: read one more bit. -/
theorem test_more {u : Config} {p rest : Word} {m : ℕ} (hm : m ≠ 0)
    (hu : AtTest (addrs aitRegs (aitPieces c₁ c₂)) u p rest m) :
    (rest = [] → ∀ n, run (aitProg c₁ c₂) n u ≠ .halt) ∧
    ∀ b rest', rest = b :: rest' → ∃ u', Reach (aitProg c₁ c₂) u u' ∧
      AtLoop (addrs aitRegs (aitPieces c₁ c₂)) u' (p ++ [b]) rest' := by
  obtain ⟨hpc, h0, hu⟩ := hu
  have hcode := codeAt_test c₁ c₂
  set A := addrs aitRegs (aitPieces c₁ c₂)
  have hz := hu.size
  have r0 := jmpIf_no (hcode.slice 0 rfl) hpc (by regs; rw [h0]; exact outVal_ne_two hm)
  set u1 : Config := { u.put regM (A pFound) with pc := A pTest + 0 + 2 }
  have s2 := step_at hcode (j := 2) rfl (c := u1) rfl
  have hin1 : u1.input = rest := hu.input
  refine ⟨fun hr => run_ne_halt_of_next (reach_iff_run.1 r0.to_reflTransGen).choose_spec
    (run_ne_halt_of_final (n := 1) (by simp [run, s2, exec, hin1, hr]) (.inr rfl)),
    fun b rest' hr => ?_⟩
  set u2 : Config := { (u1.put regF b.toNat).adv with input := rest' }
  have s2' : U2.step (aitProg c₁ c₂) u1 = .next u2 := by
    rw [s2]; simp [exec, hin1, hr, u2]
  have g2 : (u2.put regM (A pPush1)).get regF = b.toNat := by simp only [u2, u1]; regs
  -- `=f,1,M` falls through to `pPush0` or jumps to `pPush1`
  obtain ⟨q, r1, hq⟩ : ∃ q, Reach (aitProg c₁ c₂) u2 { u2.put regM (A pPush1) with pc := q } ∧
      CodeAt (aitProg c₁ c₂) q (pushBit (symΓ (bitΓ b)) A q) := by
    cases b
    · refine ⟨_, (jmpIf_no (hcode.slice 3 rfl) rfl (by rw [g2]; simp)).to_reflTransGen, ?_⟩
      rw [show A pTest + 3 + 2 = A pPush0 from (addrs_ait_push0 c₁ c₂).symm]
      exact codeAt_ait c₁ c₂ pPush0 (by omega)
    · exact ⟨_, (jmpIf_yes (hcode.slice 3 rfl) rfl (by simp [u2, u1]; omega)
        (by rw [g2]; rfl) (addrs_lt aitRegs (lenOK_ait c₁ c₂) pPush1)).to_reflTransGen,
        codeAt_ait c₁ c₂ pPush1 (by omega)⟩
  obtain ⟨u4, r4, p4, g4, a4⟩ := pushBit_run hq (addrs_lt aitRegs (lenOK_ait c₁ c₂) pLoop)
    (u := { u2.put regM (A pPush1) with pc := q }) rfl (by simp [u2, u1, hz])
  have gr : ∀ r, r ≠ regE → r ≠ regF → r ≠ regM → u4.get r = u.get r := fun r he hf hm => by
    rw [a4.get r (by omega)]; simp only [Config.get_mk, u2, u1]; regs
  refine ⟨u4, r0.to_reflTransGen.trans (.head s2' (r1.trans r4)), p4, a4.input,
    by rw [a4.size]; simp [u2, u1, hz], ?_, ?_, ?_, ?_⟩
  · rw [gr 1 (by omega) (by omega) (by omega), hu.get_b]
  · rw [gr 2 (by omega) (by omega) (by omega), hu.get_c]
  · rw [gr 3 (by omega) (by omega) (by omega), hu.get_d]
  · rw [g4]; simp only [Config.get_mk, u2, u1]; regs
    rw [hu.get_e, enc_prefixNum, Nat.mod_eq_of_lt (symΓ_lt _)]

/-- The final `%`: it halts exactly when all the data has been read. -/
theorem final_step {u : Config}
    (hpc : u.pc = addrs aitRegs (aitPieces c₁ c₂) (aitPieces c₁ c₂).length) :
    U2.step (aitProg c₁ c₂) u = if u.input = [] then .halt else .fatal := by
  simp only [U2.step, hpc, aitProg, layout_halt aitRegs (lenOK_ait c₁ c₂), exec]

/-- One round of the loop, having read `p` with `rest` to come. If `C p` is defined, U2 reaches
the final `%` with its value in `a`. If not, U2 never halts when no extension of `p` is in the
domain or no data is left, and otherwise it reads one more bit and loops. -/
theorem loop_step (h₁ : ∀ n, c₁.eval [n] = pure <$> s n)
    (h₂ : ∀ n, c₂.eval [n] = pure <$> C (prefixOfNum n)) (hs : DomSearch C s) {u : Config}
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
  have hdom : (s (prefixNum p)).Dom ↔ ∃ w, (C (p ++ w)).Dom := by rw [hs.dom, prefixOfNum_prefixNum]
  have hzero : ∀ m ∈ s (prefixNum p), (m = 0 ↔ (C p).Dom) := by
    intro m hm; rw [hs.zero _ m hm, prefixOfNum_prefixNum]
  refine ⟨fun v hv => ?_, fun hnd hr => ?_, fun hnd hw b rest' hr => ?_⟩
  · have hd := Part.dom_iff_mem.2 ⟨v, hv⟩
    obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 (hdom.2 ⟨[], by simpa using hd⟩)
    obtain ⟨u1, r1, hu1⟩ := hsv m hm
    rw [(hzero m hm).2 hd] at hu1
    obtain ⟨u2, r2, h⟩ := (test_zero h₂ hu1).2 v hv
    exact ⟨u2, r1.trans r2, h⟩
  · by_cases hd : (s (prefixNum p)).Dom
    · obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 hd
      obtain ⟨u1, r1, hu1⟩ := hsv m hm
      exact run_ne_halt_of_next (reach_iff_run.1 r1).choose_spec
        ((test_more (mt (hzero m hm).1 hnd) hu1).1 (hr.resolve_right (not_not.2 (hdom.1 hd))))
    · exact hsd hd
  · obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 (hdom.2 hw)
    obtain ⟨u1, r1, hu1⟩ := hsv m hm
    obtain ⟨u2, r2, hu2⟩ := (test_more (mt (hzero m hm).1 hnd) hu1).2 b rest' hr
    exact ⟨u2, r1.trans r2, hu2⟩

/-- From the loop, having read `p` with `rest` to come: if `C (p ++ rest)` is defined, U2
reads exactly `rest` and halts with its value in `a`; if not, U2 never halts. -/
theorem from_loop (h₁ : ∀ n, c₁.eval [n] = pure <$> s n)
    (h₂ : ∀ n, c₂.eval [n] = pure <$> C (prefixOfNum n)) (hpf : IsPrefixFree {x | (C x).Dom})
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
      List.cons_ne_nil b rest (isPrefixFree_iff.1 hpf p _ hp h)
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
        exact run_ne_halt_of_next (reach_iff_run.1 r).choose_spec (run_ne_halt_of_final (n := 1)
          (by simp [run, final_step pc', in']) (.inl rfl))
      by_cases hw : ∃ w, (C (p ++ w)).Dom
      · obtain ⟨u2, r2, hu2⟩ := hmore hp hw b rest rfl
        exact run_ne_halt_of_next (reach_iff_run.1 r2).choose_spec ((ih' u2 hu2).2 hnd)
      · exact hnh hp (.inr hw)

end Run

/-- The program for search code `c₁` and output code `c₂`, on data `x`. -/
theorem aitProg_spec {c₁ c₂ : ToPartrec.Code} {s : ℕ →. ℕ} {C : Word →. ℕ}
    (h₁ : ∀ n, c₁.eval [n] = pure <$> s n) (h₂ : ∀ n, c₂.eval [n] = pure <$> C (prefixOfNum n))
    (hpf : IsPrefixFree {x | (C x).Dom}) (hs : DomSearch C s) (x : Word) :
    (Halts ((aitProg c₁ c₂).render.toBits ++ x) ↔ (C x).Dom) ∧
      ∀ v ∈ C x, HaltsWith ((aitProg c₁ c₂).render.toBits ++ x) v := by
  have hdec := decode_render _ (aitProg_WF c₁ c₂) x
  obtain ⟨u, hr, hu⟩ := ait_start (c₁ := c₁) (c₂ := c₂) x
  obtain ⟨j, hj⟩ := reach_iff_run.1 hr
  obtain ⟨hv, hnd⟩ := from_loop h₁ h₂ hpf hs x [] u hu
  simp only [List.nil_append] at hv hnd
  have hout : ∀ v ∈ C x, HaltsWith ((aitProg c₁ c₂).render.toBits ++ x) v := by
    intro v hvx
    obtain ⟨u', hr', hs', hg⟩ := hv v hvx
    obtain ⟨k, hk⟩ := reach_iff_run.1 hr'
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
theorem ait_haltsWith (C : Word →. ℕ) (hC : Partrec C)
    (hpf : IsPrefixFree {x | (C x).Dom}) :
    ∃ σ : Text, ∀ x : Word,
      (Halts (σ.toBits ++ x) ↔ (C x).Dom) ∧ ∀ m ∈ C x, HaltsWith (σ.toBits ++ x) m := by
  obtain ⟨s, hsp, hs⟩ := exists_domSearch hC hpf
  have hg : Partrec fun N => C (prefixOfNum N) := hC.comp prefixOfNum_computable
  obtain ⟨c₁, hc₁⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 hsp)
  obtain ⟨c₂, hc₂⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 hg)
  exact ⟨(aitProg c₁ c₂).render, aitProg_spec (fun n => hc₁ ⟨[n], rfl⟩)
    (fun n => hc₂ ⟨[n], rfl⟩) hpf hs⟩

/-- **U2 is universal for prefix-free machines.** For every partial computable `C` with a
prefix-free domain there is a U2 text `σ` with `Uf (σ.toBits ++ x) = C x` for every `x`. -/
theorem ait_universal (C : Word →. ℕ) (hC : Partrec C)
    (hpf : IsPrefixFree {x | (C x).Dom}) : ∃ σ : Text, ∀ x : Word, Uf (σ.toBits ++ x) = C x := by
  obtain ⟨σ, hσ⟩ := ait_haltsWith C hC hpf
  exact ⟨σ, fun x => Uf_eq_of (hσ x).1 (hσ x).2⟩

/-! ## Complexity -/

open Chaitin.AIT in
/-- **Invariance.** For every partial computable `C` with a prefix-free domain, there is a U2
text `σ` with `K_{U2}(y) ≤ K_C(y) + 4·|σ|` for every `y`. -/
theorem K_invariance (C : Word →. ℕ) (hC : Partrec C) (hpf : IsPrefixFree {x | (C x).Dom}) :
    ∃ σ : Text, ∀ y, K Uf y ≤ K C y + 4 * σ.length := by
  obtain ⟨σ, hσ⟩ := ait_universal C hC hpf
  exact ⟨σ, fun y => by simpa [U2.length_toBits] using K_le_of_prefix _ hσ y⟩

end Chaitin.U2.Universal
