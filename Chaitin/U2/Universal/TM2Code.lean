module

public import Chaitin.Compile.TM2
public import Chaitin.U2.Universal.Macros
public import Chaitin.U2.Universal.Layout

/-!
# Compiling TM2 machines to U2

A TM2 machine is compiled to U2 code, with the stacks, symbols and block numbering of
`Chaitin.Compile.TM2`: stack `k` is the base-128 number `enc l` in register `reg k`. The
macros of `Chaitin.U2.Universal.Macros` use the scratch registers `M` (jumps), `M + 2` (a
quotient), `M + 3` (a digit) and `M + 4`, which lie above every stack register.

| statement   | U2 code                                                              |
|-------------|----------------------------------------------------------------------|
| push `s`    | seven doublings of `R`, then `+R,s`                                  |
| peek        | `divmod` (the top symbol is the digit), then a dispatch on the digit |
| pop         | `divmod`, `&R,Q`, then a dispatch on the digit                        |
| goto, halt  | a jump to the block of the target, or to the code run on halting      |

A dispatch is a chain of `&M,L =D,s,M`, one for each symbol `s`, where `L` is the label of
the code for `s`. Code is placed at an absolute label `p` and its length does not depend on
the labels it jumps to (`length_compile`), so a program can be laid out before the labels are
known. `Chaitin.U2.Universal.TM2` proves the code correct.
-/

@[expose] public section

namespace Chaitin.U2.Universal.TM2ToU2

open Turing Chaitin.U2 Chaitin.Compile.TM2C

variable {K Γ Λ σ : Type}

/-! ## The compiler -/

/-- Seven doublings: `r := 128 r`. -/
def dbl7 (r : Nat) : List Instr := List.replicate 7 (.add r (.reg r))

/-- At label `p`, with the digit in `M + 3`: jump to the code `F o p'` placed at label `p'`,
where `o` is the symbol with that digit (`none` for `0`), assuming it is `none` or in `gs`. -/
def dispatch (S : Spec K Γ Λ σ) (M : Nat) (F : Option Γ → Nat → List Instr) :
    List Γ → Nat → List Instr
  | [], p => F none p
  | γ :: gs, p =>
    [.set M (.const (p + 2 + (dispatch S M F gs (p + 2)).length)),
      .eq (M + 3) (.const (S.sym γ)) M] ++ dispatch S M F gs (p + 2) ++
      F (some γ) (p + 2 + (dispatch S M F gs (p + 2)).length)

/-- A push of the digit `s` on register `r`: seven doublings, then `+r,s`. -/
def pushCode (r s : Nat) : List Instr := dbl7 r ++ [.add r (.const s)]

@[simp] theorem length_pushCode (r s : Nat) : (pushCode r s).length = 8 := rfl

/-- `divmod` of register `r` at label `p`, then `&r,Q` when `pop`: the top digit is left in
`M + 3`, and the top symbol is popped when `pop`. -/
def divmodPop (M p r : Nat) (pop : Bool) : List Instr :=
  divmod M p r ++ if pop then [.set r (.reg (M + 2))] else []

@[simp] theorem length_divmodPop (M p r : Nat) (pop : Bool) :
    (divmodPop M p r pop).length = (divmod M p r).length + if pop then 1 else 0 := by
  cases pop <;> rfl

/-- At label `p`: read the top symbol of stack `k`, popping it when `pop`, and dispatch on it
to the code `F`. -/
def readTop (S : Spec K Γ Λ σ) (M : Nat) (F : Option Γ → Nat → List Instr) (k : K) (pop : Bool)
    (p : Nat) : List Instr :=
  divmodPop M p (S.reg k) pop ++ dispatch S M F S.syms (p + (divmodPop M p (S.reg k) pop).length)

variable [DecidableEq Λ] [DecidableEq σ]

/-- The code for statement `Q` in local state `v`, placed at label `p`; `A i` is the label of
block `i`. -/
def compile (S : Spec K Γ Λ σ) (M : Nat) (A : Nat → Nat) :
    TM2.Stmt (fun _ : K => Γ) Λ σ → σ → Nat → List Instr
  | .push k f q, v, p =>
    pushCode (S.reg k) (S.sym (f v)) ++
      compile S M A q v (p + (pushCode (S.reg k) (S.sym (f v))).length)
  | .peek k f q, v, p => readTop S M (fun o => compile S M A q (f v o)) k false p
  | .pop k f q, v, p => readTop S M (fun o => compile S M A q (f v o)) k true p
  | .load a q, v, p => compile S M A q (a v) p
  | .branch f q₁ q₂, v, p => if f v then compile S M A q₁ v p else compile S M A q₂ v p
  | .goto f, v, _ => jmpTo M (A (S.blk (f v) v))
  | .halt, _, _ => jmpTo M (A S.onHalt)

/-- The blocks of machine `TM`, in the order `Spec.blk` numbers them, as code placed by its
label. -/
def blocks (S : Spec K Γ Λ σ) (M : Nat) (TM : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ) :
    List Piece :=
  S.blocksOf fun l v A => compile S M A (TM l) v

/-! ## Lengths -/

omit [DecidableEq Λ] [DecidableEq σ] in
theorem length_dispatch (S : Spec K Γ Λ σ) (M : Nat) {F G : Option Γ → Nat → List Instr}
    (h : ∀ o p p', (F o p).length = (G o p').length) :
    ∀ gs p p', (dispatch S M F gs p).length = (dispatch S M G gs p').length
  | [], p, p' => h none p p'
  | γ :: gs, p, p' => by
    simp only [dispatch, List.length_append, List.length_cons, List.length_nil,
      length_dispatch S M h gs (p + 2) (p' + 2)]
    rw [h (some γ) _ (p' + 2 + (dispatch S M G gs (p' + 2)).length)]

omit [DecidableEq Λ] [DecidableEq σ] in
theorem dispatch_ne_nil (S : Spec K Γ Λ σ) (M : Nat) {F : Option Γ → Nat → List Instr}
    (h : ∀ o p, F o p ≠ []) : ∀ gs p, dispatch S M F gs p ≠ []
  | [], p => h none p
  | γ :: gs, p => by simp [dispatch]

omit [DecidableEq Λ] [DecidableEq σ] in
theorem length_readTop (S : Spec K Γ Λ σ) (M : Nat) {F G : Option Γ → Nat → List Instr}
    (h : ∀ o p p', (F o p).length = (G o p').length) (k : K) (pop : Bool) (p p' : Nat) :
    (readTop S M F k pop p).length = (readTop S M G k pop p').length := by
  simp only [readTop, List.length_append]
  rw [length_dispatch S M h S.syms _ (p' + (divmodPop M p' (S.reg k) pop).length)]
  simp only [length_divmodPop, length_divmod]

theorem length_compile (S : Spec K Γ Λ σ) (M : Nat) (A A' : Nat → Nat) :
    ∀ (Q : TM2.Stmt (fun _ : K => Γ) Λ σ) (v : σ) (p p' : Nat),
      (compile S M A Q v p).length = (compile S M A' Q v p').length
  | .push k f q, v, p, p' => by
    simp only [compile, List.length_append]
    rw [length_compile S M A A' q v _ (p' + (pushCode (S.reg k) (S.sym (f v))).length)]
  | .peek k f q, v, p, p' =>
    length_readTop S M (fun o => length_compile S M A A' q (f v o)) k false p p'
  | .pop k f q, v, p, p' =>
    length_readTop S M (fun o => length_compile S M A A' q (f v o)) k true p p'
  | .load a q, v, p, p' => length_compile S M A A' q (a v) p p'
  | .branch f q₁ q₂, v, p, p' => by
    simp only [compile]
    split
    · exact length_compile S M A A' q₁ v p p'
    · exact length_compile S M A A' q₂ v p p'
  | .goto f, v, p, p' => rfl
  | .halt, v, p, p' => rfl

theorem compile_ne_nil (S : Spec K Γ Λ σ) (M : Nat) (A : Nat → Nat) :
    ∀ (Q : TM2.Stmt (fun _ : K => Γ) Λ σ) (v : σ) (p : Nat), compile S M A Q v p ≠ []
  | .push k f q, v, p => by simp [compile, pushCode]
  | .peek k f q, v, p => by simp [compile, readTop, divmodPop, divmod, divInit]
  | .pop k f q, v, p => by simp [compile, readTop, divmodPop, divmod, divInit]
  | .load a q, v, p => compile_ne_nil S M A q (a v) p
  | .branch f q₁ q₂, v, p => by
    simp only [compile]
    split
    · exact compile_ne_nil S M A q₁ v p
    · exact compile_ne_nil S M A q₂ v p
  | .goto f, v, p => by simp [compile, jmpTo]
  | .halt, v, p => by simp [compile, jmpTo]

/-! ## Well-formed code -/

omit [DecidableEq Λ] [DecidableEq σ] in
theorem dispatch_ok (S : Spec K Γ Λ σ) {M N : Nat} (hN : M + 3 < N)
    {F : Option Γ → Nat → List Instr} (hF : ∀ o p, ∀ i ∈ F o p, i.ok N = true) :
    ∀ gs p, ∀ i ∈ dispatch S M F gs p, i.ok N = true
  | [], p => hF none p
  | γ :: gs, p => by
    intro i hi
    simp only [dispatch, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with ((rfl | rfl) | hi) | hi
    · simp only [Instr.ok, Arg.ok, Bool.and_true, decide_eq_true_eq]; omega
    · simp only [Instr.ok, Arg.ok, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; omega
    · exact dispatch_ok S hN hF gs _ i hi
    · exact hF _ _ i hi

theorem divmod_ok {M a x N : Nat} (hx : x < N) (hN : M + 4 < N) :
    ∀ i ∈ divmod M a x, i.ok N = true :=
  List.all_eq_true.1 (by
    simp [divmod, divInit, divStep, divCarry, jmpTo, Instr.ok, Arg.ok]; omega)

theorem jmpTo_ok {M v N : Nat} (hN : M < N) : ∀ i ∈ jmpTo M v, i.ok N = true :=
  List.all_eq_true.1 (by simp [jmpTo, Instr.ok, Arg.ok, hN])

omit [DecidableEq Λ] [DecidableEq σ] in
theorem readTop_ok (S : Spec K Γ Λ σ) {M N : Nat} (hreg : ∀ k, S.reg k < N) (hN : M + 4 < N)
    {F : Option Γ → Nat → List Instr} (hF : ∀ o p, ∀ i ∈ F o p, i.ok N = true) (k : K)
    (pop : Bool) (p : Nat) : ∀ i ∈ readTop S M F k pop p, i.ok N = true := by
  intro i hi
  simp only [readTop, divmodPop, List.mem_append] at hi
  rcases hi with (hi | hi) | hi
  · exact divmod_ok (hreg k) hN i hi
  · cases pop <;> simp only [Bool.false_eq_true, ↓reduceIte, List.not_mem_nil,
      List.mem_singleton] at hi
    subst hi
    simp only [Instr.ok, Arg.ok, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hreg k, by omega⟩
  · exact dispatch_ok S (by omega) hF _ _ i hi

/-- Compiled code uses only registers below `N`, and has no `%`. -/
theorem compile_ok (S : Spec K Γ Λ σ) {M N : Nat} (A : Nat → Nat) (hreg : ∀ k, S.reg k < N)
    (hN : M + 4 < N) :
    ∀ (Q : TM2.Stmt (fun _ : K => Γ) Λ σ) (v : σ) (p : Nat), ∀ i ∈ compile S M A Q v p,
      i.ok N = true
  | .push k f q, v, p => by
    intro i hi
    simp only [compile, List.mem_append] at hi
    rcases hi with hi | hi
    · exact List.all_eq_true.1 (by simp [pushCode, dbl7, Instr.ok, Arg.ok, hreg k]) i hi
    · exact compile_ok S A hreg hN q v _ i hi
  | .peek k f q, v, p =>
    readTop_ok S hreg hN (fun o p => compile_ok S A hreg hN q (f v o) p) k false p
  | .pop k f q, v, p =>
    readTop_ok S hreg hN (fun o p => compile_ok S A hreg hN q (f v o) p) k true p
  | .load a q, v, p => compile_ok S A hreg hN q (a v) p
  | .branch f q₁ q₂, v, p => by
    simp only [compile]
    split
    · exact compile_ok S A hreg hN q₁ v p
    · exact compile_ok S A hreg hN q₂ v p
  | .goto f, v, p => jmpTo_ok (by omega)
  | .halt, v, p => jmpTo_ok (by omega)

end Chaitin.U2.Universal.TM2ToU2
