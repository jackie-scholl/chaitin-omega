import Chaitin.Compile.TM2
import Chaitin.U2.Universal.Macros
import Chaitin.U2.Universal.Layout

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

namespace Chaitin.U2.Universal.TM2C

open Turing Chaitin.U2 Chaitin.Universal.TM2C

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

variable [DecidableEq Λ] [DecidableEq σ]

/-- The code for statement `Q` in local state `v`, placed at label `p`; `A i` is the label of
block `i`. -/
def compile (S : Spec K Γ Λ σ) (M : Nat) (A : Nat → Nat) :
    TM2.Stmt (fun _ : K => Γ) Λ σ → σ → Nat → List Instr
  | .push k f q, v, p =>
    dbl7 (S.reg k) ++ [.add (S.reg k) (.const (S.sym (f v)))] ++ compile S M A q v (p + 8)
  | .peek k f q, v, p =>
    divmod M p (S.reg k) ++ dispatch S M (fun o => compile S M A q (f v o)) S.syms (p + 15)
  | .pop k f q, v, p =>
    divmod M p (S.reg k) ++ [.set (S.reg k) (.reg (M + 2))] ++
      dispatch S M (fun o => compile S M A q (f v o)) S.syms (p + 16)
  | .load a q, v, p => compile S M A q (a v) p
  | .branch f q₁ q₂, v, p => if f v then compile S M A q₁ v p else compile S M A q₂ v p
  | .goto f, v, _ => jmpTo M (A (S.blk (f v) v))
  | .halt, _, _ => jmpTo M (A S.onHalt)

/-- The blocks of machine `TM`, in the order `Spec.blk` numbers them, as code placed by its
label. -/
def blocks (S : Spec K Γ Λ σ) (M : Nat) (TM : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ) :
    List ((Nat → Nat) → Nat → List Instr) :=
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

theorem length_compile (S : Spec K Γ Λ σ) (M : Nat) (A A' : Nat → Nat) :
    ∀ (Q : TM2.Stmt (fun _ : K => Γ) Λ σ) (v : σ) (p p' : Nat),
      (compile S M A Q v p).length = (compile S M A' Q v p').length
  | .push k f q, v, p, p' => by
    simp only [compile, List.length_append, length_compile S M A A' q v (p + 8) (p' + 8)]
  | .peek k f q, v, p, p' => by
    simp only [compile, List.length_append, length_divmod,
      length_dispatch S M (fun o => length_compile S M A A' q (f v o)) S.syms (p + 15) (p' + 15)]
  | .pop k f q, v, p, p' => by
    simp only [compile, List.length_append, length_divmod,
      length_dispatch S M (fun o => length_compile S M A A' q (f v o)) S.syms (p + 16) (p' + 16)]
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
  | .push k f q, v, p => by simp [compile, dbl7]
  | .peek k f q, v, p => by simp [compile, divmod]
  | .pop k f q, v, p => by simp [compile, divmod]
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
    ∀ i ∈ divmod M a x, i.ok N = true := by
  intro i hi
  simp only [divmod, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> simp [Instr.ok, Arg.ok] <;> omega

theorem jmpTo_ok {M v N : Nat} (hN : M < N) : ∀ i ∈ jmpTo M v, i.ok N = true := by
  intro i hi
  simp only [jmpTo, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl <;> simp [Instr.ok, Arg.ok, hN]

/-- Compiled code uses only registers below `N`, and has no `%`. -/
theorem compile_ok (S : Spec K Γ Λ σ) {M N : Nat} (A : Nat → Nat) (hreg : ∀ k, S.reg k < N)
    (hN : M + 4 < N) :
    ∀ (Q : TM2.Stmt (fun _ : K => Γ) Λ σ) (v : σ) (p : Nat), ∀ i ∈ compile S M A Q v p,
      i.ok N = true
  | .push k f q, v, p => by
    intro i hi
    simp only [compile, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with (hi | rfl) | hi
    · simp only [dbl7] at hi; rw [List.eq_of_mem_replicate hi]; simp [Instr.ok, Arg.ok, hreg k]
    · simp [Instr.ok, Arg.ok, hreg k]
    · exact compile_ok S A hreg hN q v _ i hi
  | .peek k f q, v, p => by
    intro i hi
    simp only [compile, List.mem_append] at hi
    rcases hi with hi | hi
    · exact divmod_ok (hreg k) hN i hi
    · exact dispatch_ok S (by omega) (fun o p => compile_ok S A hreg hN q (f v o) p) _ _ i hi
  | .pop k f q, v, p => by
    intro i hi
    simp only [compile, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with (hi | rfl) | hi
    · exact divmod_ok (hreg k) hN i hi
    · simp only [Instr.ok, Arg.ok, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hreg k, by omega⟩
    · exact dispatch_ok S (by omega) (fun o p => compile_ok S A hreg hN q (f v o) p) _ _ i hi
  | .load a q, v, p => compile_ok S A hreg hN q (a v) p
  | .branch f q₁ q₂, v, p => by
    simp only [compile]
    split
    · exact compile_ok S A hreg hN q₁ v p
    · exact compile_ok S A hreg hN q₂ v p
  | .goto f, v, p => jmpTo_ok (by omega)
  | .halt, v, p => jmpTo_ok (by omega)

end Chaitin.U2.Universal.TM2C
