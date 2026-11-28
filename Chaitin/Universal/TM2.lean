import Mathlib.Computability.TuringMachine.StackTuringMachine
import Chaitin.Universal.Asm

/-!
# Compiling TM2 machines to `U`

A TM2 machine (Mathlib's `Turing.TM2`) with stacks `K`, one stack alphabet `Γ`, labels `Λ` and
local state `σ` is compiled to fragments of `U` code. Each stack `k` lives in register
`reg k` as the base-128 number `enc l` whose lowest digit is the top symbol; symbols are the
digits `sym γ ∈ 1..127`, so the lowest digit is `0` exactly when the stack is empty. Then
push is `(R,s`, pop is `)R`, and peek is a chain of `=R,s,L`.

The local state is resolved at compile time: there is one block for each pair (label, state),
and `load`, `branch` and `goto` are evaluated by the compiler. `peek` and `pop` dispatch on the
top symbol to code compiled for each possible new state.

`stmt_sim` proves that running a block simulates `TM2.stepAux` for any placement of the
blocks: it only assumes `CodeAt` facts.
-/

set_option linter.unusedSectionVars false

namespace Chaitin.TM2C

open Turing Chaitin Asm

/-! ## Configurations -/

theorem get_put_self {c : Config} {r v : Nat} (h : r < c.regs.size) : (c.put r v).get r = v := by
  simp [Config.get, Config.put, Array.getElem?_setIfInBounds_self_of_lt h]

theorem get_put_ne {c : Config} {r r' v : Nat} (h : r ≠ r') : (c.put r v).get r' = c.get r' := by
  simp [Config.get, Config.put, Array.getElem?_setIfInBounds_ne h]

@[simp] theorem size_put (c : Config) (r v : Nat) : (c.put r v).regs.size = c.regs.size := by
  simp [Config.put]

@[simp] theorem input_put (c : Config) (r v : Nat) : (c.put r v).input = c.input := rfl

@[simp] theorem pc_put (c : Config) (r v : Nat) : (c.put r v).pc = c.pc := rfl

/-! ## Stacks as numbers -/

variable {K Γ Λ σ : Type}

/-- A stack as a base-128 number, top symbol lowest. -/
def enc (sym : Γ → Nat) : List Γ → Nat
  | [] => 0
  | γ :: l => sym γ + 128 * enc sym l

/-- The lowest digit of a stack: `0` when it is empty. -/
def topCode (sym : Γ → Nat) : Option Γ → Nat
  | none => 0
  | some γ => sym γ

theorem enc_mod {sym : Γ → Nat} (hs : ∀ γ, sym γ < 128) (l : List Γ) :
    enc sym l % 128 = topCode sym l.head? := by
  cases l with
  | nil => rfl
  | cons γ l => simp [enc, topCode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hs γ)]

theorem enc_div {sym : Γ → Nat} (hs : ∀ γ, sym γ < 128) (l : List Γ) :
    enc sym l / 128 = enc sym l.tail := by
  cases l with
  | nil => simp [enc]
  | cons γ l =>
    simp only [enc, List.tail_cons]
    have := hs γ
    omega

theorem enc_cons {sym : Γ → Nat} (hs : ∀ γ, sym γ < 128) (γ : Γ) (l : List Γ) :
    enc sym l * 128 + sym γ % 128 = enc sym (γ :: l) := by
  simp [enc, Nat.mod_eq_of_lt (hs γ)]; ring

/-! ## The compiler -/

/-- The data the compiler needs besides the machine: register and digit assignments, the
labels and states that get blocks, and the fragment indices of block 0 and of the code to run
when the machine halts. -/
structure Spec (K Γ Λ σ : Type) where
  reg : K → Nat
  syms : List Γ
  sym : Γ → Nat
  labels : List Λ
  states : List σ
  base : Nat
  onHalt : Nat

/-- The assumptions under which the compiled code simulates the machine. -/
structure Spec.Valid (S : Spec K Γ Λ σ) : Prop where
  reg_inj : Function.Injective S.reg
  syms_complete : ∀ γ, γ ∈ S.syms
  sym_pos : ∀ γ, 0 < S.sym γ
  sym_lt : ∀ γ, S.sym γ < 128
  sym_inj : Function.Injective S.sym
  states_complete : ∀ v, v ∈ S.states

variable [DecidableEq K] [DecidableEq Λ] [DecidableEq σ]

/-- The fragment index of the block for `(l, v)`. Pairs without a block go to block 0, so
every label is in range. -/
def Spec.blk (S : Spec K Γ Λ σ) (l : Λ) (v : σ) : Nat :=
  if l ∈ S.labels ∧ v ∈ S.states then
    S.base + S.labels.idxOf l * S.states.length + S.states.idxOf v
  else S.base

/-- Jump to `F o`, where `o` is the top of the stack in register `r`, assuming the top is
`none` or in `gs`. -/
def Spec.dispatch (S : Spec K Γ Λ σ) (r : Nat) (F : Option Γ → Frag) : List Γ → Frag
  | [] => F none
  | γ :: gs =>
    [.eq r (.const (S.sym γ)) (.loc (1 + (S.dispatch r F gs).length))] ++ₗ
      S.dispatch r F gs ++ₗ F (some γ)

/-- The code for statement `Q` in local state `v`. -/
def Spec.compile (S : Spec K Γ Λ σ) : TM2.Stmt (fun _ : K => Γ) Λ σ → σ → Frag
  | .push k f q, v => [.left (S.reg k) (.const (S.sym (f v)))] ++ₗ S.compile q v
  | .peek k f q, v => S.dispatch (S.reg k) (fun o => S.compile q (f v o)) S.syms
  | .pop k f q, v =>
    S.dispatch (S.reg k) (fun o => [.right (S.reg k)] ++ₗ S.compile q (f v o)) S.syms
  | .load a q, v => S.compile q (a v)
  | .branch f q₁ q₂, v => if f v then S.compile q₁ v else S.compile q₂ v
  | .goto f, v => [.goto (.ext (S.blk (f v) v))]
  | .halt, _ => [.goto (.ext S.onHalt)]

/-- The blocks, in the order `Spec.blk` numbers them. -/
def Spec.blocks (S : Spec K Γ Λ σ) (M : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ) : List Frag :=
  S.labels.flatMap fun l => S.states.map fun v => S.compile (M l) v

/-! ## Simulation -/

/-- The stacks `T` are in their registers. -/
def Spec.StkOK (S : Spec K Γ Λ σ) (c : Config) (T : K → List Γ) : Prop :=
  ∀ k, S.reg k < c.regs.size ∧ c.get (S.reg k) = enc S.sym (T k)

/-- `c` agrees with `bg` on the input and on every register that holds no stack. -/
def Spec.Frame (S : Spec K Γ Λ σ) (bg c : Config) : Prop :=
  c.input = bg.input ∧ c.regs.size = bg.regs.size ∧ ∀ r, (∀ k, S.reg k ≠ r) → c.get r = bg.get r

/-- Where the code for a TM2 configuration starts. -/
def Spec.target (S : Spec K Γ Λ σ) (A : Nat → Nat) : Option Λ → σ → Nat
  | some l, v => A (S.blk l v)
  | none, _ => A S.onHalt

/-- `c` is at the code for `a`, with `a`'s stacks. -/
def Spec.Out (S : Spec K Γ Λ σ) (A : Nat → Nat) (bg : Config)
    (a : TM2.Cfg (fun _ : K => Γ) Λ σ) (c : Config) : Prop :=
  c.pc = S.target A a.l a.var ∧ S.StkOK c a.stk ∧ S.Frame bg c

theorem step_at {P : Program} {A : Nat → Nat} {p : Nat} {i : AInstr} {f : Frag}
    (h : CodeAt P.body.toList A p (i :: f)) {c : Config} (hc : c.pc = p) :
    Chaitin.step P c = exec P (i.resolve A p) c := by
  have := h.cons
  rw [Array.getElem?_toList] at this
  simp [Chaitin.step, hc, this]

theorem Spec.stkOK_put (S : Spec K Γ Λ σ) (hS : S.Valid) {c : Config} {T : K → List Γ}
    (h : S.StkOK c T) (k : K) (l : List Γ) :
    S.StkOK (c.put (S.reg k) (enc S.sym l)) (Function.update T k l) := by
  intro k'
  refine ⟨by simpa using (h k').1, ?_⟩
  by_cases hk : k' = k
  · subst hk; simp [get_put_self (h k').1]
  · rw [get_put_ne (fun e => hk (hS.reg_inj e).symm), Function.update_of_ne hk]
    exact (h k').2

theorem Spec.frame_put (S : Spec K Γ Λ σ) {bg c : Config} (h : S.Frame bg c) (k : K) (v : Nat) :
    S.Frame bg (c.put (S.reg k) v) := by
  refine ⟨h.1, by simpa using h.2.1, fun r hr => ?_⟩
  rw [get_put_ne (hr k)]
  exact h.2.2 r hr

theorem topCode_ne {S : Spec K Γ Λ σ} (hS : S.Valid) {o : Option Γ} {γ : Γ} (h : o ≠ some γ) :
    topCode S.sym o ≠ S.sym γ := by
  cases o with
  | none => have := hS.sym_pos γ; simp [topCode]; omega
  | some γ' =>
    simp only [topCode]
    intro e
    exact h (by rw [hS.sym_inj e])

theorem Spec.dispatch_ne_nil (S : Spec K Γ Λ σ) (r : Nat) (F : Option Γ → Frag)
    (hF : F none ≠ []) : ∀ gs, S.dispatch r F gs ≠ []
  | [] => hF
  | γ :: gs => by simp [Spec.dispatch, Frag.app]

/-- Dispatch on the top of the stack in register `r`. -/
theorem Spec.dispatch_spec (S : Spec K Γ Λ σ) (hS : S.Valid) {P : Program} {A : Nat → Nat}
    {r : Nat} {F : Option Γ → Frag} (o : Option Γ) :
    ∀ (gs : List Γ) (p : Nat) (c : Config), CodeAt P.body.toList A p (S.dispatch r F gs) →
      c.pc = p → c.get r % 128 = topCode S.sym o → (∀ γ, o = some γ → γ ∈ gs) →
      ∃ q, Reach P c { c with pc := q } ∧ CodeAt P.body.toList A q (F o)
  | [], p, c, h, hc, _, hmem => by
    cases o with
    | none => exact ⟨p, by rw [← hc]; exact Reach.refl P c, h⟩
    | some γ => simpa using hmem γ rfl
  | γ :: gs, p, c, h, hc, ho, hmem => by
    simp only [Spec.dispatch] at h
    have h1 := h.app_left.app_left
    have hs := step_at h1 hc
    simp only [AInstr.resolve, Lbl.resolve, exec, Config.val, Operand.eval] at hs
    by_cases hoγ : o = some γ
    · subst hoγ
      have hq := h.app_right
      simp only [Frag.length_app, List.length_singleton] at hq
      refine ⟨p + (1 + (S.dispatch r F gs).length), ?_, hq⟩
      rw [ho] at hs
      simp only [topCode, Nat.mod_eq_of_lt (hS.sym_lt γ), ↓reduceIte] at hs
      exact Reach.step hs (Reach.refl _ _)
    · have hne : ¬ c.get r % 128 = S.sym γ % 128 := by
        rw [ho, Nat.mod_eq_of_lt (hS.sym_lt γ)]
        exact topCode_ne hS hoγ
      simp only [hne, ↓reduceIte] at hs
      have hrest := h.app_left.app_right
      simp only [List.length_singleton] at hrest
      obtain ⟨q, hr, hq⟩ := S.dispatch_spec hS o gs (p + 1) c.adv hrest
        (by simp [Config.adv, hc]) (by simpa [Config.adv, Config.get] using ho)
        (fun γ' hγ' => by
          have := hmem γ' hγ'
          simp only [List.mem_cons] at this
          rcases this with rfl | h'
          · exact absurd hγ' hoγ
          · exact h')
      exact ⟨q, Reach.step hs (by simpa [Config.adv] using hr), hq⟩

/-- Running the code for statement `Q` in state `v` simulates `TM2.stepAux Q v T`, in at
least one step. -/
theorem Spec.stmt_sim (S : Spec K Γ Λ σ) (hS : S.Valid) {P : Program} {A : Nat → Nat}
    {bg : Config} :
    ∀ (Q : TM2.Stmt (fun _ : K => Γ) Λ σ) (v : σ) (T : K → List Γ) (c : Config) (p : Nat),
      CodeAt P.body.toList A p (S.compile Q v) → c.pc = p → S.StkOK c T → S.Frame bg c →
      ∃ c', Reach1 P c c' ∧ S.Out A bg (TM2.stepAux Q v T) c'
  | .push k f q, v, T, c, p, h, hc, hT, hF => by
    simp only [Spec.compile] at h
    have hs := step_at h.app_left hc
    simp only [AInstr.resolve, exec, Config.val, Operand.eval] at hs
    rw [(hT k).2, enc_cons hS.sym_lt] at hs
    have hq := h.app_right
    simp only [List.length_singleton] at hq
    obtain ⟨c', h1, h2⟩ := S.stmt_sim hS q v _ ((c.put (S.reg k) (enc S.sym (f v :: T k))).adv)
      (p + 1) hq (by simp [Config.adv, hc])
      (S.stkOK_put hS hT k (f v :: T k)) (S.frame_put hF k (enc S.sym (f v :: T k)))
    exact ⟨c', Reach1.step hs (Reach.of_reach1 h1), by simpa [TM2.stepAux] using h2⟩
  | .peek k f q, v, T, c, p, h, hc, hT, hF => by
    simp only [Spec.compile] at h
    obtain ⟨p', h1, h2⟩ := S.dispatch_spec hS (T k).head? S.syms p c h hc
      (by rw [(hT k).2, enc_mod hS.sym_lt]) (fun γ _ => hS.syms_complete γ)
    obtain ⟨c', h3, h4⟩ := S.stmt_sim hS q (f v (T k).head?) T { c with pc := p' } p' h2 rfl hT hF
    exact ⟨c', h1.trans1 h3, by simpa [TM2.stepAux] using h4⟩
  | .pop k f q, v, T, c, p, h, hc, hT, hF => by
    simp only [Spec.compile] at h
    obtain ⟨p', h1, h2⟩ := S.dispatch_spec hS (T k).head? S.syms p c h hc
      (by rw [(hT k).2, enc_mod hS.sym_lt]) (fun γ _ => hS.syms_complete γ)
    have hs := step_at (c := { c with pc := p' }) h2.app_left rfl
    simp only [AInstr.resolve, exec] at hs
    have hq := h2.app_right
    simp only [List.length_singleton] at hq
    have hget : ({ c with pc := p' } : Config).get (S.reg k) / 128 = enc S.sym (T k).tail := by
      change c.get (S.reg k) / 128 = _
      rw [(hT k).2, enc_div hS.sym_lt]
    rw [hget] at hs
    obtain ⟨c', h3, h4⟩ := S.stmt_sim hS q (f v (T k).head?) _
      (({ c with pc := p' } : Config).put (S.reg k) (enc S.sym (T k).tail)).adv (p' + 1) hq
      (by simp [Config.adv])
      (S.stkOK_put hS (c := { c with pc := p' }) hT k (T k).tail)
      (S.frame_put (c := { c with pc := p' }) hF k _)
    exact ⟨c', h1.trans1 (Reach1.step hs (Reach.of_reach1 h3)), by simpa [TM2.stepAux] using h4⟩
  | .load a q, v, T, c, p, h, hc, hT, hF => by
    simp only [Spec.compile] at h
    obtain ⟨c', h1, h2⟩ := S.stmt_sim hS q (a v) T c p h hc hT hF
    exact ⟨c', h1, by simpa [TM2.stepAux] using h2⟩
  | .branch f q₁ q₂, v, T, c, p, h, hc, hT, hF => by
    simp only [Spec.compile] at h
    cases hf : f v with
    | true =>
      rw [hf] at h
      obtain ⟨c', h1, h2⟩ := S.stmt_sim hS q₁ v T c p h hc hT hF
      exact ⟨c', h1, by simpa [TM2.stepAux, hf] using h2⟩
    | false =>
      rw [hf] at h
      obtain ⟨c', h1, h2⟩ := S.stmt_sim hS q₂ v T c p h hc hT hF
      exact ⟨c', h1, by simpa [TM2.stepAux, hf] using h2⟩
  | .goto f, v, T, c, p, h, hc, hT, hF => by
    simp only [Spec.compile] at h
    have hs := step_at h hc
    simp only [AInstr.resolve, Lbl.resolve, exec] at hs
    exact ⟨_, Reach1.step hs (Reach.refl _ _),
      by simpa [TM2.stepAux, Spec.Out, Spec.target, Spec.StkOK, Spec.Frame, Config.get] using
        And.intro hT hF⟩
  | .halt, v, T, c, p, h, hc, hT, hF => by
    simp only [Spec.compile] at h
    have hs := step_at h hc
    simp only [AInstr.resolve, Lbl.resolve, exec] at hs
    exact ⟨_, Reach1.step hs (Reach.refl _ _),
      by simpa [TM2.stepAux, Spec.Out, Spec.target, Spec.StkOK, Spec.Frame, Config.get] using
        And.intro hT hF⟩

/-! ## Whole machines -/

theorem stepAux_supports {L : Finset Λ} :
    ∀ (Q : TM2.Stmt (fun _ : K => Γ) Λ σ), TM2.SupportsStmt L Q →
      ∀ v T l, (TM2.stepAux Q v T).l = some l → l ∈ L
  | .push _ _ q, h, v, T, l, hl => stepAux_supports q h _ _ l hl
  | .peek _ _ q, h, v, T, l, hl => stepAux_supports q h _ _ l hl
  | .pop _ _ q, h, v, T, l, hl => stepAux_supports q h _ _ l hl
  | .load _ q, h, v, T, l, hl => stepAux_supports q h _ _ l hl
  | .branch f q₁ q₂, h, v, T, l, hl => by
    simp only [TM2.stepAux] at hl
    cases hf : f v
    · rw [hf] at hl; exact stepAux_supports q₂ h.2 _ _ l hl
    · rw [hf] at hl; exact stepAux_supports q₁ h.1 _ _ l hl
  | .goto f, h, v, T, l, hl => by
    simp only [TM2.stepAux, Option.some.injEq] at hl
    exact hl ▸ h v
  | .halt, _, v, T, l, hl => by simp [TM2.stepAux] at hl

/-- `c` is at the code for `a`, whose label (if any) has a block. -/
def Spec.Rel (S : Spec K Γ Λ σ) (A : Nat → Nat) (bg : Config)
    (a : TM2.Cfg (fun _ : K => Γ) Λ σ) (c : Config) : Prop :=
  (∀ l, a.l = some l → l ∈ S.labels) ∧ S.Out A bg a c

/-- The hypotheses about the machine and the program: the labels are closed under the
machine's jumps, and every block is in place. -/
structure Spec.Compiled (S : Spec K Γ Λ σ) (M : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ)
    (P : Program) (A : Nat → Nat) : Prop where
  supports : ∀ l ∈ S.labels, TM2.SupportsStmt S.labels.toFinset (M l)
  code : ∀ l ∈ S.labels, ∀ v, CodeAt P.body.toList A (A (S.blk l v)) (S.compile (M l) v)

variable {S : Spec K Γ Λ σ} {M : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ} {P : Program}
  {A : Nat → Nat} {bg : Config}

/-- One TM2 step is at least one step of `U`. -/
theorem Spec.step_sim (hS : S.Valid) (hC : S.Compiled M P A)
    {a b : TM2.Cfg (fun _ : K => Γ) Λ σ} {c : Config} (hr : S.Rel A bg a c)
    (hab : TM2.step M a = some b) : ∃ c', Reach1 P c c' ∧ S.Rel A bg b c' := by
  obtain ⟨lo, v, T⟩ := a
  cases lo with
  | none => simp [TM2.step] at hab
  | some l =>
    simp only [TM2.step, Option.some.injEq] at hab
    subst hab
    have hl : l ∈ S.labels := hr.1 l rfl
    obtain ⟨hpc, hT, hF⟩ := hr.2
    obtain ⟨c', h1, h2⟩ := S.stmt_sim hS (M l) v T c _ (hC.code l hl v) hpc hT hF
    refine ⟨c', h1, fun l' hl' => ?_, h2⟩
    have := stepAux_supports (M l) (hC.supports l hl) v T l' hl'
    simpa using this

theorem Spec.reaches_sim (hS : S.Valid) (hC : S.Compiled M P A)
    {a b : TM2.Cfg (fun _ : K => Γ) Λ σ} (hab : StateTransition.Reaches (TM2.step M) a b)
    {c : Config} (hr : S.Rel A bg a c) : ∃ c', Reach P c c' ∧ S.Rel A bg b c' := by
  induction hab with
  | refl => exact ⟨c, Reach.refl P c, hr⟩
  | tail _ hbc ih =>
    obtain ⟨c1, h1, r1⟩ := ih
    obtain ⟨c2, h2, r2⟩ := S.step_sim hS hC r1 hbc
    exact ⟨c2, h1.trans (Reach.of_reach1 h2), r2⟩

/-- When the machine halts, `U` reaches the `onHalt` code with the final stacks. -/
theorem Spec.eval_sim (hS : S.Valid) (hC : S.Compiled M P A)
    {a b : TM2.Cfg (fun _ : K => Γ) Λ σ} (hab : b ∈ StateTransition.eval (TM2.step M) a)
    {c : Config} (hr : S.Rel A bg a c) : ∃ c', Reach P c c' ∧ S.Rel A bg b c' :=
  S.reaches_sim hS hC (StateTransition.mem_eval.1 hab).1 hr

/-- When the machine runs forever, so does `U`. -/
theorem Spec.diverges_sim (hS : S.Valid) (hC : S.Compiled M P A)
    {a : TM2.Cfg (fun _ : K => Γ) Λ σ} (ha : ¬ (StateTransition.eval (TM2.step M) a).Dom)
    {c : Config} (hr : S.Rel A bg a c) : Diverges P c := by
  have key : ∀ n, ∃ b c', StateTransition.Reaches (TM2.step M) a b ∧ S.Rel A bg b c' ∧
      ∃ m, n ≤ m ∧ run P m c = .next c' := by
    intro n
    induction n with
    | zero => exact ⟨a, c, Relation.ReflTransGen.refl, hr, 0, le_rfl, rfl⟩
    | succ n ih =>
      obtain ⟨b, c1, hb, r1, m, hm, hrun⟩ := ih
      cases hs : TM2.step M b with
      | none =>
        exact absurd (Part.dom_iff_mem.2 ⟨b, StateTransition.mem_eval.2 ⟨hb, hs⟩⟩) ha
      | some b' =>
        obtain ⟨c2, ⟨k, hk⟩, r2⟩ := S.step_sim hS hC r1 hs
        refine ⟨b', c2, hb.tail hs, r2, m + (k + 1), by omega, ?_⟩
        rw [run_add, hrun]
        exact hk
  intro m
  obtain ⟨_, _, _, _, m', hm', hrun⟩ := key m
  cases h : run P m c with
  | next c' => exact ⟨c', rfl⟩
  | _ =>
    have := run_stopped (by simp) h hm'
    rw [hrun] at this
    cases this

/-! ## Layout and well-formedness -/

theorem Spec.dispatch_ok (S : Spec K Γ Λ σ) {N nfr r : Nat} (hr : r < N)
    (hsym : ∀ γ, S.sym γ < 128) {F : Option Γ → Frag}
    (hF : ∀ o, F o ≠ [] ∧ OkAt N nfr (F o) (F o).length) :
    ∀ gs, S.dispatch r F gs ≠ [] ∧ OkAt N nfr (S.dispatch r F gs) (S.dispatch r F gs).length
  | [] => hF none
  | γ :: gs => by
    obtain ⟨_, hrest⟩ := S.dispatch_ok hr hsym hF gs
    obtain ⟨hne, hFo⟩ := hF (some γ)
    have hpos : 0 < (F (some γ)).length := List.length_pos_iff.mpr hne
    simp only [Spec.dispatch]
    refine ⟨by simp [Frag.app], ?_⟩
    simp only [Frag.length_app, List.length_singleton]
    refine OkAt.app (OkAt.app (OkAt.singleton ?_) hrest (by simp)) hFo (by simp)
    simp [AInstr.okIn, hr, Operand.ok, hsym γ, Lbl.okIn]
    exact hpos

theorem Spec.compile_ok (S : Spec K Γ Λ σ) {N nfr : Nat} (hreg : ∀ k, S.reg k < N)
    (hsym : ∀ γ, S.sym γ < 128) (hblk : ∀ l v, S.blk l v ≤ nfr) (hhalt : S.onHalt ≤ nfr) :
    ∀ (Q : TM2.Stmt (fun _ : K => Γ) Λ σ) (v : σ),
      S.compile Q v ≠ [] ∧ OkAt N nfr (S.compile Q v) (S.compile Q v).length
  | .push k f q, v => by
    obtain ⟨_, hq⟩ := S.compile_ok hreg hsym hblk hhalt q v
    simp only [Spec.compile]
    refine ⟨by simp [Frag.app], OkAt.app (OkAt.singleton ?_) hq (by simp)⟩
    simp [AInstr.okIn, hreg k, Operand.ok, hsym]
  | .peek k f q, v =>
    S.dispatch_ok (hreg k) hsym (fun o => S.compile_ok hreg hsym hblk hhalt q (f v o)) _
  | .pop k f q, v => by
    refine S.dispatch_ok (hreg k) hsym (fun o => ?_) _
    obtain ⟨_, hq⟩ := S.compile_ok hreg hsym hblk hhalt q (f v o)
    refine ⟨by simp [Frag.app], OkAt.app (OkAt.singleton ?_) hq (by simp)⟩
    simp [AInstr.okIn, hreg k]
  | .load a q, v => S.compile_ok hreg hsym hblk hhalt q (a v)
  | .branch f q₁ q₂, v => by
    simp only [Spec.compile]
    split
    · exact S.compile_ok hreg hsym hblk hhalt q₁ v
    · exact S.compile_ok hreg hsym hblk hhalt q₂ v
  | .goto f, v => by
    simp only [Spec.compile]
    exact ⟨by simp, OkAt.singleton (by simp [AInstr.okIn, Lbl.okIn, hblk])⟩
  | .halt, v => by
    simp only [Spec.compile]
    exact ⟨by simp, OkAt.singleton (by simp [AInstr.okIn, Lbl.okIn, hhalt])⟩

theorem getElem?_flatMap_map {α β γ : Type} (L : List α) (V : List β) (g : α → β → γ)
    (i j : Nat) (hi : i < L.length) (hj : j < V.length) :
    (L.flatMap fun a => V.map (g a))[i * V.length + j]? = some (g L[i] V[j]) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    cases i with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, List.flatMap_cons,
        List.getElem?_append_left (by simpa using hj)]
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, List.getElem_cons_zero]
    | succ i =>
      rw [List.flatMap_cons, Nat.succ_mul, Nat.add_right_comm,
        List.getElem?_append_right (by simp)]
      simpa using ih i (by simpa using hi)

theorem length_blocks (S : Spec K Γ Λ σ) (M : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ) :
    (S.blocks M).length = S.labels.length * S.states.length := by
  simp only [Spec.blocks]
  induction S.labels with
  | nil => simp
  | cons l L ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem Spec.blk_lt (S : Spec K Γ Λ σ) {l : Λ} {v : σ} (hl : l ∈ S.labels) (hv : v ∈ S.states) :
    S.blk l v - S.base < S.labels.length * S.states.length ∧ S.base ≤ S.blk l v := by
  have h1 := List.idxOf_lt_length_of_mem hl
  have h2 := List.idxOf_lt_length_of_mem hv
  simp only [Spec.blk, hl, hv, and_self, ↓reduceIte]
  refine ⟨?_, by omega⟩
  have : S.labels.idxOf l * S.states.length + S.states.length ≤
      S.labels.length * S.states.length := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  omega

theorem Spec.blocks_getElem? (S : Spec K Γ Λ σ) (M : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ)
    {l : Λ} {v : σ} (hl : l ∈ S.labels) (hv : v ∈ S.states) :
    (S.blocks M)[S.blk l v - S.base]? = some (S.compile (M l) v) := by
  have h1 := List.idxOf_lt_length_of_mem hl
  have h2 := List.idxOf_lt_length_of_mem hv
  have hb : S.blk l v - S.base = S.labels.idxOf l * S.states.length + S.states.idxOf v := by
    simp [Spec.blk, hl, hv]; omega
  rw [hb, Spec.blocks, getElem?_flatMap_map _ _ _ _ _ h1 h2, List.getElem_idxOf h1,
    List.getElem_idxOf h2]

/-- The blocks laid out as fragments `S.base, S.base + 1, …` of a program: every block is in
place. -/
theorem Spec.compiled_program (S : Spec K Γ Λ σ) (hS : S.Valid)
    (M : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ) (N : Nat) (pre post : List Frag)
    (hbase : pre.length = S.base)
    (hsupp : ∀ l ∈ S.labels, TM2.SupportsStmt S.labels.toFinset (M l)) :
    S.Compiled M (Asm.program N (pre ++ S.blocks M ++ post)) (Asm.addr (pre ++ S.blocks M ++ post)) := by
  refine ⟨hsupp, fun l hl v => ?_⟩
  have hv := hS.states_complete v
  obtain ⟨hlt, hle⟩ := S.blk_lt hl hv
  set fs := pre ++ S.blocks M ++ post
  have hlen : S.blk l v < fs.length := by
    simp [fs, length_blocks]; omega
  have hget : fs[S.blk l v] = S.compile (M l) v := by
    have h := S.blocks_getElem? M hl hv
    have hlt' : S.blk l v - S.base < (S.blocks M).length := by rw [length_blocks]; exact hlt
    rw [List.getElem?_eq_getElem hlt', Option.some.injEq] at h
    simp only [fs, List.append_assoc]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by simpa [hbase] using hlt')]
    simpa [hbase] using h
  have := codeAt_program N fs (S.blk l v) hlen
  rwa [hget] at this

theorem Spec.blk_le (S : Spec K Γ Λ σ) (l : Λ) (v : σ) :
    S.blk l v ≤ S.base + S.labels.length * S.states.length := by
  by_cases h : l ∈ S.labels ∧ v ∈ S.states
  · have := S.blk_lt h.1 h.2; omega
  · simp [Spec.blk, h]

/-- Every block is a well-formed fragment of a program with `nfr` fragments. -/
theorem Spec.blocks_ok (S : Spec K Γ Λ σ) (M : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ)
    {N nfr : Nat} (hreg : ∀ k, S.reg k < N) (hsym : ∀ γ, S.sym γ < 128)
    (hnfr : S.base + S.labels.length * S.states.length ≤ nfr) (hhalt : S.onHalt ≤ nfr) :
    ∀ f ∈ S.blocks M, f.ok N nfr := by
  intro f hf
  simp only [Spec.blocks, List.mem_flatMap, List.mem_map] at hf
  obtain ⟨l, _, v, _, rfl⟩ := hf
  exact Frag.ok_iff.2 (S.compile_ok hreg hsym (fun l v => (S.blk_le l v).trans hnfr) hhalt _ v)

end Chaitin.TM2C
