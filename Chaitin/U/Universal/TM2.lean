import Chaitin.Computability.TM2
import Chaitin.U.Universal.Asm

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# Compiling TM2 machines to `U`

A TM2 machine is compiled to fragments of `U` code, with the stacks, symbols and block
numbering of `Chaitin.Computability.TM2`. Push is `(R,s`, pop is `)R`, and peek is a chain of
`=R,s,L`.

`load`, `branch` and `goto` are evaluated by the compiler. `peek` and `pop` dispatch on the
top symbol to code compiled for each possible new state.

`stmt_sim` proves that running a block simulates `TM2.stepAux` for any placement of the
blocks: it only assumes `CodeAt` facts.

The compiler extends `Spec` of `Chaitin.Computability.TM2` with methods (`S.compile`,
`S.eval_sim`, …), so unlike the rest of `U` it lives in `Spec`'s namespace
`Chaitin.Universal.TM2C`, where dot notation finds it.
-/

namespace Chaitin.Universal.TM2C

open Turing Chaitin Chaitin.U Chaitin.U.Universal Asm

variable {K Γ Λ σ : Type}

/-- Jump to `F o`, where `o` is the top of the stack in register `r`, assuming the top is
`none` or in `gs`. -/
def Spec.dispatch (S : Spec K Γ Λ σ) (r : Nat) (F : Option Γ → Frag) : List Γ → Frag
  | [] => F none
  | γ :: gs =>
    [.eq r (.const (S.sym γ)) (.loc (1 + (S.dispatch r F gs).length))] ++ₗ
      S.dispatch r F gs ++ₗ F (some γ)

/-! ## Registers and dispatch -/

/-- The stacks `T` are in their registers. -/
def Spec.StkOK (S : Spec K Γ Λ σ) (c : Config) (T : K → List Γ) : Prop :=
  ∀ k, S.reg k < c.regs.size ∧ c.get (S.reg k) = enc S.sym (T k)

/-- `c` agrees with `bg` on the input and on every register that holds no stack. -/
def Spec.Frame (S : Spec K Γ Λ σ) (bg c : Config) : Prop :=
  c.input = bg.input ∧ c.regs.size = bg.regs.size ∧ ∀ r, (∀ k, S.reg k ≠ r) → c.get r = bg.get r

theorem Spec.stkOK_put [DecidableEq K] (S : Spec K Γ Λ σ) (hS : S.Valid) {c : Config}
    {T : K → List Γ} (h : S.StkOK c T) (k : K) (l : List Γ) :
    S.StkOK (c.put (S.reg k) (enc S.sym l)) (Function.update T k l) := by
  intro k'
  refine ⟨by simpa using (h k').1, ?_⟩
  by_cases hk : k' = k
  · subst hk; simp [Config.get_put_self (h k').1]
  · rw [Config.get_put_ne (fun e => hk (hS.reg_inj e).symm), Function.update_of_ne hk]
    exact (h k').2

theorem Spec.frame_put (S : Spec K Γ Λ σ) {bg c : Config} (h : S.Frame bg c) (k : K) (v : Nat) :
    S.Frame bg (c.put (S.reg k) v) := by
  refine ⟨h.1, by simpa using h.2.1, fun r hr => ?_⟩
  rw [Config.get_put_ne (hr k)]
  exact h.2.2 r hr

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
    have hs := step_frag h1 (j := 0) rfl hc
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
        (by simp [hc]) (by simpa using ho)
        (fun γ' hγ' => by
          have := hmem γ' hγ'
          simp only [List.mem_cons] at this
          rcases this with rfl | h'
          · exact absurd hγ' hoγ
          · exact h')
      exact ⟨q, Reach.step hs (by simpa [Config.adv] using hr), hq⟩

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

/-! ## Blocks and their layout -/

variable [DecidableEq Λ] [DecidableEq σ]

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
  S.blocksOf fun l v => S.compile (M l) v

/-- Where the code for a TM2 configuration starts. -/
def Spec.target (S : Spec K Γ Λ σ) (A : Nat → Nat) : Option Λ → σ → Nat
  | some l, v => A (S.blk l v)
  | none, _ => A S.onHalt

/-- `c` is at the code for `a`, with `a`'s stacks. -/
def Spec.Out (S : Spec K Γ Λ σ) (A : Nat → Nat) (bg : Config)
    (a : TM2.Cfg (fun _ : K => Γ) Λ σ) (c : Config) : Prop :=
  c.pc = S.target A a.l a.var ∧ S.StkOK c a.stk ∧ S.Frame bg c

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

theorem length_blocks (S : Spec K Γ Λ σ) (M : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ) :
    (S.blocks M).length = S.labels.length * S.states.length :=
  S.length_blocksOf _

theorem Spec.blocks_getElem? (S : Spec K Γ Λ σ) (M : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ)
    {l : Λ} {v : σ} (hl : l ∈ S.labels) (hv : v ∈ S.states) :
    (S.blocks M)[S.blk l v - S.base]? = some (S.compile (M l) v) :=
  S.blocksOf_getElem? (fun l v => S.compile (M l) v) hl hv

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

/-- Every block is a well-formed fragment of a program with `nfr` fragments. -/
theorem Spec.blocks_ok (S : Spec K Γ Λ σ) (M : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ)
    {N nfr : Nat} (hreg : ∀ k, S.reg k < N) (hsym : ∀ γ, S.sym γ < 128)
    (hnfr : S.base + S.labels.length * S.states.length ≤ nfr) (hhalt : S.onHalt ≤ nfr) :
    ∀ f ∈ S.blocks M, f.ok N nfr := by
  intro f hf
  simp only [Spec.blocks, Spec.blocksOf, List.mem_flatMap, List.mem_map] at hf
  obtain ⟨l, _, v, _, rfl⟩ := hf
  exact Frag.ok_iff.2 (S.compile_ok hreg hsym (fun l v => (S.blk_le l v).trans hnfr) hhalt _ v)

/-! ## Simulation -/

variable [DecidableEq K]

/-- Running the code for statement `Q` in state `v` simulates `TM2.stepAux Q v T`, in at
least one step. -/
theorem Spec.stmt_sim (S : Spec K Γ Λ σ) (hS : S.Valid) {P : Program} {A : Nat → Nat}
    {bg : Config} :
    ∀ (Q : TM2.Stmt (fun _ : K => Γ) Λ σ) (v : σ) (T : K → List Γ) (c : Config) (p : Nat),
      CodeAt P.body.toList A p (S.compile Q v) → c.pc = p → S.StkOK c T → S.Frame bg c →
      ∃ c', Reach1 P c c' ∧ S.Out A bg (TM2.stepAux Q v T) c'
  | .push k f q, v, T, c, p, h, hc, hT, hF => by
    simp only [Spec.compile] at h
    have hs := step_frag h.app_left (j := 0) rfl hc
    simp only [AInstr.resolve, exec, Config.val, Operand.eval] at hs
    rw [(hT k).2, enc_cons hS.sym_lt] at hs
    have hq := h.app_right
    simp only [List.length_singleton] at hq
    obtain ⟨c', h1, h2⟩ := S.stmt_sim hS q v _ ((c.put (S.reg k) (enc S.sym (f v :: T k))).adv)
      (p + 1) hq (by simp [hc])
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
    have hs := step_frag (c := { c with pc := p' }) h2.app_left (j := 0) rfl rfl
    simp only [AInstr.resolve, exec] at hs
    have hq := h2.app_right
    simp only [List.length_singleton] at hq
    have hget : ({ c with pc := p' } : Config).get (S.reg k) / 128 = enc S.sym (T k).tail := by
      change c.get (S.reg k) / 128 = _
      rw [(hT k).2, enc_div hS.sym_lt]
    rw [hget] at hs
    obtain ⟨c', h3, h4⟩ := S.stmt_sim hS q (f v (T k).head?) _
      (({ c with pc := p' } : Config).put (S.reg k) (enc S.sym (T k).tail)).adv (p' + 1) hq
      (by simp)
      (S.stkOK_put hS (c := { c with pc := p' }) hT k (T k).tail)
      (S.frame_put (c := { c with pc := p' }) hF k _)
    exact ⟨c', h1.trans1 (Reach1.step hs (Reach.of_reach1 h3)), by simpa [TM2.stepAux] using h4⟩
  | .load a q, v, T, c, p, h, hc, hT, hF => by
    simp only [Spec.compile] at h
    obtain ⟨c', h1, h2⟩ := S.stmt_sim hS q (a v) T c p h hc hT hF
    exact ⟨c', h1, by simpa [TM2.stepAux] using h2⟩
  | .branch f q₁ q₂, v, T, c, p, h, hc, hT, hF => by
    simp only [Spec.compile] at h
    cases hf : f v <;> rw [hf] at h <;>
      obtain ⟨c', h1, h2⟩ := S.stmt_sim hS _ v T c p h hc hT hF <;>
      exact ⟨c', h1, by simpa [TM2.stepAux, hf] using h2⟩
  | .goto _, v, T, c, p, h, hc, hT, hF | .halt, v, T, c, p, h, hc, hT, hF => by
    simp only [Spec.compile] at h
    have hs := step_frag h (j := 0) rfl hc
    simp only [AInstr.resolve, Lbl.resolve, exec] at hs
    exact ⟨_, Reach1.step hs (Reach.refl _ _),
      by simpa [TM2.stepAux, Spec.Out, Spec.target, Spec.StkOK, Spec.Frame, Config.get] using
        And.intro hT hF⟩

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
    have hl : l ∈ S.labels := hr.1 l rfl
    have hsupp := @TM2.step_supports _ _ _ _ ⟨l⟩ _ M S.labels.toFinset
      ⟨by simpa using hl, fun l hl => hC.supports l (by simpa using hl)⟩ _ _ hab
      (Finset.some_mem_insertNone.2 (by simpa using hl))
    simp only [TM2.step, Option.some.injEq] at hab
    subst hab
    obtain ⟨hpc, hT, hF⟩ := hr.2
    obtain ⟨c', h1, h2⟩ := S.stmt_sim hS (M l) v T c _ (hC.code l hl v) hpc hT hF
    exact ⟨c', h1, fun l' hl' => by simpa [hl'] using hsupp, h2⟩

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
  refine diverges_of_frequently fun n => ?_
  obtain ⟨_, c', _, _, m, hm, hrun⟩ := key n
  exact ⟨m, c', hm, hrun⟩

end Chaitin.Universal.TM2C
