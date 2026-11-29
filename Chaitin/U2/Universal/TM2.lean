import Chaitin.Compile.Sim
import Chaitin.U2.Universal.TM2Code

/-!
# Running compiled TM2 code

The stacks of a TM2 machine sit in their registers (`StkOK`), and the other registers below the
scratch registers keep their values (`Frame`). `stmt_sim` proves that running a block compiled
by `Chaitin.U2.Universal.TM2Code` simulates `TM2.stepAux`, for any placement of the blocks: it
only assumes `CodeAt` facts. `eval_sim` and `diverges_sim` lift it to whole runs with the
generic lemmas of `Chaitin.Compile.Sim`, and `compiled_layout` places the blocks with `layout`.
-/

namespace Chaitin.U2.Universal.TM2ToU2

open Turing Chaitin.U2 Chaitin.Compile.TM2C

variable {K Γ Λ σ : Type}

variable [DecidableEq Λ] [DecidableEq σ]

/-! ## Stacks in registers -/

/-- The stacks `T` are in their registers. -/
structure StkOK (S : Spec K Γ Λ σ) (c : Config) (T : K → List Γ) : Prop where
  lt : ∀ k, S.reg k < c.regs.size
  get : ∀ k, c.get (S.reg k) = enc S.sym (T k)

/-- `c` agrees with `bg` on the input and on every register below `M` that holds no stack. -/
structure Frame (S : Spec K Γ Λ σ) (M : Nat) (bg c : Config) : Prop where
  input : c.input = bg.input
  size : c.regs.size = bg.regs.size
  get : ∀ r, r < M → (∀ k, S.reg k ≠ r) → c.get r = bg.get r

omit [DecidableEq Λ] [DecidableEq σ] in
/-- `c'` agrees with `c` below `M`. -/
theorem stk_frame_same {S : Spec K Γ Λ σ} {M : Nat} (hM : ∀ k, S.reg k < M) {bg c c' : Config}
    {T : K → List Γ} (hT : StkOK S c T) (hF : Frame S M bg c) (hA : Agree c c' (M ≤ ·)) :
    StkOK S c' T ∧ Frame S M bg c' :=
  ⟨⟨fun k => hA.size ▸ hT.lt k, fun k => (hA.get _ (Nat.not_le.2 (hM k))).trans (hT.get k)⟩,
    hA.input.trans hF.input, hA.size.trans hF.size,
    fun r hr' hk => (hA.get r (Nat.not_le.2 hr')).trans (hF.get r hr' hk)⟩

omit [DecidableEq Λ] [DecidableEq σ] in
/-- `c'` agrees with `c` below `M`, except that stack `k` is now `l`. -/
theorem stk_frame_update [DecidableEq K] {S : Spec K Γ Λ σ} (hS : S.Valid) {M : Nat}
    (hM : ∀ k, S.reg k < M) {bg c c' : Config} {T : K → List Γ} (hT : StkOK S c T)
    (hF : Frame S M bg c) (k : K) (l : List Γ) (hA : Agree c c' fun r => M ≤ r ∨ r = S.reg k)
    (hk : c'.get (S.reg k) = enc S.sym l) :
    StkOK S c' (Function.update T k l) ∧ Frame S M bg c' := by
  refine ⟨⟨fun k' => hA.size ▸ hT.lt k', fun k' => ?_⟩, hA.input.trans hF.input,
    hA.size.trans hF.size, fun r hr' hk' => (hA.get r ?_).trans (hF.get r hr' hk')⟩
  · by_cases e : k' = k
    · subst e; simpa using hk
    · have := hM k'
      rw [Function.update_of_ne e, hA.get _ (by rintro (h | h) <;> [omega; exact e (hS.reg_inj h)])]
      exact hT.get k'
  · rintro (h | h)
    · omega
    · exact hk' k h.symm

/-! ## Dispatch -/

omit [DecidableEq Λ] [DecidableEq σ] in
/-- Dispatch on the digit in `M + 3`, the top code of `o`: it reaches the code for `o`,
changing only register `M`. -/
theorem dispatch_spec {S : Spec K Γ Λ σ} (hS : S.Valid) {P : Program} {M : Nat}
    {F : Option Γ → Nat → List Instr} (hF : ∀ o p, F o p ≠ []) (o : Option Γ) :
    ∀ (gs : List Γ) (p : Nat) (c : Config), CodeAt P p (dispatch S M F gs p) → c.pc = p →
      M + 3 < c.regs.size → c.get (M + 3) = topCode S.sym o → (∀ γ, o = some γ → γ ∈ gs) →
      ∃ c', Reach P c c' ∧ CodeAt P c'.pc (F o c'.pc) ∧ Agree c c' (· = M)
  | [], p, c, h, hc, _, _, hmem => by
    cases o with
    | none => exact ⟨c, Reach.refl P c, by rw [hc]; exact h, Agree.refl _ _⟩
    | some γ => simpa using hmem γ rfl
  | γ :: gs, p, c, h, hc, hsz, ho, hmem => by
    simp only [dispatch] at h
    set d := dispatch S M F gs (p + 2)
    set t := p + 2 + d.length
    have h2 : CodeAt P p [.set M (.const t), .eq (M + 3) (.const (S.sym γ)) M] := h.left.left
    have hd : CodeAt P (p + 2) d := codeAt_right h.left rfl
    have hFγ : CodeAt P t (F (some γ) t) := codeAt_right h (by simp [t]; omega)
    have ht : t < P.body.size := by
      have := hFγ.lt_size (j := 0) (List.length_pos_iff.2 (hF _ _)); omega
    have g : (c.put M t).get (M + 3) = c.get (M + 3) := Config.get_put_ne (by omega)
    by_cases hoγ : o = some γ
    · subst hoγ
      exact ⟨_, Reach.of_reach1 (jmpIf_yes h2 hc (by omega) (by rw [g, ho]; rfl) ht), hFγ,
        agree_put (W := (· = M)) c t rfl t⟩
    · obtain ⟨c', r3, hc', k3⟩ := dispatch_spec hS hF o gs (p + 2)
        { c.put M t with pc := p + 2 } hd rfl (by simp; omega) (by rw [Config.get_mk, g, ho])
        (fun γ' hγ' => by
          rcases List.mem_cons.1 (hmem γ' hγ') with rfl | h'
          · exact absurd hγ' hoγ
          · exact h')
      exact ⟨c', (Reach.of_reach1 (jmpIf_no h2 hc (by rw [g, ho]; exact topCode_ne hS hoγ))).trans
        r3, hc', (agree_put (W := (· = M)) c t rfl _).trans k3⟩

omit [DecidableEq Λ] [DecidableEq σ] in
/-- `divmod` on stack `k` at label `p`, then `&R,Q` when `pop`, then a dispatch on the digit: the
run reaches the code for the top symbol of stack `k`, which is popped when `pop`. -/
theorem divmod_dispatch_run [DecidableEq K] {S : Spec K Γ Λ σ} (hS : S.Valid) {M : Nat}
    (hM : ∀ k, S.reg k < M) {P : Program} {bg : Config} (hsz : M + 4 < bg.regs.size)
    {F : Option Γ → Nat → List Instr} (hF : ∀ o p, F o p ≠ []) (k : K) (pop : Bool)
    {T : K → List Γ} {c : Config} {p : Nat}
    (h : CodeAt P p (readTop S M F k pop p))
    (hc : c.pc = p) (hT : StkOK S c T) (hFr : Frame S M bg c) :
    ∃ c', Reach1 P c c' ∧ CodeAt P c'.pc (F (T k).head? c'.pc) ∧
      StkOK S c' (Function.update T k (if pop then (T k).tail else T k)) ∧ Frame S M bg c' := by
  have hc0 : c.regs.size = bg.regs.size := hFr.size
  have hr := hM k
  set q := p + (divmodPop M p (S.reg k) pop).length
  have hd : CodeAt P q (dispatch S M F S.syms q) := codeAt_right h rfl
  have hq : p + (divmod M p (S.reg k)).length ≤ q := by
    simp only [q, divmodPop, List.length_append]; omega
  have hlt : q < P.body.size := by
    have := hd.lt_size (j := 0) (List.length_pos_iff.2 (dispatch_ne_nil S M hF _ _)); omega
  obtain ⟨c1, r1, ho1⟩ := divmod_run h.left.left (by omega) hr hc (by omega)
  have a1 : Agree c c1 fun r => M ≤ r ∨ r = S.reg k :=
    ⟨ho1.agree.input, ho1.agree.size, fun r hr' => ho1.get_lt (by omega)⟩
  have hdig : c1.get (M + 3) = topCode S.sym (T k).head? := by
    rw [ho1.digit, hT.get k, enc_mod hS.sym_lt]
  obtain ⟨c2, r2, p2, d2, g2, a2⟩ : ∃ c2, Reach P c1 c2 ∧ c2.pc = q ∧
      c2.get (M + 3) = topCode S.sym (T k).head? ∧
      c2.get (S.reg k) = enc S.sym (if pop then (T k).tail else T k) ∧
      Agree c c2 fun r => M ≤ r ∨ r = S.reg k := by
    cases pop with
    | false =>
      exact ⟨c1, Reach.refl _ _, by simp [q, ho1.pc], hdig, by simp [ho1.get_lt hr, hT.get k], a1⟩
    | true =>
      set c2 := (c1.put (S.reg k) (Config.val c1 (.reg (M + 2)))).adv
      have r2 : Reach P c1 c2 := Reach.at (codeAt_right h.left rfl) (j := 0) rfl
        (by simp [ho1.pc]) (exec_set _ _ _ _) (Reach.refl _ _)
      refine ⟨c2, r2, by simp [q, c2, ho1.pc], ?_, ?_, a1.trans (agree_put c1 _ (.inr rfl) _)⟩
      · simp only [c2, Config.get_adv]
        rw [Config.get_put_ne (by omega)]
        exact hdig
      · change c2.get (S.reg k) = enc S.sym (T k).tail
        simp only [c2, Config.get_adv, Config.val_reg]
        rw [Config.get_put_self (by rw [ho1.agree.size]; omega), ho1.quot, hT.get k,
          enc_div hS.sym_lt]
  obtain ⟨c3, r3, hc3, a3⟩ := dispatch_spec hS hF (T k).head? S.syms _ c2 hd p2
    (by rw [a2.size]; omega) d2 (fun γ _ => hS.syms_complete γ)
  obtain ⟨hT3, hF3⟩ := stk_frame_update hS hM hT hFr k (if pop then (T k).tail else T k)
    (a2.trans ⟨a3.input, a3.size, fun r hr' => a3.get r (by omega)⟩)
    (by rw [a3.get _ (by omega), g2])
  exact ⟨c3, r1.trans (r2.trans r3), hc3, hT3, hF3⟩

/-! ## Simulation -/

/-- Where the code for a TM2 configuration starts. -/
def target (S : Spec K Γ Λ σ) (A : Nat → Nat) : Option Λ → σ → Nat
  | some l, v => A (S.blk l v)
  | none, _ => A S.onHalt

/-- `c` is at the code for `a`, with `a`'s stacks. -/
def Out (S : Spec K Γ Λ σ) (M : Nat) (A : Nat → Nat) (bg : Config)
    (a : TM2.Cfg (fun _ : K => Γ) Λ σ) (c : Config) : Prop :=
  c.pc = target S A a.l a.var ∧ StkOK S c a.stk ∧ Frame S M bg c

/-- `c` is at the code for `a`, whose label (if any) has a block. -/
def Rel (S : Spec K Γ Λ σ) (M : Nat) (A : Nat → Nat) (bg : Config)
    (a : TM2.Cfg (fun _ : K => Γ) Λ σ) (c : Config) : Prop :=
  (∀ l, a.l = some l → l ∈ S.labels) ∧ Out S M A bg a c

/-- The hypotheses about the program: every block is in place, and every block label is a label
of the program. -/
structure Compiled (S : Spec K Γ Λ σ) (M : Nat) (TM : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ)
    (P : Program) (A : Nat → Nat) : Prop where
  code : ∀ l ∈ S.labels, ∀ v, CodeAt P (A (S.blk l v)) (compile S M A (TM l) v (A (S.blk l v)))
  blk_lt : ∀ l v, A (S.blk l v) < P.body.size
  halt_lt : A S.onHalt < P.body.size

/-- Running the code for statement `Q` in state `v` simulates `TM2.stepAux Q v T`, in at
least one step. -/
theorem stmt_sim [DecidableEq K] {S : Spec K Γ Λ σ} (hS : S.Valid) {M : Nat}
    (hM : ∀ k, S.reg k < M) {P : Program} {A : Nat → Nat} {bg : Config}
    (hsz : M + 4 < bg.regs.size) (hA : ∀ l v, A (S.blk l v) < P.body.size)
    (hH : A S.onHalt < P.body.size) :
    ∀ (Q : TM2.Stmt (fun _ : K => Γ) Λ σ) (v : σ) (T : K → List Γ) (c : Config) (p : Nat),
      CodeAt P p (compile S M A Q v p) → c.pc = p → StkOK S c T → Frame S M bg c →
      ∃ c', Reach1 P c c' ∧ Out S M A bg (TM2.stepAux Q v T) c'
  | .push k f q, v, T, c, p, h, hc, hT, hF => by
    simp only [compile] at h
    set c2 := execStraight (pushCode (S.reg k) (S.sym (f v))) c
    have r2 : Reach P c c2 := straight_run h.left (by simp [pushCode, dbl7, Instr.straight]) hc
    have hd : ∀ r, (execStraight (dbl7 (S.reg k)) c).get r =
        if r = S.reg k then c.get (S.reg k) * 2 ^ 7 else c.get r :=
      get_execStraight_dbl (c := c) 7 (hT.lt k)
    have hk := hT.lt k
    have g2 : c2.get (S.reg k) = enc S.sym (f v :: T k) := by
      simp only [c2, pushCode]; regs
      simp only [hd, ↓reduceIte]
      rw [hT.get k, ← enc_cons hS.sym_lt, Nat.mod_eq_of_lt (hS.sym_lt _)]
      rfl
    obtain ⟨hT2, hF2⟩ := stk_frame_update hS hM hT hF k (f v :: T k)
      ⟨by simp [c2], by simp [c2], fun r hr => by
        simp only [not_or] at hr; simp only [c2, pushCode]; regs; simp [hd, hr.2]⟩ g2
    obtain ⟨c', r3, ho⟩ := stmt_sim hS hM hsz hA hH q v _ c2 _ (codeAt_right h rfl)
      (by simp [c2, hc]) hT2 hF2
    exact ⟨c', r2.trans1 r3, by simpa using ho⟩
  | .peek k f q, v, T, c, p, h, hc, hT, hF => by
    simp only [compile] at h
    obtain ⟨c1, r1, hc1, hT1, hF1⟩ := divmod_dispatch_run hS hM hsz
      (fun o p => compile_ne_nil S M A q (f v o) p) k false h hc hT hF
    obtain ⟨c', r2, ho⟩ := stmt_sim hS hM hsz hA hH q (f v (T k).head?) _ c1 c1.pc hc1 rfl hT1 hF1
    exact ⟨c', r1.trans (Reach.of_reach1 r2), by simpa using ho⟩
  | .pop k f q, v, T, c, p, h, hc, hT, hF => by
    simp only [compile] at h
    obtain ⟨c1, r1, hc1, hT1, hF1⟩ := divmod_dispatch_run hS hM hsz
      (fun o p => compile_ne_nil S M A q (f v o) p) k true h hc hT hF
    obtain ⟨c', r2, ho⟩ := stmt_sim hS hM hsz hA hH q (f v (T k).head?) _ c1 c1.pc hc1 rfl hT1 hF1
    exact ⟨c', r1.trans (Reach.of_reach1 r2), by simpa using ho⟩
  | .load a q, v, T, c, p, h, hc, hT, hF => by
    simp only [compile] at h
    obtain ⟨c', h1, h2⟩ := stmt_sim hS hM hsz hA hH q (a v) T c p h hc hT hF
    exact ⟨c', h1, by simpa using h2⟩
  | .branch f q₁ q₂, v, T, c, p, h, hc, hT, hF => by
    simp only [compile] at h
    cases hf : f v <;> rw [hf] at h <;>
      obtain ⟨c', h1, h2⟩ := stmt_sim hS hM hsz hA hH _ v T c p h hc hT hF <;>
      exact ⟨c', h1, by simpa [hf] using h2⟩
  | .goto f, v, T, c, p, h, hc, hT, hF => by
    simp only [compile] at h
    have hc0 : c.regs.size = bg.regs.size := hF.size
    refine ⟨_, jmpTo_run h hc (by omega) (hA _ _), ?_⟩
    obtain ⟨hT', hF'⟩ := stk_frame_same hM hT hF (agree_put c _ (Nat.le_refl M) _)
    exact ⟨by simp [target], hT', hF'⟩
  | .halt, v, T, c, p, h, hc, hT, hF => by
    simp only [compile] at h
    have hc0 : c.regs.size = bg.regs.size := hF.size
    refine ⟨_, jmpTo_run h hc (by omega) hH, ?_⟩
    obtain ⟨hT', hF'⟩ := stk_frame_same hM hT hF (agree_put c _ (Nat.le_refl M) _)
    exact ⟨by simp [target], hT', hF'⟩

variable [DecidableEq K] {S : Spec K Γ Λ σ} {M : Nat} {TM : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ}
  {P : Program} {A : Nat → Nat} {bg : Config}

/-- One TM2 step is at least one step of U2. -/
theorem step_sim (hS : S.Valid) (hM : ∀ k, S.reg k < M) (hsz : M + 4 < bg.regs.size)
    (hC : Compiled S M TM P A) (hsupp : ∀ l ∈ S.labels, TM2.SupportsStmt S.labels.toFinset (TM l))
    {a b : TM2.Cfg (fun _ : K => Γ) Λ σ} {c : Config}
    (hr : Rel S M A bg a c) (hab : TM2.step TM a = some b) :
    ∃ c', Reach1 P c c' ∧ Rel S M A bg b c' := by
  obtain ⟨lo, v, T⟩ := a
  cases lo with
  | none => simp [TM2.step] at hab
  | some l =>
    have hl : l ∈ S.labels := hr.1 l rfl
    have hs := @TM2.step_supports _ _ _ _ ⟨l⟩ _ TM S.labels.toFinset
      ⟨by simpa using hl, fun l hl => hsupp l (by simpa using hl)⟩ _ _ hab
      (Finset.some_mem_insertNone.2 (by simpa using hl))
    simp only [TM2.step, Option.some.injEq] at hab
    subst hab
    obtain ⟨hpc, hT, hF⟩ := hr.2
    obtain ⟨c', h1, h2⟩ := stmt_sim hS hM hsz hC.blk_lt hC.halt_lt (TM l) v T c _
      (hC.code l hl v) hpc hT hF
    exact ⟨c', h1, fun l' hl' => by simpa [hl'] using hs, h2⟩

/-- When the machine halts, U2 reaches the `onHalt` code with the final stacks. -/
theorem eval_sim (hS : S.Valid) (hM : ∀ k, S.reg k < M) (hsz : M + 4 < bg.regs.size)
    (hC : Compiled S M TM P A) (hsupp : ∀ l ∈ S.labels, TM2.SupportsStmt S.labels.toFinset (TM l))
    {a b : TM2.Cfg (fun _ : K => Γ) Λ σ} (hab : b ∈ StateTransition.eval (TM2.step TM) a)
    {c : Config} (hr : Rel S M A bg a c) : ∃ c', Reach P c c' ∧ Rel S M A bg b c' :=
  Compile.eval_sim (Reach.refl P) (fun h1 h2 => h1.trans (Reach.of_reach1 h2))
    (step_sim hS hM hsz hC hsupp) hab hr

/-- A run with infinitely many steps never halts. -/
theorem run_ne_halt_of_chain {g : ℕ → Config} (h : ∀ n, Reach1 P (g n) (g (n + 1))) (n : ℕ) :
    run P n (g 0) ≠ .halt := by
  have key : ∀ n, ∃ m, n ≤ m ∧ run P m (g 0) = .next (g n) := by
    intro n
    induction n with
    | zero => exact ⟨0, le_rfl, rfl⟩
    | succ n ih =>
      obtain ⟨m, hm, hrun⟩ := ih
      obtain ⟨k, hk⟩ := h n
      exact ⟨m + (k + 1), by omega, by rw [run_add, hrun]; exact hk⟩
  intro hn
  obtain ⟨m, hm, hrun⟩ := key n
  have := run_stopped (by simp) hn hm
  rw [hrun] at this
  cases this

/-- When the machine runs forever, U2 never halts. -/
theorem diverges_sim (hS : S.Valid) (hM : ∀ k, S.reg k < M) (hsz : M + 4 < bg.regs.size)
    (hC : Compiled S M TM P A) (hsupp : ∀ l ∈ S.labels, TM2.SupportsStmt S.labels.toFinset (TM l))
    {a : TM2.Cfg (fun _ : K => Γ) Λ σ} (ha : ¬ (StateTransition.eval (TM2.step TM) a).Dom)
    {c : Config} (hr : Rel S M A bg a c) : ∀ n, run P n c ≠ .halt := by
  obtain ⟨g, rfl, hg⟩ := Compile.diverges_sim (step_sim hS hM hsz hC hsupp) ha hr
  exact run_ne_halt_of_chain hg

/-! ## Blocks in a laid-out program -/

omit [DecidableEq K] in
theorem lenOK_blocks (S : Spec K Γ Λ σ) (M : Nat) (TM : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ) :
    LenOK (blocks S M TM) := by
  intro f hf A p
  simp only [blocks, Spec.blocksOf, List.mem_flatMap, List.mem_map] at hf
  obtain ⟨l, _, v, _, rfl⟩ := hf
  exact length_compile S M A _ (TM l) v p 0

omit [DecidableEq K] in
theorem blocks_ok (S : Spec K Γ Λ σ) {M N : Nat} (TM : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ)
    (hreg : ∀ k, S.reg k < N) (hN : M + 4 < N) :
    ∀ f ∈ blocks S M TM, ∀ A p, ∀ i ∈ f A p, i.ok N = true := by
  intro f hf A p
  simp only [blocks, Spec.blocksOf, List.mem_flatMap, List.mem_map] at hf
  obtain ⟨l, _, v, _, rfl⟩ := hf
  exact compile_ok S A hreg hN (TM l) v p

omit [DecidableEq K] in
/-- The blocks laid out as pieces `S.base, S.base + 1, …` of a program. -/
theorem compiled_layout (hS : S.Valid) (N : Nat) (pre post : List Piece)
    (hbase : pre.length = S.base)
    (hl : LenOK (pre ++ blocks S M TM ++ post)) :
    Compiled S M TM (layout N (pre ++ blocks S M TM ++ post))
      (addrs N (pre ++ blocks S M TM ++ post)) := by
  refine ⟨fun l hl' v => ?_, fun _ _ => addrs_lt N hl _, addrs_lt N hl _⟩
  have hv := hS.states_complete v
  obtain ⟨hlt, hle⟩ := S.blk_lt hl' hv
  set fs := pre ++ blocks S M TM ++ post
  have hlb : (blocks S M TM).length = S.labels.length * S.states.length := S.length_blocksOf _
  have hlen : S.blk l v < fs.length := by simp [fs, hlb]; omega
  have hget : fs[S.blk l v] = fun A p => compile S M A (TM l) v p := by
    have h : (blocks S M TM)[S.blk l v - S.base]? = some fun A => compile S M A (TM l) v :=
      S.blocksOf_getElem? (fun l v A => compile S M A (TM l) v) hl' hv
    have hlt' : S.blk l v - S.base < (blocks S M TM).length := by rw [hlb]; exact hlt
    rw [List.getElem?_eq_getElem hlt', Option.some.injEq] at h
    simp only [fs, List.append_assoc]
    rw [List.getElem_append_right (by omega),
      List.getElem_append_left (by simpa [hbase] using hlt')]
    simpa [hbase] using h
  have := codeAt_layout N hl (S.blk l v) hlen
  rwa [hget] at this

end Chaitin.U2.Universal.TM2ToU2
