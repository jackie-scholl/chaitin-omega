import Chaitin.U2.Universal.TM2Code

/-!
# Running compiled TM2 code

The stacks of a TM2 machine sit in their registers (`StkOK`), and the other registers below the
scratch registers keep their values (`Frame`). `stmt_sim` proves that running a block compiled
by `Chaitin.U2.Universal.TM2Code` simulates `TM2.stepAux`, for any placement of the blocks: it
only assumes `CodeAt` facts. `eval_sim` and `diverges_sim` lift it to whole runs, and
`compiled_layout` places the blocks with `layout`.
-/

namespace Chaitin.U2.Universal.TM2ToU2

open Turing Chaitin.U2 Chaitin.Compile.TM2C

variable {K Γ Λ σ : Type}

variable [DecidableEq Λ] [DecidableEq σ]

/-! ## Stacks in registers -/

/-- The stacks `T` are in their registers. -/
def StkOK (S : Spec K Γ Λ σ) (c : Config) (T : K → List Γ) : Prop :=
  ∀ k, S.reg k < c.regs.size ∧ c.get (S.reg k) = enc S.sym (T k)

/-- `c` agrees with `bg` on the input and on every register below `M` that holds no stack. -/
def Frame (S : Spec K Γ Λ σ) (M : Nat) (bg c : Config) : Prop :=
  c.input = bg.input ∧ c.regs.size = bg.regs.size ∧
    ∀ r, r < M → (∀ k, S.reg k ≠ r) → c.get r = bg.get r

omit [DecidableEq Λ] [DecidableEq σ] in
/-- `c'` agrees with `c` below `M`. -/
theorem stk_frame_same {S : Spec K Γ Λ σ} {M : Nat} (hM : ∀ k, S.reg k < M) {bg c c' : Config}
    {T : K → List Γ} (hT : StkOK S c T) (hF : Frame S M bg c) (hsz : c'.regs.size = c.regs.size)
    (hin : c'.input = c.input) (hr : ∀ r, r < M → c'.get r = c.get r) :
    StkOK S c' T ∧ Frame S M bg c' :=
  ⟨fun k => ⟨hsz ▸ (hT k).1, (hr _ (hM k)).trans (hT k).2⟩,
    hin.trans hF.1, hsz.trans hF.2.1, fun r hr' hk => (hr r hr').trans (hF.2.2 r hr' hk)⟩

omit [DecidableEq Λ] [DecidableEq σ] in
/-- `c'` agrees with `c` below `M`, except that stack `k` is now `l`. -/
theorem stk_frame_update [DecidableEq K] {S : Spec K Γ Λ σ} (hS : S.Valid) {M : Nat}
    (hM : ∀ k, S.reg k < M) {bg c c' : Config} {T : K → List Γ} (hT : StkOK S c T)
    (hF : Frame S M bg c) (k : K) (l : List Γ) (hsz : c'.regs.size = c.regs.size)
    (hin : c'.input = c.input) (hk : c'.get (S.reg k) = enc S.sym l)
    (hr : ∀ r, r < M → r ≠ S.reg k → c'.get r = c.get r) :
    StkOK S c' (Function.update T k l) ∧ Frame S M bg c' := by
  refine ⟨fun k' => ⟨hsz ▸ (hT k').1, ?_⟩, hin.trans hF.1, hsz.trans hF.2.1,
    fun r hr' hk' => (hr r hr' (hk' k).symm).trans (hF.2.2 r hr' hk')⟩
  by_cases e : k' = k
  · subst e; simpa using hk
  · rw [Function.update_of_ne e, hr _ (hM k') (fun h => e (hS.reg_inj h))]
    exact (hT k').2

/-! ## Dispatch -/

omit [DecidableEq Λ] [DecidableEq σ] in
/-- Dispatch on the digit in `M + 3`, the top code of `o`: it reaches the code for `o`,
changing only register `M`. -/
theorem dispatch_spec {S : Spec K Γ Λ σ} (hS : S.Valid) {P : Program} {M : Nat}
    {F : Option Γ → Nat → List Instr} (hF : ∀ o p, F o p ≠ []) (o : Option Γ) :
    ∀ (gs : List Γ) (p : Nat) (c : Config), CodeAt P p (dispatch S M F gs p) → c.pc = p →
      M + 3 < c.regs.size → c.get (M + 3) = topCode S.sym o → (∀ γ, o = some γ → γ ∈ gs) →
      ∃ c', Reach P c c' ∧ CodeAt P c'.pc (F o c'.pc) ∧ c'.input = c.input ∧
        c'.regs.size = c.regs.size ∧ ∀ r, r ≠ M → c'.get r = c.get r
  | [], p, c, h, hc, _, _, hmem => by
    cases o with
    | none => exact ⟨c, Reach.refl P c, by rw [hc]; exact h, rfl, rfl, fun _ _ => rfl⟩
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
    set c1 := (c.put M (Config.val c (.const t))).adv
    have r1 : Reach P c c1 := Reach.at h2 (j := 0) rfl (by simp [hc]) (exec_set _ _ _ _)
      (Reach.refl _ _)
    have g1 : c1.get (M + 3) = c.get (M + 3) := by simp only [c1]; regs
    by_cases hoγ : o = some γ
    · subst hoγ
      have hM1 : c1.get M = t := by simp only [c1]; regs
      have hj : exec P (.eq (M + 3) (.const (S.sym γ)) M) c1 = .next { c1 with pc := t } := by
        rw [← hM1]
        exact exec_eq_jump P (x := .const (S.sym γ)) (by rw [g1, ho]; rfl) (by rw [hM1]; exact ht)
      refine ⟨{ c1 with pc := t }, r1.trans (Reach.at h2 (j := 1) rfl (by simp [c1, hc]) hj
        (Reach.refl _ _)), hFγ, by simp [c1], by simp [c1], fun r hr => ?_⟩
      simp only [get_mk, c1]; regs
    · have hne : c1.get (M + 3) ≠ Config.val c1 (.const (S.sym γ)) := by
        rw [g1, ho]; exact topCode_ne hS hoγ
      have r2 : Reach P c1 c1.adv := Reach.at h2 (j := 1) rfl (by simp [c1, hc])
        (exec_eq_next _ hne) (Reach.refl _ _)
      obtain ⟨c', r3, hc', i3, z3, k3⟩ := dispatch_spec hS hF o gs (p + 2) c1.adv hd
        (by simp [c1, hc]) (by simp [c1, hsz]) (by rw [get_adv, g1, ho])
        (fun γ' hγ' => by
          rcases List.mem_cons.1 (hmem γ' hγ') with rfl | h'
          · exact absurd hγ' hoγ
          · exact h')
      refine ⟨c', r1.trans (r2.trans r3), hc', by rw [i3]; simp [c1], by rw [z3]; simp [c1],
        fun r hr => ?_⟩
      rw [k3 r hr]; simp only [get_adv, c1]; regs

omit [DecidableEq Λ] [DecidableEq σ] in
/-- `divmod` on stack `k` at label `p`, then `&R,Q` when `pop`, then a dispatch on the digit: the
run reaches the code for the top symbol of stack `k`, which is popped when `pop`. -/
theorem divmod_dispatch_run [DecidableEq K] {S : Spec K Γ Λ σ} (hS : S.Valid) {M : Nat}
    (hM : ∀ k, S.reg k < M) {P : Program} {bg : Config} (hsz : M + 4 < bg.regs.size)
    {F : Option Γ → Nat → List Instr} (hF : ∀ o p, F o p ≠ []) (k : K) (pop : Bool)
    {T : K → List Γ} {c : Config} {p : Nat}
    (h : CodeAt P p (divmod M p (S.reg k) ++
      (if pop then [.set (S.reg k) (.reg (M + 2))] else []) ++
      dispatch S M F S.syms (p + 15 + if pop then 1 else 0)))
    (hc : c.pc = p) (hT : StkOK S c T) (hFr : Frame S M bg c) :
    ∃ c', Reach1 P c c' ∧ CodeAt P c'.pc (F (T k).head? c'.pc) ∧
      StkOK S c' (Function.update T k (if pop then (T k).tail else T k)) ∧ Frame S M bg c' := by
  have hc0 : c.regs.size = bg.regs.size := hFr.2.1
  have hr := hM k
  have hd : CodeAt P (p + 15 + if pop then 1 else 0)
      (dispatch S M F S.syms (p + 15 + if pop then 1 else 0)) :=
    codeAt_right h (by cases pop <;> simp)
  have hlt : p + 15 + (if pop then 1 else 0) < P.body.size := by
    have := hd.lt_size (j := 0) (List.length_pos_iff.2 (dispatch_ne_nil S M hF _ _)); omega
  obtain ⟨c1, r1, ho1⟩ := divmod_run h.left.left (by omega) hr hc (by omega)
  have hkept : ∀ r, r < M → c1.get r = c.get r := fun r hr' =>
    ho1.kept r ⟨by omega, by omega, by omega, by omega⟩
  have hdig : c1.get (M + 3) = topCode S.sym (T k).head? := by
    rw [ho1.digit, (hT k).2, enc_mod hS.sym_lt]
  obtain ⟨c2, r2, p2, z2, i2, d2, g2, k2⟩ : ∃ c2, Reach P c1 c2 ∧
      c2.pc = p + 15 + (if pop then 1 else 0) ∧ c2.regs.size = c.regs.size ∧
      c2.input = c.input ∧ c2.get (M + 3) = topCode S.sym (T k).head? ∧
      c2.get (S.reg k) = enc S.sym (if pop then (T k).tail else T k) ∧
      ∀ r, r < M → r ≠ S.reg k → c2.get r = c.get r := by
    cases pop with
    | false =>
      exact ⟨c1, Reach.refl _ _, by simp [ho1.pc], ho1.size, ho1.input, hdig,
        by simp [hkept _ hr, (hT k).2], fun r hr' _ => hkept r hr'⟩
    | true =>
      set c2 := (c1.put (S.reg k) (Config.val c1 (.reg (M + 2)))).adv
      have r2 : Reach P c1 c2 := Reach.at (codeAt_right h.left rfl) (j := 0) rfl
        (by simp [ho1.pc]) (exec_set _ _ _ _) (Reach.refl _ _)
      refine ⟨c2, r2, by simp [c2, ho1.pc], by simp [c2, ho1.size], by simp [c2, ho1.input],
        ?_, ?_, fun r hrM hrk => ?_⟩
      · simp only [c2, get_adv]
        rw [get_put_ne (by omega)]
        exact hdig
      · change c2.get (S.reg k) = enc S.sym (T k).tail
        simp only [c2, get_adv, val_reg]
        rw [get_put_self (by rw [ho1.size]; omega), ho1.quot, (hT k).2, enc_div hS.sym_lt]
      · simp only [c2]; regs
        exact hkept r hrM
  obtain ⟨c3, r3, hc3, i3, z3, k3⟩ := dispatch_spec hS hF (T k).head? S.syms _ c2 hd p2
    (by rw [z2]; omega) d2 (fun γ _ => hS.syms_complete γ)
  obtain ⟨hT3, hF3⟩ := stk_frame_update hS hM hT hFr k (if pop then (T k).tail else T k)
    (by rw [z3, z2]) (by rw [i3, i2]) (by rw [k3 _ (by omega), g2])
    (fun r hrM hrk => by rw [k3 r (by omega), k2 r hrM hrk])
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

/-- The hypotheses about the machine and the program: the labels are closed under the
machine's jumps, every block is in place, and every block label is a label of the program. -/
structure Compiled (S : Spec K Γ Λ σ) (M : Nat) (TM : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ)
    (P : Program) (A : Nat → Nat) : Prop where
  supports : ∀ l ∈ S.labels, TM2.SupportsStmt S.labels.toFinset (TM l)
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
    have hc0 : c.regs.size = bg.regs.size := hF.2.1
    obtain ⟨c1, r1, p1, i1, z1, g1, k1⟩ := dbl_run 7 p h.left.left c hc (hT k).1
    have hs := (hS.sym_lt (f v))
    set c2 := (c1.put (S.reg k) (c1.get (S.reg k) + Config.val c1 (.const (S.sym (f v))))).adv
    have r2 : Reach1 P c1 c2 := Reach1.at (codeAt_right h.left rfl) (j := 0) rfl
      (by simp [p1, dbl7]) (exec_add _ _ _ _) (Reach.refl _ _)
    have g2 : c2.get (S.reg k) = enc S.sym (f v :: T k) := by
      simp only [c2, get_adv, val_const]
      rw [get_put_self (by rw [z1]; exact (hT k).1), g1, (hT k).2, ← enc_cons hS.sym_lt,
        Nat.mod_eq_of_lt hs]
    obtain ⟨hT2, hF2⟩ := stk_frame_update hS hM hT hF k (f v :: T k) (by simp [c2, z1])
      (by simp [c2, i1]) g2 (fun r _ hr => by simp only [c2]; regs; exact k1 r hr)
    obtain ⟨c', r3, ho⟩ := stmt_sim hS hM hsz hA hH q v _ c2 (p + 8)
      (codeAt_right h (by simp [dbl7])) (by simp [c2, p1]) hT2 hF2
    exact ⟨c', r1.trans1 (r2.trans (Reach.of_reach1 r3)), by simpa using ho⟩
  | .peek k f q, v, T, c, p, h, hc, hT, hF => by
    simp only [compile] at h
    obtain ⟨c1, r1, hc1, hT1, hF1⟩ := divmod_dispatch_run hS hM hsz
      (fun o p => compile_ne_nil S M A q (f v o) p) k false (by simpa using h) hc hT hF
    obtain ⟨c', r2, ho⟩ := stmt_sim hS hM hsz hA hH q (f v (T k).head?) _ c1 c1.pc hc1 rfl hT1 hF1
    exact ⟨c', r1.trans (Reach.of_reach1 r2), by simpa using ho⟩
  | .pop k f q, v, T, c, p, h, hc, hT, hF => by
    simp only [compile] at h
    obtain ⟨c1, r1, hc1, hT1, hF1⟩ := divmod_dispatch_run hS hM hsz
      (fun o p => compile_ne_nil S M A q (f v o) p) k true (by simpa using h) hc hT hF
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
    have hc0 : c.regs.size = bg.regs.size := hF.2.1
    refine ⟨_, jmpTo_run h hc (by omega) (hA _ _), ?_⟩
    obtain ⟨hT', hF'⟩ := stk_frame_same (c' := { c.put M (A (S.blk (f v) v)) with
      pc := A (S.blk (f v) v) }) hM hT hF (by simp) rfl (fun r hr => by simp only [get_mk]; regs)
    exact ⟨by simp [target], hT', hF'⟩
  | .halt, v, T, c, p, h, hc, hT, hF => by
    simp only [compile] at h
    have hc0 : c.regs.size = bg.regs.size := hF.2.1
    refine ⟨_, jmpTo_run h hc (by omega) hH, ?_⟩
    obtain ⟨hT', hF'⟩ := stk_frame_same (c' := { c.put M (A S.onHalt) with pc := A S.onHalt })
      hM hT hF (by simp) rfl (fun r hr => by simp only [get_mk]; regs)
    exact ⟨by simp [target], hT', hF'⟩

variable [DecidableEq K] {S : Spec K Γ Λ σ} {M : Nat} {TM : Λ → TM2.Stmt (fun _ : K => Γ) Λ σ}
  {P : Program} {A : Nat → Nat} {bg : Config}

/-- One TM2 step is at least one step of U2. -/
theorem step_sim (hS : S.Valid) (hM : ∀ k, S.reg k < M) (hsz : M + 4 < bg.regs.size)
    (hC : Compiled S M TM P A) {a b : TM2.Cfg (fun _ : K => Γ) Λ σ} {c : Config}
    (hr : Rel S M A bg a c) (hab : TM2.step TM a = some b) :
    ∃ c', Reach1 P c c' ∧ Rel S M A bg b c' := by
  obtain ⟨lo, v, T⟩ := a
  cases lo with
  | none => simp [TM2.step] at hab
  | some l =>
    have hl : l ∈ S.labels := hr.1 l rfl
    have hsupp := @TM2.step_supports _ _ _ _ ⟨l⟩ _ TM S.labels.toFinset
      ⟨by simpa using hl, fun l hl => hC.supports l (by simpa using hl)⟩ _ _ hab
      (Finset.some_mem_insertNone.2 (by simpa using hl))
    simp only [TM2.step, Option.some.injEq] at hab
    subst hab
    obtain ⟨hpc, hT, hF⟩ := hr.2
    obtain ⟨c', h1, h2⟩ := stmt_sim hS hM hsz hC.blk_lt hC.halt_lt (TM l) v T c _
      (hC.code l hl v) hpc hT hF
    exact ⟨c', h1, fun l' hl' => by simpa [hl'] using hsupp, h2⟩

theorem reaches_sim (hS : S.Valid) (hM : ∀ k, S.reg k < M) (hsz : M + 4 < bg.regs.size)
    (hC : Compiled S M TM P A) {a b : TM2.Cfg (fun _ : K => Γ) Λ σ}
    (hab : StateTransition.Reaches (TM2.step TM) a b) {c : Config} (hr : Rel S M A bg a c) :
    ∃ c', Reach P c c' ∧ Rel S M A bg b c' := by
  induction hab with
  | refl => exact ⟨c, Reach.refl P c, hr⟩
  | tail _ hbc ih =>
    obtain ⟨c1, h1, r1⟩ := ih
    obtain ⟨c2, h2, r2⟩ := step_sim hS hM hsz hC r1 hbc
    exact ⟨c2, h1.trans (Reach.of_reach1 h2), r2⟩

/-- When the machine halts, U2 reaches the `onHalt` code with the final stacks. -/
theorem eval_sim (hS : S.Valid) (hM : ∀ k, S.reg k < M) (hsz : M + 4 < bg.regs.size)
    (hC : Compiled S M TM P A) {a b : TM2.Cfg (fun _ : K => Γ) Λ σ}
    (hab : b ∈ StateTransition.eval (TM2.step TM) a) {c : Config} (hr : Rel S M A bg a c) :
    ∃ c', Reach P c c' ∧ Rel S M A bg b c' :=
  reaches_sim hS hM hsz hC (StateTransition.mem_eval.1 hab).1 hr

/-- When the machine runs forever, U2 never halts. -/
theorem diverges_sim (hS : S.Valid) (hM : ∀ k, S.reg k < M) (hsz : M + 4 < bg.regs.size)
    (hC : Compiled S M TM P A) {a : TM2.Cfg (fun _ : K => Γ) Λ σ}
    (ha : ¬ (StateTransition.eval (TM2.step TM) a).Dom) {c : Config} (hr : Rel S M A bg a c) :
    ∀ n, run P n c ≠ .halt := by
  have key : ∀ n, ∃ b c', StateTransition.Reaches (TM2.step TM) a b ∧ Rel S M A bg b c' ∧
      ∃ m, n ≤ m ∧ run P m c = .next c' := by
    intro n
    induction n with
    | zero => exact ⟨a, c, Relation.ReflTransGen.refl, hr, 0, le_rfl, rfl⟩
    | succ n ih =>
      obtain ⟨b, c1, hb, r1, m, hm, hrun⟩ := ih
      cases hs : TM2.step TM b with
      | none =>
        exact absurd (Part.dom_iff_mem.2 ⟨b, StateTransition.mem_eval.2 ⟨hb, hs⟩⟩) ha
      | some b' =>
        obtain ⟨c2, ⟨k, hk⟩, r2⟩ := step_sim hS hM hsz hC r1 hs
        refine ⟨b', c2, hb.tail hs, r2, m + (k + 1), by omega, ?_⟩
        rw [run_add, hrun]
        exact hk
  intro n hn
  obtain ⟨_, c', _, _, m, hm, hrun⟩ := key n
  have := run_stopped (by simp) hn hm
  rw [hrun] at this
  cases this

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
    (hsupp : ∀ l ∈ S.labels, TM2.SupportsStmt S.labels.toFinset (TM l))
    (hl : LenOK (pre ++ blocks S M TM ++ post)) :
    Compiled S M TM (layout N (pre ++ blocks S M TM ++ post))
      (addrs N (pre ++ blocks S M TM ++ post)) := by
  refine ⟨hsupp, fun l hl' v => ?_, fun _ _ => addrs_lt N hl _, addrs_lt N hl _⟩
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
