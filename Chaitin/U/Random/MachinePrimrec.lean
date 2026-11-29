import Chaitin.U.Random.Primcodable

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# `step` and `run` are primitive recursive

`execS` is `exec` written with the eliminators of `Chaitin.U.Random.Primcodable` (`exec_eq`),
and `run` is an iteration of one step on `Result` (`run_eq_iterate`).
-/

namespace Chaitin.U


/-- `exec` with eliminators in place of `match`. -/
def execS (P : Program) (i : Instr) (c : Config) : Result :=
  i.elim
    (fun l => .next { c with pc := l })
    (fun r l => .next { c.put r (c.pc + 1) with pc := l })
    (fun r => if c.get r < P.body.size then .next { c with pc := c.get r } else .fatal)
    (fun r x l => if c.get r % 128 = c.val x % 128 then .next { c with pc := l } else .next c.adv)
    (fun r x l => if c.get r % 128 = c.val x % 128 then .next c.adv else .next { c with pc := l })
    (fun r => .next (c.put r (c.get r / 128)).adv)
    (fun r x =>
      let c1 := c.put r (c.get r * 128 + c.val x % 128)
      x.elim (fun r2 => .next (c1.put r2 (c1.get r2 / 128)).adv) fun _ => .next c1.adv)
    (fun r x => .next (c.put r (c.val x)).adv)
    (fun r => List.casesOn (motive := fun _ => Result) c.input .eof fun b bs =>
      .next { (c.put r (if b then 1 else 0)).adv with input := bs })
    (.next c.adv)
    (if c.input = [] then .halt else .fatal)

theorem exec_eq (P : Program) (i : Instr) (c : Config) : exec P i c = execS P i c := by
  cases i with
  | left r x => cases x <;> rfl
  | read r => obtain ⟨_, _, _ | _⟩ := c <;> rfl
  | _ => rfl

theorem _root_.Primrec.operand_eval : Primrec₂ Operand.eval :=
  (Primrec.operand_elim (f := fun p r => p.1.getD r 0) (g := fun _ k => k) Primrec.snd
    ((Primrec.array_getD 0).comp (Primrec.fst.comp Primrec.fst)
    Primrec.snd).to₂ Primrec₂.right).of_eq fun p => by
      rcases p with ⟨regs, x | x⟩ <;> rfl

section Config

variable {α : Type*} [Primcodable α] {c : α → Config} (hc : Primrec c)
include hc

theorem _root_.Primrec.config_get {r : α → ℕ} (hr : Primrec r) : Primrec fun a => (c a).get (r a) :=
  (Primrec.array_getD 0).comp (Primrec.config_regs.comp hc) hr

theorem _root_.Primrec.config_val {x : α → Operand} (hx : Primrec x) :
    Primrec fun a => (c a).val (x a) :=
  Primrec.operand_eval.comp (Primrec.config_regs.comp hc) hx

theorem _root_.Primrec.config_put {r v : α → ℕ} (hr : Primrec r) (hv : Primrec v) :
    Primrec fun a => (c a).put (r a) (v a) :=
  Primrec.config_mk (Primrec.config_pc.comp hc)
    (Primrec.array_setIfInBounds.comp (Primrec.config_regs.comp hc) (Primrec.pair hr hv))
    (Primrec.config_input.comp hc)

theorem _root_.Primrec.config_adv : Primrec fun a => (c a).adv :=
  Primrec.config_mk (Primrec.succ.comp (Primrec.config_pc.comp hc))
    (Primrec.config_regs.comp hc) (Primrec.config_input.comp hc)

theorem _root_.Primrec.config_withPc {l : α → ℕ} (hl : Primrec l) :
    Primrec fun a => { c a with pc := l a } :=
  Primrec.config_mk hl (Primrec.config_regs.comp hc) (Primrec.config_input.comp hc)

theorem _root_.Primrec.config_withInput {d : α → List Bool} (hd : Primrec d) :
    Primrec fun a => { c a with input := d a } :=
  Primrec.config_mk (Primrec.config_pc.comp hc) (Primrec.config_regs.comp hc) hd

end Config

section Exec

/-- The context `(P, i, c)` of `execS`, with the arguments of a branch. -/
private abbrev Ctx := Program × Instr × Config

variable {β : Type*} [Primcodable β]

private theorem ctx_prog : Primrec fun p : Ctx × β => p.1.1 := Primrec.fst.comp Primrec.fst

private theorem ctx_config : Primrec fun p : Ctx × β => p.1.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.fst)

end Exec

theorem execS_primrec : Primrec fun p : Program × Instr × Config => execS p.1 p.2.1 p.2.2 := by
  unfold execS
  have nxt := Primrec.result_next
  have c := ctx_config (β := ℕ)
  have c3 := ctx_config (β := ℕ × Operand × ℕ)
  have c2 := ctx_config (β := ℕ × Operand)
  have hcmp : PrimrecPred fun p : Ctx × (ℕ × Operand × ℕ) =>
      p.1.2.2.get p.2.1 % 128 = p.1.2.2.val p.2.2.1 % 128 :=
    Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.config_get c3 (Primrec.fst.comp Primrec.snd))
      (Primrec.const 128))
      (Primrec.nat_mod.comp (Primrec.config_val c3 (Primrec.fst.comp (Primrec.snd.comp
        Primrec.snd))) (Primrec.const 128))
  have hjmp := nxt.comp (Primrec.config_withPc c3 (Primrec.snd.comp (Primrec.snd.comp
    Primrec.snd)))
  have hadv := nxt.comp (Primrec.config_adv c3)
  have r2 := Primrec.fst.comp (Primrec.snd (α := Ctx) (β := ℕ × Operand))
  have c1 := Primrec.config_put c2 r2 (Primrec.nat_add.comp (Primrec.nat_mul.comp
    (Primrec.config_get c2 r2) (Primrec.const 128)) (Primrec.nat_mod.comp
      (Primrec.config_val c2 (Primrec.snd.comp Primrec.snd)) (Primrec.const 128)))
  refine Primrec.instr_elim (Primrec.fst.comp Primrec.snd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact nxt.comp (Primrec.config_withPc c Primrec.snd)
  · exact nxt.comp (Primrec.config_withPc (Primrec.config_put ctx_config
      (Primrec.fst.comp Primrec.snd) (Primrec.succ.comp (Primrec.config_pc.comp ctx_config))) (Primrec.snd.comp Primrec.snd))
  · exact Primrec.ite (Primrec.nat_lt.comp (Primrec.config_get c Primrec.snd)
        (Primrec.array_size.comp (Primrec.program_body.comp ctx_prog)))
      (nxt.comp (Primrec.config_withPc c (Primrec.config_get c Primrec.snd))) (Primrec.const _)
  · exact Primrec.ite hcmp hjmp hadv
  · exact Primrec.ite hcmp hadv hjmp
  · exact nxt.comp (Primrec.config_adv (Primrec.config_put c Primrec.snd
      (Primrec.nat_div.comp (Primrec.config_get c Primrec.snd) (Primrec.const 128))))
  · refine Primrec.operand_elim (Primrec.snd.comp Primrec.snd) ?_ ?_
    · have c1' := c1.comp (Primrec.fst (β := ℕ))
      exact nxt.comp (Primrec.config_adv (Primrec.config_put c1' Primrec.snd
        (Primrec.nat_div.comp (Primrec.config_get c1' Primrec.snd) (Primrec.const 128))))
    · exact nxt.comp (Primrec.config_adv (c1.comp Primrec.fst))
  · exact nxt.comp (Primrec.config_adv (Primrec.config_put c2 r2
      (Primrec.config_val ctx_config (Primrec.snd.comp Primrec.snd))))
  · refine Primrec.list_casesOn (h := fun (p : Ctx × ℕ) (q : Bool × List Bool) =>
      .next { (p.1.2.2.put p.2 (if q.1 then 1 else 0)).adv with input := q.2 })
      (Primrec.config_input.comp c) (Primrec.const Result.eof) ?_
    have c' := c.comp (Primrec.fst (β := Bool × List Bool))
    exact nxt.comp (Primrec.config_withInput (Primrec.config_adv (Primrec.config_put c'
      (Primrec.snd.comp Primrec.fst) (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)))) (Primrec.snd.comp Primrec.snd))
  · exact nxt.comp (Primrec.config_adv (Primrec.snd.comp Primrec.snd))
  · exact Primrec.ite (Primrec.eq.comp (Primrec.config_input.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const [])) (Primrec.const _) (Primrec.const _)

theorem exec_primrec : Primrec fun p : Program × Instr × Config => exec p.1 p.2.1 p.2.2 :=
  execS_primrec.of_eq fun _ => (exec_eq _ _ _).symm

theorem step_primrec : Primrec₂ step := by
  refine (Primrec.option_casesOn (g := fun (p : Program × Config) (i : Instr) => exec p.1 i p.2) (Primrec.array_getElem?.comp
      (Primrec.program_body.comp Primrec.fst) (Primrec.config_pc.comp Primrec.snd))
    (Primrec.const Result.fatal)
    (exec_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))))).of_eq fun p => ?_
  rcases p with ⟨P, c⟩
  simp only [step]
  cases P.body[c.pc]? <;> rfl

/-- One step on results: `halt`, `fatal` and `eof` are fixed points. -/
def runF (P : Program) (r : Result) : Result := r.elim (step P) .halt .fatal .eof

theorem run_eq_iterate (P : Program) (n : ℕ) (c : Config) :
    run P n c = (runF P)^[n] (.next c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, show runF P (.next c) = step P c from rfl]
    simp only [run]
    cases h : step P c with
    | next c' => exact ih c'
    | halt => exact (Function.iterate_fixed (f := runF P) rfl n).symm
    | fatal => exact (Function.iterate_fixed (f := runF P) rfl n).symm
    | eof => exact (Function.iterate_fixed (f := runF P) rfl n).symm

theorem runF_primrec : Primrec₂ runF :=
  Primrec.result_elim Primrec.snd (step_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.const _) (Primrec.const _) (Primrec.const _)

theorem run_primrec : Primrec fun p : Program × ℕ × Config => run p.1 p.2.1 p.2.2 :=
  (Primrec.nat_iterate (h := fun (p : Program × ℕ × Config) => runF p.1)
    (Primrec.fst.comp Primrec.snd)
    (Primrec.result_next.comp (Primrec.snd.comp Primrec.snd))
    (runF_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).of_eq
    fun _ => (run_eq_iterate _ _ _).symm

theorem start_primrec : Primrec₂ Program.start :=
  Primrec.config_mk (Primrec.const 0) (Primrec.program_init.comp Primrec.fst) Primrec.snd

end Chaitin.U
