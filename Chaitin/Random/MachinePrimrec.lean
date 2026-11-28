import Chaitin.Random.Primcodable

/-!
# `step` and `run` are primitive recursive

`execS` is `exec` written with the eliminators of `Chaitin.Random.Primcodable` (`exec_eq`),
and `run` is an iteration of one step on `Result` (`run_eq_iterate`).
-/

namespace Chaitin


/-- `exec` with eliminators. -/
def execS (P : Program) (i : Instr) (c : Config) : Result :=
  i.elim
    (fun l => .next ⟨l, c.regs, c.input⟩)
    (fun r l => .next ⟨l, c.regs.setIfInBounds r (c.pc + 1), c.input⟩)
    (fun r => if c.regs.getD r 0 < P.body.size then .next ⟨c.regs.getD r 0, c.regs, c.input⟩
      else .fatal)
    (fun r x l => if c.regs.getD r 0 % 128 = x.eval c.regs % 128 then .next ⟨l, c.regs, c.input⟩
      else .next ⟨c.pc + 1, c.regs, c.input⟩)
    (fun r x l => if c.regs.getD r 0 % 128 = x.eval c.regs % 128
      then .next ⟨c.pc + 1, c.regs, c.input⟩ else .next ⟨l, c.regs, c.input⟩)
    (fun r => .next ⟨c.pc + 1, c.regs.setIfInBounds r (c.regs.getD r 0 / 128), c.input⟩)
    (fun r x => x.elim
      (fun r2 => .next ⟨c.pc + 1,
        (c.regs.setIfInBounds r (c.regs.getD r 0 * 128 + c.regs.getD r2 0 % 128)).setIfInBounds r2
          ((c.regs.setIfInBounds r (c.regs.getD r 0 * 128 + c.regs.getD r2 0 % 128)).getD r2 0
            / 128), c.input⟩)
      (fun k => .next ⟨c.pc + 1, c.regs.setIfInBounds r (c.regs.getD r 0 * 128 + k % 128),
        c.input⟩))
    (fun r x => .next ⟨c.pc + 1, c.regs.setIfInBounds r (x.eval c.regs), c.input⟩)
    (fun r => List.casesOn (motive := fun _ => Result) c.input .eof fun b bs =>
      .next ⟨c.pc + 1, c.regs.setIfInBounds r (bif b then 1 else 0), bs⟩)
    (.next ⟨c.pc + 1, c.regs, c.input⟩)
    (List.casesOn (motive := fun _ => Result) c.input .halt fun _ _ => .fatal)

theorem exec_eq (P : Program) (i : Instr) (c : Config) : exec P i c = execS P i c := by
  cases i with
  | left r x => cases x <;> rfl
  | read r => cases h : c.input <;> simp [exec, execS, Instr.elim, h, Config.put, Config.adv]
  | halt => cases h : c.input <;> simp [exec, execS, Instr.elim, h]
  | _ => rfl

theorem Primrec.operand_eval : Primrec₂ Operand.eval :=
  (Primrec.operand_elim (f := fun p r => p.1.getD r 0) (g := fun _ k => k) Primrec.snd
    ((Primrec.array_getD 0).comp (Primrec.fst.comp Primrec.fst)
    Primrec.snd).to₂ Primrec₂.right).of_eq fun p => by
      rcases p with ⟨regs, x | x⟩ <;> rfl

section Exec

/-- The context `(P, i, c)` of `execS`, projected. -/
private abbrev Ctx := Program × Instr × Config

variable {β : Type*} [Primcodable β]

private theorem hP : Primrec fun p : Ctx × β => p.1.1 := Primrec.fst.comp Primrec.fst
private theorem hC : Primrec fun p : Ctx × β => p.1.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
private theorem hR : Primrec fun p : Ctx × β => p.1.2.2.regs := Primrec.config_regs.comp hC
private theorem hI : Primrec fun p : Ctx × β => p.1.2.2.input := Primrec.config_input.comp hC
private theorem hPC1 : Primrec fun p : Ctx × β => p.1.2.2.pc + 1 :=
  Primrec.succ.comp (Primrec.config_pc.comp hC)

private theorem hget {f : Ctx × β → ℕ} (hf : Primrec f) :
    Primrec fun p : Ctx × β => p.1.2.2.regs.getD (f p) 0 :=
  (Primrec.array_getD 0).comp hR hf

private theorem hset {g : Ctx × β → Array ℕ} {f v : Ctx × β → ℕ} (hg : Primrec g) (hf : Primrec f)
    (hv : Primrec v) : Primrec fun p : Ctx × β => (g p).setIfInBounds (f p) (v p) :=
  Primrec.array_setIfInBounds.comp hg (Primrec.pair hf hv)

end Exec

theorem execS_primrec : Primrec fun p : Program × Instr × Config => execS p.1 p.2.1 p.2.2 := by
  unfold execS
  have nxt := Primrec.result_next
  have mk := @Primrec.config_mk
  refine Primrec.instr_elim (Primrec.fst.comp Primrec.snd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact nxt.comp (mk Primrec.snd hR hI)
  · exact nxt.comp (mk (Primrec.snd.comp Primrec.snd)
      (hset hR (Primrec.fst.comp Primrec.snd) hPC1) hI)
  · exact Primrec.ite (Primrec.nat_lt.comp (hget Primrec.snd)
        (Primrec.array_size.comp (Primrec.program_body.comp hP)))
      (nxt.comp (mk (hget Primrec.snd) hR hI)) (Primrec.const _)
  · exact Primrec.ite (Primrec.eq.comp
        (Primrec.nat_mod.comp (hget (Primrec.fst.comp Primrec.snd)) (Primrec.const 128))
        (Primrec.nat_mod.comp (Primrec.operand_eval.comp hR
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const 128)))
      (nxt.comp (mk (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hR hI))
      (nxt.comp (mk hPC1 hR hI))
  · exact Primrec.ite (Primrec.eq.comp
        (Primrec.nat_mod.comp (hget (Primrec.fst.comp Primrec.snd)) (Primrec.const 128))
        (Primrec.nat_mod.comp (Primrec.operand_eval.comp hR
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const 128)))
      (nxt.comp (mk hPC1 hR hI))
      (nxt.comp (mk (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hR hI))
  · exact nxt.comp (mk hPC1 (hset hR Primrec.snd
      (Primrec.nat_div.comp (hget Primrec.snd) (Primrec.const 128))) hI)
  · refine Primrec.operand_elim (Primrec.snd.comp Primrec.snd) ?_ ?_
    · have c' : Primrec fun p : (Ctx × (ℕ × Operand)) × ℕ => p.1.1.2.2 :=
        Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      have regs := Primrec.config_regs.comp c'
      have r := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst (α := Ctx × (ℕ × Operand))
        (β := ℕ)))
      have g := fun {f : (Ctx × (ℕ × Operand)) × ℕ → ℕ} (hf : Primrec f) =>
        (Primrec.array_getD 0).comp regs hf
      have regs1 := Primrec.array_setIfInBounds.comp regs (Primrec.pair r
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (g r) (Primrec.const 128))
          (Primrec.nat_mod.comp (g Primrec.snd) (Primrec.const 128))))
      exact nxt.comp (mk (Primrec.succ.comp (Primrec.config_pc.comp c'))
        (Primrec.array_setIfInBounds.comp regs1 (Primrec.pair Primrec.snd
          (Primrec.nat_div.comp ((Primrec.array_getD 0).comp regs1 Primrec.snd)
            (Primrec.const 128))))
        (Primrec.config_input.comp c'))
    · have c' : Primrec fun p : (Ctx × (ℕ × Operand)) × ℕ => p.1.1.2.2 :=
        Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      have regs := Primrec.config_regs.comp c'
      have r := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst (α := Ctx × (ℕ × Operand))
        (β := ℕ)))
      exact nxt.comp (mk (Primrec.succ.comp (Primrec.config_pc.comp c'))
        (Primrec.array_setIfInBounds.comp regs (Primrec.pair r
          (Primrec.nat_add.comp (Primrec.nat_mul.comp ((Primrec.array_getD 0).comp regs r)
            (Primrec.const 128)) (Primrec.nat_mod.comp Primrec.snd (Primrec.const 128)))))
        (Primrec.config_input.comp c'))
  · exact nxt.comp (mk hPC1 (hset hR (Primrec.fst.comp Primrec.snd)
      (Primrec.operand_eval.comp hR (Primrec.snd.comp Primrec.snd))) hI)
  · refine Primrec.list_casesOn (h := fun (p : Ctx × ℕ) (q : Bool × List Bool) =>
      Result.next ⟨p.1.2.2.pc + 1, p.1.2.2.regs.setIfInBounds p.2 (bif q.1 then 1 else 0), q.2⟩)
      (hI (β := ℕ)) (Primrec.const Result.eof) ?_
    have c' : Primrec fun p : (Ctx × ℕ) × (Bool × List Bool) => p.1.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    exact nxt.comp (mk (Primrec.succ.comp (Primrec.config_pc.comp c'))
      (Primrec.array_setIfInBounds.comp (Primrec.config_regs.comp c')
        (Primrec.pair (Primrec.snd.comp Primrec.fst)
          (Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0))))
      (Primrec.snd.comp Primrec.snd))
  · exact nxt.comp (mk (Primrec.succ.comp (Primrec.config_pc.comp
      (Primrec.snd.comp Primrec.snd))) (Primrec.config_regs.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.config_input.comp (Primrec.snd.comp Primrec.snd)))
  · exact Primrec.list_casesOn (Primrec.config_input.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const _) (Primrec.const _).to₂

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

end Chaitin
