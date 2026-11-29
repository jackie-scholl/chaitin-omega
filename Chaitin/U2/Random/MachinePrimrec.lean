import Chaitin.U2.Random.Primcodable

/-!
# U2's `step` and `run` are primitive recursive

`execS` is `exec` written with eliminators (`exec_eq`), so `exec` and `step` are primitive
recursive, and `run` is an iteration of one step on `Result` (`run_eq_iterate`), so it is too.
-/

namespace Chaitin.U2

/-- `exec` with eliminators in place of `match`. -/
def execS (P : Program) (i : Instr) (c : Config) : Result :=
  i.elim
    (fun r x t => if c.get r = c.val x then
        (if c.get t < P.body.size then .next { c with pc := c.get t } else .fatal)
      else .next c.adv)
    (fun r x => .next (c.put r (c.val x)).adv)
    (fun r x => .next (c.put r (c.get r + c.val x)).adv)
    (fun r => List.casesOn (motive := fun _ => Result) c.input .eof fun b bs =>
      .next { (c.put r b.toNat).adv with input := bs })
    (if c.input = [] then .halt else .fatal)

theorem exec_eq (P : Program) (i : Instr) (c : Config) : exec P i c = execS P i c := by
  cases i with
  | read r => obtain ⟨_, _, _ | _⟩ := c <;> rfl
  | _ => rfl

section Config

variable {α : Type*} [Primcodable α] {c : α → Config} (hc : Primrec c)
include hc

theorem config_get_primrec {r : α → ℕ} (hr : Primrec r) : Primrec fun a => (c a).get (r a) :=
  (Primrec.array_getD 0).comp (config_regs_primrec.comp hc) hr

theorem config_val_primrec {x : α → Arg} (hx : Primrec x) : Primrec fun a => (c a).val (x a) :=
  (arg_elim_primrec (f := fun a r => (c a).get r) (g := fun _ k => k) hx
    (config_get_primrec (hc.comp Primrec.fst) Primrec.snd).to₂
    Primrec₂.right).of_eq fun a => by cases x a <;> rfl

theorem config_put_primrec {r v : α → ℕ} (hr : Primrec r) (hv : Primrec v) :
    Primrec fun a => (c a).put (r a) (v a) :=
  config_mk_primrec (config_pc_primrec.comp hc)
    (Primrec.array_setIfInBounds.comp (config_regs_primrec.comp hc)
      (Primrec.pair hr hv))
    (config_input_primrec.comp hc)

theorem config_adv_primrec : Primrec fun a => (c a).adv :=
  config_mk_primrec (Primrec.succ.comp (config_pc_primrec.comp hc))
    (config_regs_primrec.comp hc) (config_input_primrec.comp hc)

theorem config_withPc_primrec {l : α → ℕ} (hl : Primrec l) :
    Primrec fun a => { c a with pc := l a } :=
  config_mk_primrec hl (config_regs_primrec.comp hc) (config_input_primrec.comp hc)

theorem config_withInput_primrec {d : α → List Bool} (hd : Primrec d) :
    Primrec fun a => { c a with input := d a } :=
  config_mk_primrec (config_pc_primrec.comp hc) (config_regs_primrec.comp hc) hd

end Config

/-- The context `(P, i, c)` of `execS`. -/
private abbrev Ctx := Program × Instr × Config

private theorem ctx_prog {β : Type*} [Primcodable β] : Primrec fun p : Ctx × β => p.1.1 :=
  Primrec.fst.comp Primrec.fst

private theorem ctx_config {β : Type*} [Primcodable β] : Primrec fun p : Ctx × β => p.1.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.fst)

theorem execS_primrec : Primrec fun p : Program × Instr × Config => execS p.1 p.2.1 p.2.2 := by
  unfold execS
  have nxt := result_next_primrec
  have c := ctx_config (β := ℕ)
  have c3 := ctx_config (β := ℕ × Arg × ℕ)
  have c2 := ctx_config (β := ℕ × Arg)
  have r2 := Primrec.fst.comp (Primrec.snd (α := Ctx) (β := ℕ × Arg))
  refine instr_elim_primrec (Primrec.fst.comp Primrec.snd) ?_ ?_ ?_ ?_ ?_
  · have ht := config_get_primrec c3 (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    exact Primrec.ite (Primrec.eq.comp (config_get_primrec c3 (Primrec.fst.comp Primrec.snd))
        (config_val_primrec c3 (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.ite (Primrec.nat_lt.comp ht
          (Primrec.array_size.comp (program_body_primrec.comp ctx_prog)))
        (nxt.comp (config_withPc_primrec c3 ht)) (Primrec.const _))
      (nxt.comp (config_adv_primrec c3))
  · exact nxt.comp (config_adv_primrec (config_put_primrec c2 r2
      (config_val_primrec c2 (Primrec.snd.comp Primrec.snd))))
  · exact nxt.comp (config_adv_primrec (config_put_primrec c2 r2
      (Primrec.nat_add.comp (config_get_primrec c2 r2)
        (config_val_primrec c2 (Primrec.snd.comp Primrec.snd)))))
  · refine Primrec.list_casesOn (h := fun (p : Ctx × ℕ) (q : Bool × List Bool) =>
      .next { (p.1.2.2.put p.2 q.1.toNat).adv with input := q.2 })
      (config_input_primrec.comp c) (Primrec.const Result.eof) ?_
    have c' := c.comp (Primrec.fst (β := Bool × List Bool))
    exact nxt.comp (config_withInput_primrec (config_adv_primrec (config_put_primrec c'
      (Primrec.snd.comp Primrec.fst) ((Primrec.dom_bool Bool.toNat).comp
        (Primrec.fst.comp Primrec.snd)))) (Primrec.snd.comp Primrec.snd))
  · exact Primrec.ite (Primrec.eq.comp (config_input_primrec.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const [])) (Primrec.const _) (Primrec.const _)

theorem exec_primrec : Primrec fun p : Program × Instr × Config => exec p.1 p.2.1 p.2.2 :=
  execS_primrec.of_eq fun _ => (exec_eq _ _ _).symm

theorem step_primrec : Primrec₂ step := by
  refine (Primrec.option_casesOn (g := fun (p : Program × Config) (i : Instr) => exec p.1 i p.2)
    (Primrec.array_getElem?.comp (program_body_primrec.comp Primrec.fst)
      (config_pc_primrec.comp Primrec.snd))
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
  result_elim_primrec Primrec.snd (step_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.const _) (Primrec.const _) (Primrec.const _)

theorem run_primrec : Primrec fun p : Program × ℕ × Config => run p.1 p.2.1 p.2.2 :=
  (Primrec.nat_iterate (h := fun (p : Program × ℕ × Config) => runF p.1)
    (Primrec.fst.comp Primrec.snd)
    (result_next_primrec.comp (Primrec.snd.comp Primrec.snd))
    (runF_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).of_eq
    fun _ => (run_eq_iterate _ _ _).symm

theorem start_primrec : Primrec₂ Program.start :=
  config_mk_primrec (Primrec.const 0)
    (Primrec.list_toArray.comp (Primrec.list_map (Primrec.list_range.comp
      (program_nregs_primrec.comp Primrec.fst)) (Primrec.const 0).to₂))
    Primrec.snd |>.of_eq fun p => by
      simp only [Program.start]
      congr 1
      apply Array.toList_inj.1
      simp [List.map_const']

end Chaitin.U2
