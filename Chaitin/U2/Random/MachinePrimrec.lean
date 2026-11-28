import Chaitin.U2.Random.Primcodable

/-!
# U2's `step` and `run` are primitive recursive

As for `U` (`Chaitin.Random.MachinePrimrec`): `execS` is `exec` written with eliminators
(`exec_eq`), and `run` is an iteration of one step on `Result` (`run_eq_iterate`).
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

theorem Primrec.config_get {r : α → ℕ} (hr : Primrec r) : Primrec fun a => (c a).get (r a) :=
  (_root_.Primrec.array_getD 0).comp (Primrec.config_regs.comp hc) hr

theorem Primrec.config_val {x : α → Arg} (hx : Primrec x) : Primrec fun a => (c a).val (x a) :=
  (Primrec.arg_elim (f := fun a r => (c a).get r) (g := fun _ k => k) hx
    (Primrec.config_get (hc.comp _root_.Primrec.fst) _root_.Primrec.snd).to₂
    _root_.Primrec₂.right).of_eq fun a => by cases x a <;> rfl

theorem Primrec.config_put {r v : α → ℕ} (hr : Primrec r) (hv : Primrec v) :
    Primrec fun a => (c a).put (r a) (v a) :=
  Primrec.config_mk (Primrec.config_pc.comp hc)
    (_root_.Primrec.array_setIfInBounds.comp (Primrec.config_regs.comp hc)
      (_root_.Primrec.pair hr hv))
    (Primrec.config_input.comp hc)

theorem Primrec.config_adv : Primrec fun a => (c a).adv :=
  Primrec.config_mk (_root_.Primrec.succ.comp (Primrec.config_pc.comp hc))
    (Primrec.config_regs.comp hc) (Primrec.config_input.comp hc)

theorem Primrec.config_withPc {l : α → ℕ} (hl : Primrec l) :
    Primrec fun a => { c a with pc := l a } :=
  Primrec.config_mk hl (Primrec.config_regs.comp hc) (Primrec.config_input.comp hc)

theorem Primrec.config_withInput {d : α → List Bool} (hd : Primrec d) :
    Primrec fun a => { c a with input := d a } :=
  Primrec.config_mk (Primrec.config_pc.comp hc) (Primrec.config_regs.comp hc) hd

end Config

/-- The context `(P, i, c)` of `execS`. -/
private abbrev Ctx := Program × Instr × Config

private theorem ctx_prog {β : Type*} [Primcodable β] : Primrec fun p : Ctx × β => p.1.1 :=
  Primrec.fst.comp Primrec.fst

private theorem ctx_config {β : Type*} [Primcodable β] : Primrec fun p : Ctx × β => p.1.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.fst)

theorem execS_primrec : Primrec fun p : Program × Instr × Config => execS p.1 p.2.1 p.2.2 := by
  unfold execS
  have nxt := Primrec.result_next
  have c := ctx_config (β := ℕ)
  have c3 := ctx_config (β := ℕ × Arg × ℕ)
  have c2 := ctx_config (β := ℕ × Arg)
  have r2 := Primrec.fst.comp (Primrec.snd (α := Ctx) (β := ℕ × Arg))
  refine Primrec.instr_elim (Primrec.fst.comp Primrec.snd) ?_ ?_ ?_ ?_ ?_
  · have ht := Primrec.config_get c3 (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    exact Primrec.ite (Primrec.eq.comp (Primrec.config_get c3 (Primrec.fst.comp Primrec.snd))
        (Primrec.config_val c3 (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.ite (Primrec.nat_lt.comp ht
          (Primrec.array_size.comp (Primrec.program_body.comp ctx_prog)))
        (nxt.comp (Primrec.config_withPc c3 ht)) (Primrec.const _))
      (nxt.comp (Primrec.config_adv c3))
  · exact nxt.comp (Primrec.config_adv (Primrec.config_put c2 r2
      (Primrec.config_val c2 (Primrec.snd.comp Primrec.snd))))
  · exact nxt.comp (Primrec.config_adv (Primrec.config_put c2 r2
      (Primrec.nat_add.comp (Primrec.config_get c2 r2)
        (Primrec.config_val c2 (Primrec.snd.comp Primrec.snd)))))
  · refine Primrec.list_casesOn (h := fun (p : Ctx × ℕ) (q : Bool × List Bool) =>
      .next { (p.1.2.2.put p.2 q.1.toNat).adv with input := q.2 })
      (Primrec.config_input.comp c) (Primrec.const Result.eof) ?_
    have c' := c.comp (Primrec.fst (β := Bool × List Bool))
    exact nxt.comp (Primrec.config_withInput (Primrec.config_adv (Primrec.config_put c'
      (Primrec.snd.comp Primrec.fst) ((Primrec.dom_bool Bool.toNat).comp
        (Primrec.fst.comp Primrec.snd)))) (Primrec.snd.comp Primrec.snd))
  · exact Primrec.ite (Primrec.eq.comp (Primrec.config_input.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const [])) (Primrec.const _) (Primrec.const _)

theorem exec_primrec : Primrec fun p : Program × Instr × Config => exec p.1 p.2.1 p.2.2 :=
  execS_primrec.of_eq fun _ => (exec_eq _ _ _).symm

theorem step_primrec : Primrec₂ step := by
  refine (Primrec.option_casesOn (g := fun (p : Program × Config) (i : Instr) => exec p.1 i p.2)
    (Primrec.array_getElem?.comp (Primrec.program_body.comp Primrec.fst)
      (Primrec.config_pc.comp Primrec.snd))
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
  Primrec.config_mk (Primrec.const 0)
    (Primrec.list_toArray.comp (Primrec.list_map (Primrec.list_range.comp
      (Primrec.program_nregs.comp Primrec.fst)) (Primrec.const 0).to₂))
    Primrec.snd |>.of_eq fun p => by
      simp only [Program.start]
      congr 1
      apply Array.toList_inj.1
      simp [List.map_const']

end Chaitin.U2
