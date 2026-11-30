module

public import Chaitin.U2.Random.Copies

/-!
# U2's `step` and `run` are primitive recursive

`exec` and `step` are primitive recursive as written; `run` is, through its copy `runS` in
`Chaitin.U2.Random.Copies`, an iteration of one step on `Result`.
-/

@[expose] public section

namespace Chaitin.U2

variable {α : Type*} [Primcodable α]

section Config

variable {c : α → Config} (hc : Primrec c)
include hc

@[fun_prop]
theorem config_get_primrec {r : α → ℕ} (hr : Primrec r) : Primrec fun a => (c a).get (r a) := by
  unfold Config.get; primrec

@[fun_prop]
theorem config_val_primrec {x : α → Arg} (hx : Primrec x) : Primrec fun a => (c a).val (x a) := by
  unfold Config.val; primrec

@[fun_prop]
theorem config_put_primrec {r v : α → ℕ} (hr : Primrec r) (hv : Primrec v) :
    Primrec fun a => (c a).put (r a) (v a) := by
  unfold Config.put; primrec

@[fun_prop]
theorem config_adv_primrec : Primrec fun a => (c a).adv := by
  unfold Config.adv; primrec

end Config

theorem exec_primrec : Primrec fun p : Program × Instr × Config => exec p.1 p.2.1 p.2.2 := by
  unfold exec; primrec

@[fun_prop]
theorem exec_primrec' {P : α → Program} {i : α → Instr} {c : α → Config} (hP : Primrec P)
    (hi : Primrec i) (hc : Primrec c) : Primrec fun a => exec (P a) (i a) (c a) :=
  exec_primrec.comp (hP.pair (hi.pair hc))

theorem step_primrec : Primrec₂ step := by
  unfold step; primrec

@[fun_prop]
theorem step_primrec' {P : α → Program} {c : α → Config} (hP : Primrec P) (hc : Primrec c) :
    Primrec fun a => step (P a) (c a) :=
  step_primrec.comp hP hc

theorem run_primrec : Primrec fun p : Program × ℕ × Config => run p.1 p.2.1 p.2.2 := by
  rw [Copies.run_eq]; unfold Copies.runS Copies.runF; primrec

@[fun_prop]
theorem run_primrec' {P : α → Program} {n : α → ℕ} {c : α → Config} (hP : Primrec P)
    (hn : Primrec n) (hc : Primrec c) : Primrec fun a => run (P a) (n a) (c a) :=
  run_primrec.comp (hP.pair (hn.pair hc))

theorem start_primrec : Primrec₂ Program.start := by
  unfold Program.start; primrec

@[fun_prop]
theorem start_primrec' {P : α → Program} {d : α → List Bool} (hP : Primrec P)
    (hd : Primrec d) : Primrec fun a => (P a).start (d a) :=
  start_primrec.comp hP hd

end Chaitin.U2
