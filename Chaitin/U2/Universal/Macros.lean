import Chaitin.U2.Universal.CodeAt

/-!
# U2 macros

U2 has no unconditional jump, no jump to a constant label and no division. The TM2 compiler
(`Chaitin.U2.Universal.TM2`) builds them from `=`, `&` and `+`, with scratch registers above
some `M`:

* `jmpTo M v`: `&T,v =T,T,T`, a jump to label `v`, with `T = M`; the same `&T,v` before any
  `=r,x,T` is a conditional jump (`jmpIf_yes`, `jmpIf_no`);
* `divmod M a x`, placed at label `a`: `Q := x / 128` and `D := x % 128`, with `Q = M + 2`,
  `D = M + 3` and a counter `S = M + 4`. It counts `S` up from 0 to `x`, keeping
  `S = 128 Q + D` with `D < 128`, so it uses only equality tests.
-/

namespace Chaitin.U2.Universal

open Chaitin.U2

/-! ## Jumps -/

/-- Jump to label `v`, using register `M` as scratch. -/
def jmpTo (M v : Nat) : List Instr := [.set M (.const v), .eq M (.reg M) M]

theorem jmpTo_run {P : Program} {M v q : Nat} (h : CodeAt P q (jmpTo M v)) {c : Config}
    (hc : c.pc = q) (hM : M < c.regs.size) (hv : v < P.body.size) :
    Reach1 P c { c.put M v with pc := v } := by
  refine Reach1.at h (j := 0) rfl (by simp [hc]) (exec_set _ _ _ _) ?_
  refine Reach.at h (j := 1) rfl (by simp [hc]) (exec_eq_jump _ rfl (by regs; exact hv)) ?_
  have : (c.put M (Config.val c (.const v))).adv.get M = v := by regs
  rw [this]
  exact Reach.refl _ _

/-- `&M,t =r,x,M` at `q` when `r` holds `x` (after the `&`): a jump to label `t`. -/
theorem jmpIf_yes {P : Program} {M t r q : Nat} {x : Arg}
    (h : CodeAt P q [.set M (.const t), .eq r x M]) {c : Config} (hc : c.pc = q)
    (hM : M < c.regs.size) (he : (c.put M t).get r = (c.put M t).val x)
    (ht : t < P.body.size) : Reach1 P c { c.put M t with pc := t } := by
  refine Reach1.at h (j := 0) rfl (by simp [hc]) (exec_set _ _ _ _) ?_
  have hMt : (c.put M (Config.val c (.const t))).adv.get M = t := by regs
  refine Reach.at h (j := 1) rfl (by simp [hc]) (exec_eq_jump _ he (by rw [hMt]; exact ht)) ?_
  rw [hMt]
  exact Reach.refl _ _

/-- `&M,t =r,x,M` at `q` when `r` does not hold `x`: on to `q + 2`. -/
theorem jmpIf_no {P : Program} {M t r q : Nat} {x : Arg}
    (h : CodeAt P q [.set M (.const t), .eq r x M]) {c : Config} (hc : c.pc = q)
    (he : (c.put M t).get r ≠ (c.put M t).val x) :
    Reach1 P c { c.put M t with pc := q + 2 } := by
  refine Reach1.at h (j := 0) rfl (by simp [hc]) (exec_set _ _ _ _) ?_
  refine Reach.at h (j := 1) rfl (by simp [hc]) (exec_eq_next _ he) ?_
  subst hc
  exact Reach.refl _ _

/-! ## Division by 128 -/

/-- The start of `divmod`: `Q, D, S := 0`. -/
def divInit (M : Nat) : List Instr :=
  [.set (M + 2) (.const 0), .set (M + 3) (.const 0), .set (M + 4) (.const 0)]

/-- The loop of `divmod`, at label `loop`: to `done` when `S = x`; otherwise `S, D := S + 1,
D + 1`, then to `carry` when `D = 128`, and back to `loop` otherwise. -/
def divStep (M x loop carry done : Nat) : List Instr :=
  [.set M (.const done), .eq (M + 4) (.reg x) M,
   .add (M + 4) (.const 1), .add (M + 3) (.const 1),
   .set M (.const carry), .eq (M + 3) (.const 128) M] ++ jmpTo M loop

/-- The carry of `divmod`: `D := 0`, `Q := Q + 1`, and back to `loop`. -/
def divCarry (M loop : Nat) : List Instr :=
  [.set (M + 3) (.const 0), .add (M + 2) (.const 1)] ++ jmpTo M loop

@[simp] theorem length_divInit (M : Nat) : (divInit M).length = 3 := rfl

@[simp] theorem length_divStep (M x l c d : Nat) : (divStep M x l c d).length = 8 := rfl

@[simp] theorem length_divCarry (M l : Nat) : (divCarry M l).length = 4 := rfl

/-- The label of the loop of `divmod M a x`. -/
def divLoopAt (M a : Nat) : Nat := a + (divInit M).length

/-- The label of the carry of `divmod M a x`. -/
def divCarryAt (M a : Nat) : Nat := divLoopAt M a + (divStep M 0 0 0 0).length

/-- The label just after `divmod M a x`. -/
def divDoneAt (M a : Nat) : Nat := divCarryAt M a + (divCarry M 0).length

/-- Code at label `a` that divides register `x` by 128, leaving the quotient in `M + 2` and the
remainder in `M + 3`, with scratch registers `M` and `M + 4` (see `DivOut`). -/
def divmod (M a x : Nat) : List Instr :=
  divInit M ++ divStep M x (divLoopAt M a) (divCarryAt M a) (divDoneAt M a) ++
    divCarry M (divLoopAt M a)

@[simp] theorem length_divmod (M a x : Nat) : (divmod M a x).length = 15 := rfl

/-- The registers that `divmod M` writes: `M`, `Q = M + 2`, `D = M + 3` and `S = M + 4`. -/
def DivRegs (M r : Nat) : Prop := r = M ∨ r = M + 2 ∨ r = M + 3 ∨ r = M + 4

/-- What `divmod M a x` leaves, started from `c0`. -/
structure DivOut (M a x : Nat) (c0 c : Config) : Prop where
  pc : c.pc = a + (divmod M a x).length
  quot : c.get (M + 2) = c0.get x / 128
  digit : c.get (M + 3) = c0.get x % 128
  agree : Agree c0 c (DivRegs M)

/-- `divmod M` keeps the registers below `M`. -/
theorem DivOut.get_lt {M a x : Nat} {c0 c : Config} (h : DivOut M a x c0 c) {r : Nat}
    (hr : r < M) : c.get r = c0.get r :=
  h.agree.get r (by unfold DivRegs; omega)

theorem divmod_loop {P : Program} {M a x : Nat} (h : CodeAt P a (divmod M a x))
    (hsz : a + (divmod M a x).length < P.body.size) (hx : x < M) {c0 : Config}
    (hM : M + 4 < c0.regs.size) :
    ∀ k (c : Config), c.pc = divLoopAt M a → Agree c0 c (DivRegs M) → c.get (M + 3) < 128 →
      c.get (M + 4) = 128 * c.get (M + 2) + c.get (M + 3) → c.get (M + 4) + k = c0.get x →
      ∃ c', Reach1 P c c' ∧ DivOut M a x c0 c' := by
  have hs : CodeAt P (divLoopAt M a)
      (divStep M x (divLoopAt M a) (divCarryAt M a) (divDoneAt M a)) := codeAt_right h.left rfl
  have hk : CodeAt P (divCarryAt M a) (divCarry M (divLoopAt M a)) := codeAt_right h rfl
  have e1 : divCarryAt M a = divLoopAt M a + (divStep M 0 0 0 0).length := rfl
  have e2 : divDoneAt M a = a + (divmod M a x).length := rfl
  have e3 : divLoopAt M a = a + (divInit M).length := rfl
  have e4 : (divmod M a x).length =
      (divInit M).length + (divStep M 0 0 0 0).length + (divCarry M 0).length := rfl
  intro k
  induction k with
  | zero =>
    intro c hpc hag hd hs' hk'
    have hxk : c.get x = c0.get x := hag.get x (by unfold DivRegs; omega)
    have hz := hag.size
    exact ⟨_, jmpIf_yes (hs.slice 0 rfl) hpc (by omega) (by regs; omega) (by omega), e2,
      by regs; omega, by regs; omega, hag.trans (agree_put c _ (.inl rfl) _)⟩
  | succ k ih =>
    intro c hpc hag hd hs' hk'
    have hxk : c.get x = c0.get x := hag.get x (by unfold DivRegs; omega)
    have hz := hag.size
    have r1 := jmpIf_no (hs.slice 0 rfl) hpc (by regs; omega)
    let c1 := execStraight [.add (M + 4) (.const 1), .add (M + 3) (.const 1)]
      { c.put M (divDoneAt M a) with pc := divLoopAt M a + 0 + 2 }
    have r2 : Reach P _ c1 := straight_run (hs.slice 2 rfl) rfl rfl
    have g1 : Agree c c1 (DivRegs M) := ⟨by simp [c1], by simp [c1], fun r hr => by
      unfold DivRegs at hr; simp only [c1]; regs⟩
    have p1 : c1.pc = divLoopAt M a + 4 := by simp [c1]
    have z1 : M + 4 < c1.regs.size := by simp [c1]; omega
    by_cases hc : c.get (M + 3) + 1 = 128
    · -- carry: `D := 0`, `Q := Q + 1`, back to the loop
      have r3 := jmpIf_yes (hs.slice 4 rfl) p1 (by omega) (by simp only [c1]; regs; omega)
        (by omega)
      let c2 := execStraight [.set (M + 3) (.const 0), .add (M + 2) (.const 1)]
        { c1.put M (divCarryAt M a) with pc := divCarryAt M a }
      have r4 : Reach P _ c2 := straight_run (hk.slice 0 rfl) rfl rfl
      have r5 := jmpTo_run (hk.slice 2 rfl) (c := c2) (by simp [c2]) (by simp [c2]; omega)
        (by omega)
      obtain ⟨c', r6, hout⟩ := ih { c2.put M (divLoopAt M a) with pc := divLoopAt M a } rfl
        (hag.trans (g1.trans ⟨by simp [c2], by simp [c2], fun r hr => by
          unfold DivRegs at hr; simp only [c2, Config.get_mk]; regs⟩))
        (by simp only [c2, Config.get_mk]; regs; omega)
        (by simp only [c2, c1, Config.get_mk]; regs; omega)
        (by simp only [c2, c1, Config.get_mk]; regs; omega)
      exact ⟨c', r1.trans (r2.trans (Reach.of_reach1 (r3.trans (r4.trans
        (Reach.of_reach1 (r5.trans (Reach.of_reach1 r6))))))), hout⟩
    · -- no carry: back to the loop
      have r3 := jmpIf_no (hs.slice 4 rfl) p1 (by simp only [c1]; regs; omega)
      have r4 := jmpTo_run (hs.slice 6 rfl)
        (c := { c1.put M (divCarryAt M a) with pc := divLoopAt M a + 4 + 2 })
        rfl (by simp; omega) (by omega)
      obtain ⟨c', r6, hout⟩ := ih
        { ({ c1.put M (divCarryAt M a) with pc := divLoopAt M a + 4 + 2 } : Config).put M
          (divLoopAt M a) with pc := divLoopAt M a } rfl
        (hag.trans (g1.trans ⟨rfl, by simp, fun r hr => by
          unfold DivRegs at hr; simp only [Config.get_mk]; regs⟩))
        (by simp only [Config.get_mk, c1]; regs; omega)
        (by simp only [Config.get_mk, c1]; regs; omega)
        (by simp only [Config.get_mk, c1]; regs; omega)
      exact ⟨c', r1.trans (r2.trans (Reach.of_reach1 (r3.trans (Reach.of_reach1 (r4.trans
        (Reach.of_reach1 r6)))))), hout⟩

theorem divmod_run {P : Program} {M a x : Nat} (h : CodeAt P a (divmod M a x))
    (hsz : a + (divmod M a x).length < P.body.size) (hx : x < M) {c : Config} (hc : c.pc = a)
    (hM : M + 4 < c.regs.size) : ∃ c', Reach1 P c c' ∧ DivOut M a x c c' := by
  let c1 := execStraight [.set (M + 2) (.const 0), .set (M + 3) (.const 0),
    .set (M + 4) (.const 0)] c
  have r1 : Reach P c c1 := straight_run h.left.left rfl hc
  obtain ⟨c', r2, hout⟩ := divmod_loop h hsz hx hM (c.get x) c1 (by simp [c1, hc, divLoopAt])
    ⟨by simp [c1], by simp [c1], fun r hr => by
      unfold DivRegs at hr; simp only [c1]; regs⟩
    (by simp only [c1]; regs; omega) (by simp only [c1]; regs)
    (by simp only [c1]; regs; omega)
  exact ⟨c', r1.trans1 r2, hout⟩

theorem get_execStraight_dbl {r : Nat} (k : Nat) {c : Config} (hr : r < c.regs.size) (r' : Nat) :
    (execStraight (List.replicate k (.add r (.reg r))) c).get r' =
      if r' = r then c.get r * 2 ^ k else c.get r' := by
  induction k generalizing c with
  | zero => split <;> simp_all
  | succ k ih =>
    rw [List.replicate_succ, execStraight_cons, ih (by simpa using hr)]
    by_cases e : r' = r
    · subst r'
      simp only [↓reduceIte, stepStraight_add, Config.get_adv, Config.val_reg,
        Config.get_put_self hr]
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_two]
    · simp only [e, ↓reduceIte, stepStraight_add, Config.get_adv]
      exact Config.get_put_ne (Ne.symm e)

/-- `k` doublings of register `r`. -/
theorem dbl_run {P : Program} {r k q : Nat}
    (h : CodeAt P q (List.replicate k (.add r (.reg r)))) {c : Config} (hc : c.pc = q)
    (hr : r < c.regs.size) :
    ∃ c', Reach P c c' ∧ c'.pc = q + k ∧ c'.input = c.input ∧
        c'.regs.size = c.regs.size ∧ c'.get r = c.get r * 2 ^ k ∧
        ∀ r', r' ≠ r → c'.get r' = c.get r' :=
  ⟨_, straight_run h (by simp [Instr.straight]) hc, by simp [hc], by simp, by simp,
    by simp [get_execStraight_dbl k hr], fun r' hr' => by simp [get_execStraight_dbl k hr, hr']⟩

end Chaitin.U2.Universal
