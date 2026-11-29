import Chaitin.U2.Universal.Run

/-!
# U2 macros

U2 has no unconditional jump, no jump to a constant label and no division. The TM2 compiler
(`Chaitin.U2.Universal.TM2`) builds them from `=`, `&` and `+`, with scratch registers above
some `M`:

* `jmpTo M v`: `&T,v =T,T,T`, a jump to label `v`, with `T = M`;
* `divmod M a x`, placed at label `a`: `Q := x / 128` and `D := x % 128`, with `Q = M + 2`,
  `D = M + 3` and a counter `S = M + 4`. It counts `S` up from 0 to `x`, keeping
  `S = 128 Q + D` with `D < 128`, so it uses only equality tests.
-/

namespace Chaitin.U2.Universal

open Chaitin.U2

/-- Finish a register goal: rewrite `get` of `put`, discharging bounds and inequalities with
`omega`. -/
macro (name := regsDisch) "regs_disch" : tactic =>
  `(tactic| first | omega | (simp only [size_put, regs_adv, Config.adv]; omega))

/-- Simplify register reads and writes (`get` of `put` and `adv`, sizes, `pc` and `input`),
with the side conditions discharged by `regs_disch`. -/
macro "regs" : tactic => `(tactic| simp (disch := regs_disch) only [get_put_self, get_put_ne,
  get_adv, get_mk, size_put, regs_adv, input_put, input_adv, pc_put, pc_adv, val_reg, val_const])

theorem exec_set (P : Program) (r : Nat) (x : Arg) (c : Config) :
    exec P (.set r x) c = .next (c.put r (c.val x)).adv := rfl

theorem exec_add (P : Program) (r : Nat) (x : Arg) (c : Config) :
    exec P (.add r x) c = .next (c.put r (c.get r + c.val x)).adv := rfl

theorem exec_eq_jump (P : Program) {r t : Nat} {x : Arg} {c : Config} (h : c.get r = c.val x)
    (ht : c.get t < P.body.size) : exec P (.eq r x t) c = .next { c with pc := c.get t } := by
  simp [exec, h, ht]

theorem exec_eq_next (P : Program) {r t : Nat} {x : Arg} {c : Config} (h : c.get r ≠ c.val x) :
    exec P (.eq r x t) c = .next c.adv := by
  simp [exec, h]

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

/-! ## Division by 128 -/

/-- Code at label `a` that divides register `x` by 128, leaving the quotient in `M + 2` and the
remainder in `M + 3`, with scratch registers `M` and `M + 4` (see `DivOut`). -/
def divmod (M a x : Nat) : List Instr :=
  [.set (M + 2) (.const 0), .set (M + 3) (.const 0), .set (M + 4) (.const 0),
   .set M (.const (a + 15)), .eq (M + 4) (.reg x) M,
   .add (M + 4) (.const 1), .add (M + 3) (.const 1),
   .set M (.const (a + 11)), .eq (M + 3) (.const 128) M,
   .set M (.const (a + 3)), .eq M (.reg M) M,
   .set (M + 3) (.const 0), .add (M + 2) (.const 1),
   .set M (.const (a + 3)), .eq M (.reg M) M]

@[simp] theorem length_divmod (M a x : Nat) : (divmod M a x).length = 15 := rfl

/-- `r` is not one of the registers that `divmod M` writes. -/
def Kept (M r : Nat) : Prop := r ≠ M ∧ r ≠ M + 2 ∧ r ≠ M + 3 ∧ r ≠ M + 4

/-- What `divmod M a x` leaves, started from `c0`. -/
structure DivOut (M a x : Nat) (c0 c : Config) : Prop where
  pc : c.pc = a + 15
  input : c.input = c0.input
  size : c.regs.size = c0.regs.size
  quot : c.get (M + 2) = c0.get x / 128
  digit : c.get (M + 3) = c0.get x % 128
  kept : ∀ r, Kept M r → c.get r = c0.get r

theorem divmod_loop {P : Program} {M a x : Nat} (h : CodeAt P a (divmod M a x))
    (hsz : a + 15 < P.body.size) (hx : x < M) {c0 : Config} (hM : M + 4 < c0.regs.size) :
    ∀ k (c : Config), c.pc = a + 3 → c.input = c0.input → c.regs.size = c0.regs.size →
      (∀ r, Kept M r → c.get r = c0.get r) → c.get (M + 3) < 128 →
      c.get (M + 4) = 128 * c.get (M + 2) + c.get (M + 3) → c.get (M + 4) + k = c0.get x →
      ∃ c', Reach1 P c c' ∧ DivOut M a x c0 c' := by
  intro k
  induction k with
  | zero =>
    intro c hpc hin hsize hkept hd hs hk
    have hxk : c.get x = c0.get x := hkept x ⟨by omega, by omega, by omega, by omega⟩
    refine ⟨_, Reach1.at h (j := 3) rfl (by simp [hpc]) (exec_set _ _ _ _) <|
      Reach.at h (j := 4) rfl (by simp [hpc])
        (exec_eq_jump _ (by regs; omega) (by regs; omega)) (Reach.refl _ _), ?_⟩
    refine ⟨by regs, by regs; exact hin, by regs; exact hsize, ?_, ?_, ?_⟩
    · regs; omega
    · regs; omega
    · intro r hr
      obtain ⟨h1, h2, h3, h4⟩ := hr
      regs; exact hkept r ⟨h1, h2, h3, h4⟩
  | succ k ih =>
    intro c hpc hin hsize hkept hd hs hk
    have hxk : c.get x = c0.get x := hkept x ⟨by omega, by omega, by omega, by omega⟩
    have hne : (c.put M (a + 15)).adv.get (M + 4) ≠ Config.val (c.put M (a + 15)).adv (.reg x) := by
      regs; omega
    obtain ⟨c1, r1, p1, s1, d1, q1, t1, k1, z1, i1⟩ : ∃ c1, Reach P c c1 ∧ c1.pc = a + 8 ∧
        c1.get (M + 4) = c.get (M + 4) + 1 ∧ c1.get (M + 3) = c.get (M + 3) + 1 ∧
        c1.get (M + 2) = c.get (M + 2) ∧ c1.get M = a + 11 ∧
        (∀ r, Kept M r → c1.get r = c.get r) ∧ c1.regs.size = c.regs.size ∧
        c1.input = c.input :=
      ⟨_, Reach.at h (j := 3) rfl (by simp [hpc]) (exec_set _ _ _ _) <|
        Reach.at h (j := 4) rfl (by simp [hpc]) (exec_eq_next _ hne) <|
        Reach.at h (j := 5) rfl (by simp [hpc]) (exec_add _ _ _ _) <|
        Reach.at h (j := 6) rfl (by simp [hpc]) (exec_add _ _ _ _) <|
        Reach.at h (j := 7) rfl (by simp [hpc]) (exec_set _ _ _ _) (Reach.refl _ _),
        by regs; omega, by regs, by regs, by regs, by regs,
        fun r ⟨h1, h2, h3, h4⟩ => by regs, by regs, by regs⟩
    by_cases hc : c.get (M + 3) + 1 = 128
    · -- carry: `D := 0`, `Q := Q + 1`, back to the loop
      obtain ⟨c2, r2, p2, s2, d2, q2, k2, z2, i2⟩ : ∃ c2, Reach P c1 c2 ∧ c2.pc = a + 3 ∧
          c2.get (M + 4) = c1.get (M + 4) ∧ c2.get (M + 3) = 0 ∧
          c2.get (M + 2) = c1.get (M + 2) + 1 ∧
          (∀ r, Kept M r → c2.get r = c1.get r) ∧ c2.regs.size = c1.regs.size ∧
          c2.input = c1.input :=
        ⟨_, Reach.at h (j := 8) rfl (by simp [p1])
          (exec_eq_jump _ (by simp [d1, hc]) (by rw [t1]; omega)) <|
          Reach.at h (j := 11) rfl (by simp [t1]) (exec_set _ _ _ _) <|
          Reach.at h (j := 12) rfl (by simp [t1]) (exec_add _ _ _ _) <|
          Reach.at h (j := 13) rfl (by simp [t1]) (exec_set _ _ _ _) <|
          Reach.at h (j := 14) rfl (by simp [t1])
            (exec_eq_jump _ rfl (by regs; omega)) (Reach.refl _ _),
          by regs, by regs, by regs, by regs,
          fun r ⟨h1, h2, h3, h4⟩ => by regs, by regs, by regs⟩
      obtain ⟨c', r3, hout⟩ := ih c2 p2 (by rw [i2, i1, hin]) (by rw [z2, z1, hsize])
        (fun r hr => by rw [k2 r hr, k1 r hr, hkept r hr]) (by omega)
        (by rw [s2, d2, q2, s1, q1]; omega) (by rw [s2, s1]; omega)
      exact ⟨c', Reach.trans1 (r1.trans r2) r3, hout⟩
    · -- no carry: back to the loop
      obtain ⟨c2, r2, p2, k2, z2, i2⟩ : ∃ c2, Reach P c1 c2 ∧ c2.pc = a + 3 ∧
          (∀ r, r ≠ M → c2.get r = c1.get r) ∧ c2.regs.size = c1.regs.size ∧
          c2.input = c1.input :=
        ⟨_, Reach.at h (j := 8) rfl (by simp [p1]) (exec_eq_next _ (by simp [d1, hc])) <|
          Reach.at h (j := 9) rfl (by simp [p1]) (exec_set _ _ _ _) <|
          Reach.at h (j := 10) rfl (by simp [p1])
            (exec_eq_jump _ rfl (by regs; omega)) (Reach.refl _ _),
          by regs, fun r hr => by regs, by regs, by regs⟩
      obtain ⟨c', r3, hout⟩ := ih c2 p2 (by rw [i2, i1, hin]) (by rw [z2, z1, hsize])
        (fun r hr => by rw [k2 r hr.1, k1 r hr, hkept r hr])
        (by rw [k2 _ (by omega), d1]; omega)
        (by rw [k2 _ (by omega), k2 _ (by omega), k2 _ (by omega), s1, d1, q1]; omega)
        (by rw [k2 _ (by omega), s1]; omega)
      exact ⟨c', Reach.trans1 (r1.trans r2) r3, hout⟩

theorem divmod_run {P : Program} {M a x : Nat} (h : CodeAt P a (divmod M a x))
    (hsz : a + 15 < P.body.size) (hx : x < M) {c : Config} (hc : c.pc = a)
    (hM : M + 4 < c.regs.size) : ∃ c', Reach1 P c c' ∧ DivOut M a x c c' := by
  obtain ⟨c1, r1, p1, i1, z1, k1, d1, s1, q1⟩ : ∃ c1, Reach P c c1 ∧ c1.pc = a + 3 ∧
      c1.input = c.input ∧ c1.regs.size = c.regs.size ∧ (∀ r, Kept M r → c1.get r = c.get r) ∧
      c1.get (M + 3) = 0 ∧ c1.get (M + 4) = 0 ∧ c1.get (M + 2) = 0 :=
    ⟨_, Reach.at h (j := 0) rfl (by simp [hc]) (exec_set _ _ _ _) <|
      Reach.at h (j := 1) rfl (by simp [hc]) (exec_set _ _ _ _) <|
      Reach.at h (j := 2) rfl (by simp [hc]) (exec_set _ _ _ _) (Reach.refl _ _),
      by regs; omega, by regs, by regs, fun r ⟨h1, h2, h3, h4⟩ => by regs, by regs, by regs,
      by regs⟩
  obtain ⟨c', r2, hout⟩ := divmod_loop h hsz hx hM (c.get x) c1 p1 i1 z1 k1 (by omega)
    (by rw [d1, s1, q1]) (by rw [s1]; omega)
  exact ⟨c', r1.trans1 r2, hout⟩

/-- `k` doublings of register `r`. -/
theorem dbl_run {P : Program} {r : Nat} :
    ∀ (k q : Nat), CodeAt P q (List.replicate k (.add r (.reg r))) → ∀ c : Config, c.pc = q →
      r < c.regs.size → ∃ c', Reach P c c' ∧ c'.pc = q + k ∧ c'.input = c.input ∧
        c'.regs.size = c.regs.size ∧ c'.get r = c.get r * 2 ^ k ∧
        ∀ r', r' ≠ r → c'.get r' = c.get r'
  | 0, q, _, c, hc, _ => ⟨c, Reach.refl _ _, by simp [hc], rfl, rfl, by simp, fun _ _ => rfl⟩
  | k + 1, q, h, c, hc, hr => by
    rw [List.replicate_succ] at h
    obtain ⟨c', r', p', i', z', g', k'⟩ := dbl_run k (q + 1)
      (codeAt_right (is := [.add r (.reg r)]) h rfl) (c.put r (c.get r + c.get r)).adv
      (by simp [hc]) (by regs; omega)
    refine ⟨c', Reach.at (is := [.add r (.reg r)] ++ _) h (j := 0) rfl (by simp [hc])
      (exec_add _ _ _ _) r', by rw [p']; omega, by rw [i']; regs, by rw [z']; regs, ?_,
      fun r'' hr'' => by rw [k' r'' hr'']; regs⟩
    rw [g']
    regs
    rw [Nat.pow_succ, show c.get r + c.get r = c.get r * 2 by omega, Nat.mul_assoc,
      Nat.mul_comm 2 (2 ^ k)]

end Chaitin.U2.Universal
