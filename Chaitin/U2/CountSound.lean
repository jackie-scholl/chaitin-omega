module

public import Chaitin.U2.Count
public import Chaitin.U2.DeadSound
public import Chaitin.U2.HaltsAt

/-!
# Soundness of `aDead`

`aDead_sound`: if `aDead P budget pc regs` holds, no run of `P` from `(pc, regs)` halts, whatever
its input. `AConf.Rel a c` says that the abstract configuration `a` describes `c`: the values as
in `DConf.Rel`, and every known difference `x_j - x_i` between two registers holds. `asucc_sound`
proves that `asucc` covers `step` on programs whose registers are all in the configuration, and
`closedFromH_never_halts` (`Chaitin.U2.DeadSound`) does the rest.
-/

@[expose] public section

namespace Chaitin.U2

/-! ## Arrays of known differences -/

theorem idx_inj {n i j i' j' : Nat} (hj : j < n) (hj' : j' < n) (h : i * n + j = i' * n + j') :
    i = i' ∧ j = j' := by
  have hn : 0 < n := by omega
  have hd : ∀ a b, b < n → (a * n + b) / n = a := fun a b hb => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
  have hm : ∀ a b, b < n → (a * n + b) % n = b := fun a b hb => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  exact ⟨by rw [← hd i j hj, h, hd i' j' hj'], by rw [← hm i j hj, h, hm i' j' hj']⟩

theorem idx_lt {n i j : Nat} (hi : i < n) (hj : j < n) : i * n + j < n * n := by
  have : i * n + n ≤ n * n := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n hi
  omega

theorem getD_setIfInBounds_some {rel : Array (Option Int)} {k k' : Nat} {e : Option Int}
    {z : Int} (h : (rel.setIfInBounds k e).getD k' none = some z) :
    (k = k' ∧ e = some z) ∨ (k ≠ k' ∧ rel.getD k' none = some z) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at h ⊢
  split_ifs at h with h1 h2
  · exact .inl ⟨h1, by simpa using h⟩
  · cases h
  · exact .inr ⟨h1, h⟩

theorem capDiff_some {e : Option Int} {z : Int} (h : capDiff e = some z) : e = some z := by
  unfold capDiff at h
  split at h
  · split at h
    · exact h
    · cases h
  · cases h

theorem foldl_range'_inv {β : Type} {n : Nat} (Q : Nat → β → Prop) (f : β → Nat → β) {b0 : β}
    (h0 : Q 0 b0) (hf : ∀ m b, m < n → Q m b → Q (m + 1) (f b m)) :
    Q n ((List.range' 0 n).foldl f b0) := by
  suffices ∀ k, k ≤ n → Q k ((List.range' 0 k).foldl f b0) from this n le_rfl
  intro k
  induction k with
  | zero => intro _; exact h0
  | succ k ih =>
    intro hk
    rw [List.range'_concat, List.foldl_append]
    simpa using hf k _ (by omega) (ih (by omega))

/-! ## The relation -/

/-- `a` describes `c`: the label and the values as in `DConf.Rel`, and every known difference
between two registers. The input is not constrained. -/
structure AConf.Rel (a : AConf) (c : Config) : Prop where
  toD : DConf.Rel ⟨a.pc, a.regs⟩ c
  rel : ∀ i j, i < a.regs.size → j < a.regs.size → i ≠ j → ∀ k : Int,
    a.rel.getD (i * a.regs.size + j) none = some k → (c.get j : Int) - c.get i = k

theorem AConf.Rel.regs {a : AConf} {c : Config} (h : a.Rel c) (r : Nat) :
    (a.get r).Rel (c.get r) :=
  h.toD.regs r

theorem AConf.Rel.size {a : AConf} {c : Config} (h : a.Rel c) : c.regs.size = a.regs.size :=
  h.toD.size

theorem AConf.Rel.d {a : AConf} {c : Config} (h : a.Rel c) {i j : Nat} {k : Int}
    (hi : i < a.regs.size) (hj : j < a.regs.size) (hd : a.d i j = some k) :
    (c.get j : Int) - c.get i = k := by
  unfold AConf.d at hd
  split at hd
  · next he => subst he; cases hd; simp
  · next hne => exact h.rel i j hi hj hne k hd

theorem AConf.Rel.val {a : AConf} {c : Config} (h : a.Rel c) (x : Arg) :
    (a.val x).Rel (c.val x) := by
  cases x with
  | reg r => exact h.regs r
  | const k => exact DVal.norm_rel (a := .exact k) deadCap rfl

theorem AConf.Rel.adv {a : AConf} {c : Config} (h : a.Rel c) : a.adv.Rel c.adv :=
  ⟨h.toD.adv, h.rel⟩

theorem AConf.Rel.input {a : AConf} {c : Config} (h : a.Rel c) (i : List Bool) :
    a.Rel { c with input := i } :=
  ⟨h.toD.input i, h.rel⟩

theorem AConf.Rel.setPc {a : AConf} {c : Config} (h : a.Rel c) (l : Nat) :
    AConf.Rel { a with pc := l } { c with pc := l } :=
  ⟨h.toD.setPc l, h.rel⟩

/-- Refining a register to a value that still describes it. -/
theorem AConf.Rel.refine {a : AConf} {c : Config} (h : a.Rel c) {v : DVal} {s : Nat}
    (hv : v.Rel (c.get s)) : AConf.Rel { a with regs := a.regs.setIfInBounds s v } c := by
  refine ⟨h.toD.refine (a := ⟨a.pc, a.regs⟩) hv, ?_⟩
  simp only [Array.size_setIfInBounds]
  exact h.rel

theorem AConf.mem_jumps {a : AConf} {v : DVal} {l size : Nat} (hv : v.Rel l) (hl : l < size) :
    { a with pc := l } ∈ a.jumps size v := by
  cases v with
  | exact n =>
    simp only [DVal.Rel] at hv
    subst hv
    simp [AConf.jumps, hl]
  | ge n =>
    simp only [DVal.Rel] at hv
    simp only [AConf.jumps, List.mem_map, List.mem_range'_1]
    exact ⟨l, ⟨hv, by omega⟩, rfl⟩

theorem DVal.exactVal?_rel {A : DVal} {v p : Nat} (hA : A.Rel v) (h : A.exactVal? = some p) :
    v = p := by
  cases A with
  | exact n => simp only [DVal.exactVal?, Option.some.injEq] at h; subst h; exact hA
  | ge n => cases h

/-! ## Assignments -/

/-- The difference `x_j - x_r` that `AConf.assign a r v row` records. -/
def AConf.assignE (a : AConf) (r : Nat) (v : DVal) (row : Nat → Option Int) (j : Nat) :
    Option Int :=
  capDiff (match row j, v.norm deadCap,
      (a.regs.setIfInBounds r (v.norm deadCap)).getD j (.exact 0) with
    | some k, _, _ => some k
    | none, .exact p, .exact q => some ((q : Int) - p)
    | none, _, _ => none)

/-- One step of the loop of `AConf.assign`. -/
def AConf.assignStep (a : AConf) (r : Nat) (v : DVal) (row : Nat → Option Int)
    (rel : Array (Option Int)) (j : Nat) : Array (Option Int) :=
  if j ≠ r then
    (rel.setIfInBounds (r * a.regs.size + j) (a.assignE r v row j)).setIfInBounds
      (j * a.regs.size + r) ((a.assignE r v row j).map (- ·))
  else rel

theorem AConf.assign_eq (a : AConf) (r : Nat) (v : DVal) (row : Nat → Option Int) :
    a.assign r v row = ⟨a.pc, a.regs.setIfInBounds r (v.norm deadCap),
      (List.range' 0 a.regs.size).foldl (a.assignStep r v row) a.rel⟩ := by
  unfold AConf.assign
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', ← apply_ite pure,
    List.forIn_pure_yield_eq_foldl, ← apply_ite ForInStep.yield, pure_bind]
  have hsz : [:a.regs.size].size = a.regs.size := by simp [Std.Legacy.Range.size]
  rw [hsz]
  rfl

/-- `assign` gives register `r` the value `x`, described by `v`, when each difference that `row`
gives is right. -/
theorem AConf.Rel.assign {a : AConf} {c : Config} (h : a.Rel c) {r : Nat} (hr : r < a.regs.size)
    {v : DVal} {x : Nat} (hv : v.Rel x) {row : Nat → Option Int}
    (hrow : ∀ j k, j < a.regs.size → j ≠ r → row j = some k → (c.get j : Int) - x = k) :
    (a.assign r v row).Rel (c.put r x) := by
  have hrc : r < c.regs.size := h.size ▸ hr
  have hget : ∀ j, (c.put r x).get j = if j = r then x else c.get j := fun j => by
    split
    · next he => subst he; exact Config.get_put_self hrc
    · next hne => exact Config.get_put_ne (Ne.symm hne)
  have hv' : (v.norm deadCap).Rel x := DVal.norm_rel deadCap hv
  have hE : ∀ m z, m < a.regs.size → m ≠ r → a.assignE r v row m = some z →
      (c.get m : Int) - x = z := by
    intro m z hm hmr hz
    unfold AConf.assignE at hz
    have hz := capDiff_some hz
    cases hrw : row m with
    | some k => rw [hrw] at hz; cases hz; exact hrow m z hm hmr hrw
    | none =>
      rw [hrw] at hz
      have hq' : (a.regs.setIfInBounds r (v.norm deadCap)).getD m (.exact 0) = a.get m := by
        simp [AConf.get, Array.getD_eq_getD_getElem?, Ne.symm hmr]
      rw [hq'] at hz
      have hcm := h.regs m
      cases hn : v.norm deadCap with
      | ge p => rw [hn] at hz; cases hz
      | exact p =>
        rw [hn] at hz hv'
        cases hg : a.get m with
        | ge q => rw [hg] at hz; cases hz
        | exact q =>
          rw [hg] at hz hcm
          cases hz
          simp only [DVal.Rel] at hv' hcm
          rw [hv', hcm]
  rw [AConf.assign_eq]
  refine ⟨h.toD.put (a := ⟨a.pc, a.regs⟩) hv' r, ?_⟩
  simp only [Array.size_setIfInBounds]
  have key := foldl_range'_inv (n := a.regs.size) (b0 := a.rel) (f := a.assignStep r v row)
    (fun m rel => ∀ i j, i < a.regs.size → j < a.regs.size → i ≠ j →
      (i ≠ r ∧ j ≠ r ∨ (i = r ∧ j < m) ∨ (j = r ∧ i < m)) → ∀ k : Int,
        rel.getD (i * a.regs.size + j) none = some k →
          ((c.put r x).get j : Int) - (c.put r x).get i = k) ?_ ?_
  · intro i j hi hj hij
    exact key i j hi hj hij (by omega)
  · intro i j hi hj hij hc k hk
    rcases hc with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    · simp only [hget, h1, h2, ite_false]
      exact h.rel i j hi hj hij k hk
    · omega
    · omega
  · intro m rel hm ih i j hi hj hij hc k hk
    unfold AConf.assignStep at hk
    split at hk
    · next hmr =>
      rcases getD_setIfInBounds_some hk with ⟨he, hz⟩ | ⟨hne, hk⟩
      · obtain ⟨rfl, rfl⟩ := idx_inj hr hj he
        cases hE' : a.assignE r v row m with
        | none => rw [hE'] at hz; cases hz
        | some z =>
          rw [hE'] at hz
          simp only [Option.map_some, Option.some.injEq] at hz
          have := hE m z hm hmr hE'
          simp only [hget, hmr, ite_true, ite_false]
          omega
      rcases getD_setIfInBounds_some hk with ⟨he, hz⟩ | ⟨hne', hk⟩
      · obtain ⟨rfl, rfl⟩ := idx_inj hm hj he
        have := hE m k hm hmr hz
        simp only [hget, hmr, ite_true, ite_false]
        omega
      · refine ih i j hi hj hij ?_ k hk
        rcases hc with hc | ⟨rfl, hc⟩ | ⟨rfl, hc⟩
        · exact .inl hc
        · refine .inr (.inl ⟨rfl, ?_⟩)
          rcases Nat.lt_or_ge j m with h1 | h1
          · exact h1
          · exact absurd (by rw [show j = m by omega]) hne'
        · refine .inr (.inr ⟨rfl, ?_⟩)
          rcases Nat.lt_or_ge i m with h1 | h1
          · exact h1
          · exact absurd (by rw [show i = m by omega]) hne
    · next hmr =>
      refine ih i j hi hj hij ?_ k hk
      have : m = r := by simpa using hmr
      subst this
      omega

/-- Every recorded difference of `rel`, an `n × n` array, holds in `c`. -/
def RelValid (c : Config) (n : Nat) (rel : Array (Option Int)) : Prop :=
  ∀ i j, i < n → j < n → i ≠ j → ∀ k : Int,
    rel.getD (i * n + j) none = some k → (c.get j : Int) - c.get i = k

theorem RelValid.set {c : Config} {n : Nat} {rel : Array (Option Int)} (h : RelValid c n rel)
    {i0 j0 : Nat} (hj0 : j0 < n) {e : Option Int}
    (he : ∀ k, e = some k → (c.get j0 : Int) - c.get i0 = k) :
    RelValid c n (rel.setIfInBounds (i0 * n + j0) e) := by
  intro i j hi hj hij k hk
  rcases getD_setIfInBounds_some hk with ⟨hx, hz⟩ | ⟨_, hk⟩
  · obtain ⟨rfl, rfl⟩ := idx_inj hj0 hj hx
    exact he k hz
  · exact h i j hi hj hij k hk

/-- The difference `x_j - x_r` that `AConf.unify a r s` records. -/
def AConf.unifyE (a : AConf) (r s j : Nat) : Option Int :=
  match a.d r j with
  | some k => some k
  | none => a.d s j

/-- One step of the inner loop of `AConf.unify`. -/
def AConf.unifyIn (a : AConf) (r s j : Nat) (rel : Array (Option Int)) (i : Nat) :
    Array (Option Int) :=
  if i ≠ j then
    (rel.setIfInBounds (i * a.regs.size + j) (a.unifyE r s j)).setIfInBounds
      (j * a.regs.size + i) ((a.unifyE r s j).map (- ·))
  else rel

theorem AConf.unify_eq (a : AConf) (r s : Nat) :
    a.unify r s = ⟨a.pc, a.regs, (List.range' 0 a.regs.size).foldl
      (fun rel j => [r, s].foldl (a.unifyIn r s j) rel) a.rel⟩ := by
  unfold AConf.unify
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', ← apply_ite pure,
    List.forIn_pure_yield_eq_foldl, ← apply_ite ForInStep.yield, bind_pure_comp, map_pure]
  have hsz : [:a.regs.size].size = a.regs.size := by simp [Std.Legacy.Range.size]
  rw [hsz]
  rfl

/-- `unify` records only differences that hold when `x_r = x_s`. -/
theorem AConf.Rel.unify {a : AConf} {c : Config} (h : a.Rel c) {r s : Nat}
    (hr : r < a.regs.size) (hs : s < a.regs.size) (he : c.get r = c.get s) :
    (a.unify r s).Rel c := by
  rw [AConf.unify_eq]
  refine ⟨h.toD, ?_⟩
  have hE : ∀ i j k, (i = r ∨ i = s) → j < a.regs.size → a.unifyE r s j = some k →
      (c.get j : Int) - c.get i = k := by
    intro i j k hi hj hk
    have hi' : c.get i = c.get r := by rcases hi with rfl | rfl <;> simp [he]
    rw [hi']
    unfold AConf.unifyE at hk
    split at hk
    · next k' hd => cases hk; exact h.d hr hj hd
    · rw [he]; exact h.d hs hj hk
  have key := foldl_range'_inv (n := a.regs.size) (b0 := a.rel)
    (f := fun rel j => [r, s].foldl (a.unifyIn r s j) rel)
    (fun _ rel => RelValid c a.regs.size rel) h.rel ?_
  · exact key
  intro m rel hm hv
  have hin : ∀ i rel, (i = r ∨ i = s) → RelValid c a.regs.size rel →
      RelValid c a.regs.size (a.unifyIn r s m rel i) := by
    intro i rel hi hv
    have hi' : i < a.regs.size := by rcases hi with rfl | rfl <;> assumption
    unfold AConf.unifyIn
    split
    · refine (hv.set hm fun k hk => hE i m k hi hm hk).set hi' fun k hk => ?_
      cases hE' : a.unifyE r s m with
      | none => rw [hE'] at hk; cases hk
      | some z =>
        rw [hE'] at hk
        simp only [Option.map_some, Option.some.injEq] at hk
        have := hE i m z hi hm hE'
        omega
    · exact hv
  simp only [List.foldl_cons, List.foldl_nil]
  exact hin s _ (.inr rfl) (hin r _ (.inl rfl) hv)

/-! ## The abstract step -/

theorem exists_mem_append_right {α : Type} {X Y : List α} {R : α → Prop} (h : ∃ a ∈ Y, R a) :
    ∃ a ∈ X ++ Y, R a := by
  obtain ⟨a, ha, hr⟩ := h
  exact ⟨a, List.mem_append_right _ ha, hr⟩

theorem step_size {P : Program} {c c' : Config} (h : step P c = .next c') :
    c'.regs.size = c.regs.size := by
  unfold step at h
  split at h
  · cases h
  · next i _ =>
    cases i with
    | eq r x t =>
      simp only [exec] at h
      split_ifs at h <;> cases h <;> rfl
    | set r x => simp only [exec, Result.next.injEq] at h; subst h; simp
    | add r x => simp only [exec, Result.next.injEq] at h; subst h; simp
    | read r =>
      simp only [exec] at h
      split at h
      · cases h
      · simp only [Result.next.injEq] at h; subst h; simp
    | halt => simp only [exec] at h; split_ifs at h

theorem asucc_sound {P : Program} {a : AConf} {c : Config} (h : a.Rel c)
    (hP : ∀ i ∈ P.body, i.regsBelow a.regs.size = true) {L : List AConf}
    (hL : asucc P a = some L) :
    step P c ≠ .halt ∧ ∀ c', step P c = .next c' → ∃ a' ∈ L, a'.Rel c' := by
  have one {a' : AConf} {c₀ : Config} (he : step P c = .next c₀) (h' : a'.Rel c₀)
      (hm : a' ∈ L) : step P c ≠ .halt ∧ ∀ c', step P c = .next c' → ∃ a' ∈ L, a'.Rel c' := by
    rw [he]
    exact ⟨by simp, fun c' hc' => by cases hc'; exact ⟨a', hm, h'⟩⟩
  have hpc : c.pc = a.pc := h.toD.pc
  unfold asucc at hL
  cases hb : P.body[a.pc]? with
  | none => simp [step, hpc, hb]
  | some i =>
    rw [hb] at hL
    have hs : step P c = exec P i c := by simp [step, hpc, hb]
    have hi : i.regsBelow a.regs.size = true := hP i (Array.mem_of_getElem? hb)
    cases i with
    | halt => cases hL
    | read r =>
      simp only [Instr.regsBelow, decide_eq_true_eq] at hi
      simp only [Option.some.injEq] at hL
      subst hL
      simp only [exec] at hs
      refine ⟨(by rw [hs]; split <;> simp), fun c' hc' => ?_⟩
      rw [hs] at hc'
      split at hc'
      · simp at hc'
      · next b bs _ =>
        simp only [Result.next.injEq] at hc'
        subst hc'
        have hb' : (DVal.exact b.toNat).Rel b.toNat := rfl
        refine ⟨(a.assign r (.exact b.toNat) fun _ => none).adv, ?_,
          ((h.assign hi hb' (by simp)).adv).input bs⟩
        cases b <;> simp
    | set r x =>
      simp only [exec] at hs
      cases x with
      | const k =>
        simp only [Instr.regsBelow, Arg.regBelow, Bool.and_true, decide_eq_true_eq] at hi
        simp only [Option.some.injEq] at hL
        subst hL
        exact one hs ((h.assign hi (v := .exact k) rfl (by simp)).adv) (List.mem_singleton_self _)
      | reg s =>
        simp only [Instr.regsBelow, Arg.regBelow, Bool.and_eq_true, decide_eq_true_eq] at hi
        by_cases hsr : s = r
        · subst hsr
          simp only [↓reduceIte, Option.some.injEq] at hL
          subst hL
          rw [Config.val_reg, Config.put_get_self] at hs
          exact one hs h.adv (by simp)
        · simp only [hsr, ↓reduceIte, Option.some.injEq] at hL
          subst hL
          refine one hs ((h.assign hi.1 (h.regs s) fun j k hj _ hk => ?_).adv)
            (List.mem_singleton_self _)
          exact h.d hi.2 hj hk
    | add r x =>
      simp only [exec] at hs
      cases x with
      | const k =>
        simp only [Instr.regsBelow, Arg.regBelow, Bool.and_true, decide_eq_true_eq] at hi
        simp only [Option.some.injEq] at hL
        subst hL
        refine one hs ((h.assign hi (DVal.add_rel (h.regs r) (b := .exact k) rfl)
          fun j z hj _ hz => ?_).adv) (List.mem_singleton_self _)
        cases hd : a.d r j with
        | none => rw [hd] at hz; cases hz
        | some e =>
          rw [hd] at hz
          simp only [Option.map_some, Option.some.injEq] at hz
          have := h.d hi hj hd
          omega
      | reg s =>
        simp only [Instr.regsBelow, Arg.regBelow, Bool.and_eq_true, decide_eq_true_eq] at hi
        by_cases hsr : s = r
        · subst hsr
          simp only [↓reduceIte, Option.some.injEq] at hL
          subst hL
          refine one hs ((h.assign hi.1 (DVal.add_rel (h.regs s) (h.regs s))
            fun j z hj _ hz => ?_).adv) (List.mem_singleton_self _)
          split at hz
          · next e p hd hp =>
            cases hz
            have := h.d hi.1 hj hd
            have hp' := DVal.exactVal?_rel (h.regs s) hp
            omega
          · cases hz
        · simp only [hsr, ↓reduceIte, Option.some.injEq] at hL
          subst hL
          refine one hs ((h.assign hi.1 (DVal.add_rel (h.regs r) (h.regs s))
            fun j z hj hjr hz => ?_).adv) (List.mem_singleton_self _)
          split at hz
          · next hjs =>
            subst hjs
            cases hp : (a.get r).exactVal? with
            | none => rw [hp] at hz; cases hz
            | some p =>
              rw [hp] at hz
              simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
                Option.some.injEq] at hz
              have := DVal.exactVal?_rel (h.regs r) hp
              omega
          · split at hz
            · next e q _ _ hd hq =>
              cases hz
              have := h.d hi.1 hj hd
              have := DVal.exactVal?_rel (h.regs s) hq
              omega
            · next e p hd hp _ =>
              cases hz
              have := h.d hi.2 hj hd
              have := DVal.exactVal?_rel (h.regs r) hp
              omega
            · cases hz
    | eq r x t =>
      simp only [Instr.regsBelow, Bool.and_eq_true, decide_eq_true_eq] at hi
      obtain ⟨⟨hr, hx⟩, ht⟩ := hi
      simp only [Option.some.injEq] at hL
      subst hL
      simp only [exec] at hs
      refine ⟨by rw [hs]; split_ifs <;> simp, fun c' hc' => ?_⟩
      rw [hs] at hc'
      have hA := h.regs r
      have hB := h.val x
      cases x with
      | reg s =>
        have hs' : s < a.regs.size := by simpa [Arg.regBelow] using hx
        replace hB : (a.get s).Rel (c.get s) := hB
        dsimp only at hc' ⊢
        by_cases he : c.get r = c.get s
        · have hlt : c.get t < P.body.size := by
            refine Decidable.byContradiction fun hn => ?_
            simp [he, hn] at hc'
          simp only [Config.val_reg, he, hlt, ↓reduceIte, Result.next.injEq] at hc'
          subst hc'
          have hcan : ((a.d r s).map (· == 0)).getD ((a.get r).canEq (a.get s)) = true := by
            cases hd : a.d r s with
            | none => exact DVal.canEq_of hA (he ▸ hB)
            | some k =>
              have := h.d hr hs' hd
              have hk : k = 0 := by omega
              simp [hk]
          have h1 := (h.unify hr hs' he).assign (row := fun j => (a.d r j).orElse fun _ => a.d s j)
            hr (DVal.meet_rel hA (he ▸ hB)) fun j k hj _ hk => by
              cases hd : a.d r j with
              | some e =>
                rw [hd] at hk; cases hk; exact h.d hr hj hd
              | none =>
                rw [hd] at hk
                have := h.d hs' hj hk
                omega
          rw [Config.put_get_self] at h1
          have h2 := h1.refine (s := s) (v := ((a.unify r s).assign r ((a.get r).meet
            (a.get s)) fun j => (a.d r j).orElse fun _ => a.d s j).get r)
            (by rw [← he]; exact h1.regs r)
          refine ⟨_, List.mem_append_left _ ?_, h2.setPc (c.get t)⟩
          simp only [AConf.val, hcan, ↓reduceIte]
          exact AConf.mem_jumps (h2.regs t) hlt
        · simp only [Config.val_reg, he, ↓reduceIte, Result.next.injEq] at hc'
          subst hc'
          have F1 : a.adv.Rel c.adv := h.adv
          have F2 : ∀ p, a.get r = .ge p → a.get s = .exact p →
              ((a.assign r (.ge (p + 1)) fun j => a.d r j).adv).Rel c.adv := fun p h1 h2 => by
            rw [h1] at hA; rw [h2] at hB
            simp only [DVal.Rel] at hA hB
            have := (h.assign hr (v := .ge (p + 1)) (x := c.get r) (by simp only [DVal.Rel]; omega)
              (row := fun j => a.d r j) fun j k hj _ hk => h.d hr hj hk).adv
            rwa [Config.put_get_self] at this
          have F3 : ∀ q, a.get r = .exact q → a.get s = .ge q →
              ((a.assign s (.ge (q + 1)) fun j => a.d s j).adv).Rel c.adv := fun q h1 h2 => by
            rw [h1] at hA; rw [h2] at hB
            simp only [DVal.Rel] at hA hB
            have := (h.assign hs' (v := .ge (q + 1)) (x := c.get s) (by simp only [DVal.Rel]; omega)
              (row := fun j => a.d s j) fun j k hj _ hk => h.d hs' hj hk).adv
            rwa [Config.put_get_self] at this
          have hd' : ∀ k, a.d r s = some k → k ≠ 0 := fun k hk => by
            have := h.d hr hs' hk; omega
          simp only [AConf.val]
          have hkn : (a.d r s).map (· == 0) = none ∨ (a.d r s).map (· == 0) = some false := by
            cases hd : a.d r s with
            | none => simp
            | some k => simp [hd' k hd]
          have dv : ∀ v : DVal, (∃ p, v = .exact p) ∨ ∃ p, v = .ge p := fun v => by
            cases v <;> simp
          rcases dv (a.get r) with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
            rcases dv (a.get s) with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
            rcases hkn with hkn | hkn <;>
            · have hA' := hp ▸ hA
              have hB' := hq ▸ hB
              simp only [DVal.Rel] at hA' hB'
              simp only [hkn, hp, hq, Option.getD_none, Option.getD_some, DVal.canEq,
                Bool.not_false, Bool.not_true]
              apply exists_mem_append_right
              simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.false_eq_true,
                bne_eq_false_iff_eq, List.mem_ite_nil_left, List.mem_cons, List.not_mem_nil,
                or_false, ↓existsAndEq, and_true, ↓reduceIte, exists_eq_left]
              first
              | exact F1
              | exact ⟨by omega, F1⟩
              | (split_ifs with hpq <;> simp only [List.mem_singleton, exists_eq_left] <;>
                  first | exact F1 | (subst hpq; first | exact F3 p hp hq | exact F2 p hp hq))
      | const k =>
        replace hB : ((DVal.exact k).norm deadCap).Rel k := hB
        dsimp only at hc' ⊢
        simp only [Config.val_const] at hc'
        simp only [AConf.val]
        by_cases he : c.get r = k
        · have hlt : c.get t < P.body.size := by
            refine Decidable.byContradiction fun hn => ?_
            simp [he, hn] at hc'
          simp only [he, hlt, ↓reduceIte, Result.next.injEq] at hc'
          subst hc' he
          have hcan := DVal.canEq_of hA hB
          have h1 := h.assign (row := fun j => a.d r j) hr (DVal.meet_rel hA hB)
            fun j k hj _ hk => h.d hr hj hk
          rw [Config.put_get_self] at h1
          refine ⟨_, List.mem_append_left _ ?_, h1.setPc (c.get t)⟩
          simp only [Option.getD_none, hcan, ↓reduceIte]
          exact AConf.mem_jumps (h1.regs t) hlt
        · simp only [he, ↓reduceIte, Result.next.injEq] at hc'
          subst hc'
          have F1 : a.adv.Rel c.adv := h.adv
          have dv : ∀ v : DVal, (∃ p, v = .exact p) ∨ ∃ p, v = .ge p := fun v => by
            cases v <;> simp
          rcases dv (a.get r) with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
            rcases dv ((DVal.exact k).norm deadCap) with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
            · have hA' := hp ▸ hA
              have hB' := hq ▸ hB
              simp only [DVal.Rel] at hA' hB'
              simp only [hp, hq, Option.getD_none, DVal.canEq, Bool.not_true]
              apply exists_mem_append_right
              simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.false_eq_true,
                bne_eq_false_iff_eq, List.mem_ite_nil_left, List.mem_cons, List.not_mem_nil,
                or_false, ↓existsAndEq, and_true, ↓reduceIte, exists_eq_left]
              first
              | exact F1
              | exact ⟨by omega, F1⟩
              | (split_ifs with hpq <;> simp only [List.mem_singleton, exists_eq_left]
                 · subst hpq
                   have := (h.assign hr (v := .ge (p + 1)) (x := c.get r)
                     (by simp only [DVal.Rel]; omega)
                     (row := fun j => a.d r j) fun j k hj _ hk => h.d hr hj hk).adv
                   rwa [Config.put_get_self] at this
                 · exact F1)

theorem AConf.ofConcrete_rel (pc : Nat) (regs : Array Nat) (input : List Bool) :
    (AConf.ofConcrete pc regs).Rel ⟨pc, regs, input⟩ := by
  refine ⟨DConf.ofConcrete_rel deadCap pc regs input, ?_⟩
  simp only [AConf.ofConcrete, Array.size_map]
  intro i j hi hj _ k hk
  have hlt := idx_lt hi hj
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hlt,
    ↓reduceIte, Option.map_some, Option.getD_some] at hk
  have hk := capDiff_some hk
  have hd : (i * regs.size + j) / regs.size = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have hm : (i * regs.size + j) % regs.size = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rw [hd, hm] at hk
  simp only [Option.some.injEq] at hk
  rw [← hk]
  simp [Config.get, Array.getD_eq_getD_getElem?]

/-- **`aDead` is sound**: no run from `(pc, regs)` halts, whatever the input. -/
theorem aDead_sound {P : Program} {budget pc : Nat} {regs : Array Nat}
    (h : aDead P budget pc regs = true) (input : List Bool) (m : Nat) :
    run P m ⟨pc, regs, input⟩ ≠ .halt := by
  simp only [aDead, Bool.and_eq_true, Array.all_eq_true'] at h
  obtain ⟨hP, h⟩ := h
  refine closedFromH_never_halts
    (R := fun a c => a.Rel c ∧ ∀ i ∈ P.body, i.regsBelow c.regs.size = true) ?_ h
    ⟨AConf.ofConcrete_rel pc regs input, hP⟩ m
  rintro a L c hL ⟨hac, hPc⟩
  obtain ⟨h1, h2⟩ := asucc_sound hac (by rw [← hac.size]; exact hPc) hL
  refine ⟨h1, fun c' hc' => ?_⟩
  obtain ⟨a', ha', hr⟩ := h2 c' hc'
  exact ⟨a', ha', hr, by rw [step_size hc']; exact hPc⟩

theorem aDead_check_sound {budget : Nat} :
    DeadCheck.Sound fun P pc regs => aDead P budget pc regs :=
  fun _ _ _ h => aDead_sound h

end Chaitin.U2
