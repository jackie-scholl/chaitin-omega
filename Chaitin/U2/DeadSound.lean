module

public import Chaitin.U2.Dead
public import Chaitin.U2.RunFacts

/-!
# Soundness of `deadFrom`

`deadFrom_sound`: if `deadFrom P T budget pc regs` holds, no run of `P` from `(pc, regs)` halts,
whatever its input. The steps: `dsucc_sound` (the abstract step covers the concrete one, for an
abstract configuration that describes the concrete one, `DConf.Rel`), and the set that
`closedFrom` checks is closed under the step and contains the start (`closedFrom_never_halts`,
also used for the dead check on unfinished text). `never_halts_of_stepClosed` and
`closedFromH_never_halts` state the last step for any type of abstract configurations.
-/

@[expose] public section

namespace Chaitin.U2

/-- What an abstract value says about a concrete one. -/
def DVal.Rel : DVal → Nat → Prop
  | .exact n, v => v = n
  | .ge n, v => n ≤ v

theorem DVal.norm_rel {a : DVal} {v : Nat} (T : Nat) (h : a.Rel v) : (a.norm T).Rel v := by
  cases a with
  | exact n =>
    simp only [DVal.Rel] at h
    simp only [DVal.norm]
    split <;> simp only [DVal.Rel] <;> omega
  | ge n => simp only [DVal.Rel, DVal.norm] at h ⊢; omega

theorem DVal.add_rel {a b : DVal} {v w : Nat} (ha : a.Rel v) (hb : b.Rel w) :
    (a.add b).Rel (v + w) := by
  cases a <;> cases b <;> simp only [DVal.Rel, DVal.add, DVal.lo] at ha hb ⊢ <;> omega

theorem DVal.canEq_of {a b : DVal} {v : Nat} (ha : a.Rel v) (hb : b.Rel v) :
    a.canEq b = true := by
  cases a <;> cases b <;>
    simp only [DVal.Rel, DVal.canEq, beq_iff_eq, decide_eq_true_eq] at ha hb ⊢ <;> omega

theorem DVal.meet_rel {a b : DVal} {v : Nat} (ha : a.Rel v) (hb : b.Rel v) :
    (a.meet b).Rel v := by
  cases a <;> cases b <;> simp only [DVal.Rel, DVal.meet] at ha hb ⊢ <;> omega

theorem DVal.eq_of_surelyEq {a b : DVal} {v w : Nat} (ha : a.Rel v) (hb : b.Rel w)
    (h : a.surelyEq b = true) : v = w := by
  cases a <;> cases b <;> simp_all [DVal.Rel, DVal.surelyEq]

theorem DVal.avoid_rel {a b : DVal} {v w : Nat} (ha : a.Rel v) (hb : b.Rel w) (hne : v ≠ w) :
    (a.avoid b).Rel v := by
  cases a with
  | exact n => exact ha
  | ge p =>
    cases b with
    | ge q => exact ha
    | exact q =>
      simp only [DVal.Rel] at ha hb
      simp only [DVal.avoid]
      split <;> simp only [DVal.Rel] <;> omega

/-- `a` describes `c`: the same label and number of registers, and each register described.
The input is not constrained. -/
structure DConf.Rel (a : DConf) (c : Config) : Prop where
  pc : c.pc = a.pc
  size : c.regs.size = a.regs.size
  regs : ∀ r, (a.get r).Rel (c.get r)

theorem DConf.Rel.setPc {a : DConf} {c : Config} (h : a.Rel c) (l : Nat) :
    DConf.Rel { a with pc := l } { c with pc := l } :=
  ⟨rfl, h.size, h.regs⟩

theorem DConf.Rel.adv {a : DConf} {c : Config} (h : a.Rel c) : a.adv.Rel c.adv :=
  ⟨by simp [DConf.adv, Config.adv, h.pc], h.size, h.regs⟩

theorem DConf.Rel.input {a : DConf} {c : Config} (h : a.Rel c) (i : List Bool) :
    a.Rel { c with input := i } :=
  ⟨h.pc, h.size, h.regs⟩

theorem DConf.Rel.put {a : DConf} {c : Config} (h : a.Rel c) {v : DVal} {x : Nat}
    (hv : v.Rel x) (r : Nat) : (a.put r v).Rel (c.put r x) where
  pc := h.pc
  size := by simp [DConf.put, Config.put, h.size]
  regs j := by
    have hj := h.regs j
    simp only [DConf.get, DConf.put, Config.get, Config.put, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds, h.size] at hj ⊢
    by_cases hrj : r = j
    · subst hrj
      by_cases hr : r < a.regs.size
      · simpa [hr] using hv
      · simp [hr, DVal.Rel]
    · simp [hrj, hj]

/-- Refining a register to a value that still describes it. -/
theorem DConf.Rel.refine {a : DConf} {c : Config} (h : a.Rel c) {v : DVal} {r : Nat}
    (hv : v.Rel (c.get r)) : (a.put r v).Rel c := by
  simpa only [Config.put_get_self] using h.put hv r

theorem DConf.Rel.val {a : DConf} {c : Config} (h : a.Rel c) (x : Arg) :
    (a.val x).Rel (c.val x) := by
  cases x with
  | reg r => exact h.regs r
  | const k => simp [DConf.val, Config.val, DVal.Rel]

theorem DConf.jumps_mem {a : DConf} {v : DVal} {l size : Nat} (hv : v.Rel l) (hl : l < size) :
    { a with pc := l } ∈ a.jumps size v := by
  cases v with
  | exact n =>
    simp only [DVal.Rel] at hv
    subst hv
    simp [DConf.jumps, hl]
  | ge n =>
    simp only [DVal.Rel] at hv
    simp only [DConf.jumps, List.mem_map, List.mem_range'_1]
    exact ⟨l, ⟨hv, by omega⟩, rfl⟩

/-- `dsucc` at `r = x → t`, taken: the jump is covered. -/
theorem dsucc_eq_taken {P : Program} {T : Nat} {a : DConf} {c : Config} (h : a.Rel c)
    {r : Nat} {x : Arg} {t : Nat} {L : List DConf}
    (hL : a.istep T (fun b v => some (b.jumps P.body.size v)) (.eq r x t) = some L)
    (he : c.get r = c.val x) (hlt : c.get t < P.body.size) :
    ∃ a' ∈ L, a'.Rel { c with pc := c.get t } := by
  simp only [DConf.istep, ← apply_ite some, Option.map_some, Option.some.injEq] at hL
  subst hL
  have hA := h.regs r
  have hB := h.val x
  have hm := DVal.meet_rel hA (he ▸ hB)
  have hc := DVal.canEq_of hA (he ▸ hB)
  have h1 := h.refine hm
  cases x with
  | reg s =>
    have h2 := h1.refine (r := s) (v := (a.get r).meet (a.val (.reg s)))
      (by have e : c.get s = c.get r := he.symm
          rw [e]; exact hm)
    refine ⟨_, List.mem_append_left _ ?_, h2.setPc _⟩
    simp only [hc, ↓reduceIte]
    exact DConf.jumps_mem (h2.regs t) hlt
  | const k =>
    refine ⟨_, List.mem_append_left _ ?_, h1.setPc _⟩
    simp only [hc, ↓reduceIte]
    exact DConf.jumps_mem (h1.regs t) hlt

/-- `dsucc` at `r = x → t`, not taken: the next instruction is covered. -/
theorem dsucc_eq_fallthrough {P : Program} {T : Nat} {a : DConf} {c : Config} (h : a.Rel c)
    {r : Nat} {x : Arg} {t : Nat} {L : List DConf}
    (hL : a.istep T (fun b v => some (b.jumps P.body.size v)) (.eq r x t) = some L)
    (he : c.get r ≠ c.val x) : ∃ a' ∈ L, a'.Rel c.adv := by
  simp only [DConf.istep, ← apply_ite some, Option.map_some, Option.some.injEq] at hL
  subst hL
  have hA := h.regs r
  have hB := h.val x
  have hsure : (a.get r).surelyEq (a.val x) = false := by
    cases hq : (a.get r).surelyEq (a.val x)
    · rfl
    · exact absurd (DVal.eq_of_surelyEq hA hB hq) he
  have h1 := h.refine (DVal.avoid_rel hA hB he)
  cases x with
  | reg s =>
    have hsr : (s == r) = false := by
      cases hq : s == r
      · rfl
      · simp only [beq_iff_eq] at hq; subst hq; exact absurd rfl he
    have h2 := h1.refine (r := s) (v := (a.val (.reg s)).avoid (a.get r))
      (DVal.avoid_rel hB hA (Ne.symm he))
    refine ⟨_, List.mem_append_right _ ?_, h2.adv⟩
    simp [hsr, hsure]
  | const k =>
    refine ⟨_, List.mem_append_right _ ?_, h1.adv⟩
    simp [hsure]

theorem dsucc_sound {P : Program} {T : Nat} {a : DConf} {c : Config} (h : a.Rel c)
    {L : List DConf} (hL : dsucc P T a = some L) :
    step P c ≠ .halt ∧ ∀ c', step P c = .next c' → ∃ a' ∈ L, a'.Rel c' := by
  have one {a' : DConf} {c₀ : Config} (he : step P c = .next c₀) (h' : a'.Rel c₀)
      (hm : a' ∈ L) : step P c ≠ .halt ∧ ∀ c', step P c = .next c' → ∃ a' ∈ L, a'.Rel c' := by
    rw [he]
    exact ⟨by simp, fun c' hc' => by cases hc'; exact ⟨a', hm, h'⟩⟩
  unfold dsucc at hL
  cases hb : P.body[a.pc]? with
  | none => simp [step, h.pc, hb]
  | some i =>
    rw [hb] at hL
    have hs : step P c = exec P i c := by simp [step, h.pc, hb]
    cases i with
    | halt => cases hL
    | read r =>
      cases hL
      simp only [exec] at hs
      refine ⟨(by rw [hs]; split <;> simp), fun c' hc' => ?_⟩
      rw [hs] at hc'
      split at hc'
      · simp at hc'
      · next b bs _ =>
        simp only [Result.next.injEq] at hc'
        subst hc'
        have hb' : (DVal.exact b.toNat).Rel b.toNat := rfl
        refine ⟨(a.put r (.exact b.toNat)).adv, ?_, ((h.put hb' r).adv).input bs⟩
        cases b <;> simp
    | set r x =>
      cases hL
      exact one hs ((h.put (DVal.norm_rel T (h.val x)) r).adv) (by simp)
    | add r x =>
      cases hL
      exact one hs ((h.put (DVal.norm_rel T (DVal.add_rel (h.regs r) (h.val x))) r).adv)
        (by simp)
    | eq r x t =>
      simp only [exec] at hs
      refine ⟨(by rw [hs]; split <;> (try split) <;> simp), fun c' hc' => ?_⟩
      rw [hs] at hc'
      by_cases he : c.get r = c.val x
      · have hlt : c.get t < P.body.size := by
          refine Decidable.byContradiction fun hn => ?_
          simp [he, hn] at hc'
        simp only [he, hlt, ↓reduceIte, Result.next.injEq] at hc'
        subst hc'
        exact dsucc_eq_taken h hL he hlt
      · simp only [he, ↓reduceIte, Result.next.injEq] at hc'
        subst hc'
        exact dsucc_eq_fallthrough h hL he

theorem DConf.ofConcrete_rel (T pc : Nat) (regs : Array Nat) (input : List Bool) :
    (DConf.ofConcrete T pc regs).Rel ⟨pc, regs, input⟩ := by
  refine ⟨rfl, by simp [DConf.ofConcrete], fun r => ?_⟩
  simp only [DConf.ofConcrete, DConf.get, Config.get, Array.getD_eq_getD_getElem?,
    Array.getElem?_map]
  cases regs[r]? with
  | none => simp [DVal.Rel]
  | some v => exact DVal.norm_rel (a := .exact v) T rfl

/-! ## Closed sets -/

/-- A set closed under an abstract step that covers the concrete one (through `R`) proves that
no run from a configuration that one of its members covers halts. The configurations can be of
any type `α`. -/
theorem never_halts_of_stepClosed {α : Type} {P : Program} {succ : α → Option (List α)}
    {R : α → Config → Prop}
    (hR : ∀ a L c, succ a = some L → R a c →
      step P c ≠ .halt ∧ ∀ c', step P c = .next c' → ∃ a' ∈ L, R a' c')
    {S : α → Prop} (hS : StepClosed succ S) {a0 : α} (hS0 : S a0) {c0 : Config}
    (h0 : R a0 c0) (m : Nat) : run P m c0 ≠ .halt := by
  refine run_ne_halt_of_inv (fun c => ∃ a, S a ∧ R a c) ?_ ⟨a0, hS0, h0⟩ m
  rintro c ⟨a, ha, hac⟩
  obtain ⟨L, hL, hLH⟩ := hS a ha
  obtain ⟨h1, h2⟩ := hR a L c hL hac
  refine ⟨h1, fun c' hc' => ?_⟩
  obtain ⟨a', ha', hr⟩ := h2 c' hc'
  exact ⟨a', hLH a' ha', hr⟩

/-- `never_halts_of_stepClosed` for the hash-set search `closedFromH`, at any type of abstract
configurations. -/
theorem closedFromH_never_halts {α : Type} [BEq α] [LawfulBEq α] [Hashable α] {P : Program}
    {succ : α → Option (List α)} {R : α → Config → Prop}
    (hR : ∀ a L c, succ a = some L → R a c →
      step P c ≠ .halt ∧ ∀ c', step P c = .next c' → ∃ a' ∈ L, R a' c')
    {budget : Nat} {a0 : α} (h : closedFromH succ budget a0 = true) {c0 : Config}
    (h0 : R a0 c0) (m : Nat) : run P m c0 ≠ .halt := by
  obtain ⟨S, hS0, hS⟩ := closedFromH_sound h
  exact never_halts_of_stepClosed hR hS hS0 h0 m

/-- `never_halts_of_stepClosed` for `closedFrom`. -/
theorem closedFrom_never_halts {P : Program} {succ : DConf → Option (List DConf)}
    {R : DConf → Config → Prop}
    (hR : ∀ a L c, succ a = some L → R a c →
      step P c ≠ .halt ∧ ∀ c', step P c = .next c' → ∃ a' ∈ L, R a' c')
    {budget : Nat} {a0 : DConf} (h : closedFrom succ budget a0 = true) {c0 : Config}
    (h0 : R a0 c0) (m : Nat) : run P m c0 ≠ .halt := by
  obtain ⟨H, hH0, hS⟩ := closedFromK_sound h
  exact never_halts_of_stepClosed hR hS hH0 h0 m

/-- `deadFrom` proves that no run from `(pc, regs)` halts, whatever the input. -/
theorem deadFrom_sound {P : Program} {T budget pc : Nat} {regs : Array Nat}
    (h : deadFrom P T budget pc regs = true) (input : List Bool) (m : Nat) :
    run P m ⟨pc, regs, input⟩ ≠ .halt :=
  closedFrom_never_halts (fun _ _ _ hL hac => dsucc_sound hac hL) h
    (DConf.ofConcrete_rel T pc regs input) m

end Chaitin.U2
