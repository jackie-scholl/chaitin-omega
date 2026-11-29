import Chaitin.U2.Dead
import Std.Data.TreeMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# A faster `deadFrom` for compiled code

`deadFrom` keeps its configurations in a tree map keyed by `DConf.key`, so that the kernel can
evaluate it, and checks the set it found once more with `dClosed`. Compiled code runs
`deadFromFast` instead (`deadFrom_eq_fast`, a `@[csimp]` lemma): the same search, in the same
order, over a hash set of configurations, and without the second check, which always passes
when the search succeeds (`dClosed_of_dSearch`).
-/

namespace Chaitin.U2

deriving instance Hashable for DVal
deriving instance Hashable for DConf

/-- `dSearch` over a hash set, saying only whether it succeeds. -/
def dSearchH (P : Program) (T : Nat) : Nat → List DConf → Std.HashSet DConf → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | n + 1, a :: stack, seen =>
    match dsucc P T a with
    | none => false
    | some succ =>
      let (stack, seen) := succ.foldl (init := (stack, seen)) fun (st, sn) b =>
        if sn.contains b then (st, sn) else (b :: st, sn.insert b)
      dSearchH P T n stack seen

def deadFromFast (P : Program) (T budget pc : Nat) (regs : Array Nat) : Bool :=
  let a0 := DConf.ofConcrete T pc regs
  dSearchH P T budget [a0] ((∅ : Std.HashSet DConf).insert a0)

/-! ## The key is injective -/

theorem DVal.code_inj {a b : DVal} (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> simp only [DVal.code] at h <;> first | (congr 1; omega) | omega

theorem DConf.key_inj {a b : DConf} (h : a.key = b.key) : a = b := by
  obtain ⟨pa, ra⟩ := a
  obtain ⟨pb, rb⟩ := b
  simp only [DConf.key, List.cons.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [List.map_inj_right fun _ _ => DVal.code_inj, Array.toList_inj] at h2
  rw [h1, h2]

/-! ## The tree map and the hash set agree -/

/-- The fold of `dSearch`. -/
def dStepT (p : List DConf × DSet) (b : DConf) : List DConf × DSet :=
  if p.2.contains b.key then p else (b :: p.1, p.2.insert b.key b)

/-- The fold of `dSearchH`. -/
def dStepH (p : List DConf × Std.HashSet DConf) (b : DConf) : List DConf × Std.HashSet DConf :=
  if p.2.contains b then p else (b :: p.1, p.2.insert b)

def SimRel (t : DSet) (h : Std.HashSet DConf) : Prop := ∀ a : DConf, t.contains a.key = h.contains a

theorem SimRel.insert {t : DSet} {h : Std.HashSet DConf} (r : SimRel t h) (b : DConf) :
    SimRel (t.insert b.key b) (h.insert b) := by
  intro a
  rw [Std.TreeMap.contains_insert, Std.HashSet.contains_insert, r a]
  congr 1
  cases hb : (b == a) with
  | true =>
    simp only [beq_iff_eq] at hb
    subst hb
    simp [Std.ReflCmp.compare_self]
  | false =>
    simp only [beq_eq_false_iff_ne] at hb
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro hc
    exact hb (DConf.key_inj (Std.LawfulEqCmp.eq_of_compare hc))

theorem fold_sim : ∀ (l : List DConf) (st : List DConf) (t : DSet) (h : Std.HashSet DConf),
    SimRel t h → (l.foldl dStepT (st, t)).1 = (l.foldl dStepH (st, h)).1 ∧
      SimRel (l.foldl dStepT (st, t)).2 (l.foldl dStepH (st, h)).2
  | [], _, _, _, r => ⟨rfl, r⟩
  | b :: l, st, t, h, r => by
    simp only [List.foldl_cons]
    unfold dStepT dStepH
    simp only
    rw [r b]
    split
    · exact fold_sim l st t h r
    · exact fold_sim l (b :: st) _ _ (r.insert b)

theorem dSearch_sim (P : Program) (T : Nat) : ∀ n stack (t : DSet) (h : Std.HashSet DConf),
    SimRel t h → (dSearch P T n stack t).isSome = dSearchH P T n stack h
  | 0, _, _, _, _ => rfl
  | _ + 1, [], _, _, _ => rfl
  | n + 1, a :: stack, t, h, r => by
    rw [dSearch, dSearchH]
    cases dsucc P T a with
    | none => rfl
    | some succ =>
      have := fold_sim succ stack t h r
      change (dSearch P T n (succ.foldl dStepT (stack, t)).1
        (succ.foldl dStepT (stack, t)).2).isSome =
        dSearchH P T n (succ.foldl dStepH (stack, h)).1 (succ.foldl dStepH (stack, h)).2
      rw [this.1]
      exact dSearch_sim P T n _ _ _ this.2

/-! ## The search finds a closed set -/

/-- Every entry is stored under its key. -/
def DSet.Keyed (H : DSet) : Prop := ∀ k (a : DConf), H[k]? = some a → a.key = k

theorem DSet.has_iff {H : DSet} {a : DConf} : H.has a = true ↔ H[a.key]? = some a := by
  simp [DSet.has]

theorem DSet.Keyed.has {H : DSet} (hK : H.Keyed) {k : List Nat} {a : DConf}
    (h : H[k]? = some a) : H.has a = true := by
  rw [DSet.has_iff, hK k a h]
  exact h

/-- What the fold of `dSearch` keeps. -/
theorem fold_inv : ∀ (l : List DConf) (st : List DConf) (H : DSet), H.Keyed →
    let r := l.foldl dStepT (st, H)
    r.2.Keyed ∧ (∀ x, H.has x = true → r.2.has x = true) ∧ (∀ b ∈ l, r.2.has b = true) ∧
      (∀ x, r.2.has x = true → H.has x = true ∨ x ∈ r.1) ∧ (∀ x ∈ st, x ∈ r.1) ∧
      (∀ x ∈ r.1, x ∈ st ∨ r.2.has x = true)
  | [], st, H, hK => by
    refine ⟨hK, fun _ h => h, by simp, fun _ h => .inl h, fun _ h => h, fun _ h => .inl h⟩
  | b :: l, st, H, hK => by
    simp only [List.foldl_cons]
    unfold dStepT
    split
    · next hc =>
      have hb : H.has b = true := by
        rw [Std.TreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at hc
        obtain ⟨x, hx⟩ := hc
        have := hK _ _ hx
        rw [DConf.key_inj this] at hx
        exact hK.has hx
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := fold_inv l st H hK
      refine ⟨i1, i2, ?_, i4, i5, i6⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact i2 _ hb
      · exact i3 x hx
    · next hc =>
      simp only [Bool.not_eq_true] at hc
      have hK' : DSet.Keyed (H.insert b.key b) := by
        intro k a h
        rw [Std.TreeMap.getElem?_insert] at h
        split at h
        · next he =>
          cases h
          exact Std.LawfulEqCmp.eq_of_compare he
        · exact hK k a h
      have mono : ∀ x, H.has x = true → DSet.has (H.insert b.key b) x = true := by
        intro x hx
        rw [DSet.has_iff] at hx ⊢
        rw [Std.TreeMap.getElem?_insert]
        split
        · next he =>
          have := Std.LawfulEqCmp.eq_of_compare he
          rw [Std.TreeMap.contains_eq_isSome_getElem?, this, hx] at hc
          cases hc
        · exact hx
      have hbn : DSet.has (H.insert b.key b) b = true := by
        rw [DSet.has_iff, Std.TreeMap.getElem?_insert]
        simp [Std.ReflCmp.compare_self]
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := fold_inv l (b :: st) _ hK'
      refine ⟨i1, fun x hx => i2 x (mono x hx), ?_, ?_, fun x hx => i5 x (List.mem_cons_of_mem _ hx),
        ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact i2 _ hbn
        · exact i3 x hx
      · intro x hx
        rcases i4 x hx with h | h
        · rw [DSet.has_iff, Std.TreeMap.getElem?_insert] at h
          split at h
          · next he =>
            cases h
            exact .inr (i5 _ (List.mem_cons_self ..))
          · exact .inl ((DSet.has_iff).mpr h)
        · exact .inr h
      · intro x hx
        rcases i6 x hx with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inr (i2 _ hbn)
          · exact .inl h
        · exact .inr h

/-- The invariant of `dSearch`: every configuration found is on the stack or has its
successors found. -/
def DInv (P : Program) (T : Nat) (stack : List DConf) (H : DSet) : Prop :=
  H.Keyed ∧ (∀ b ∈ stack, H.has b = true) ∧
    ∀ x, H.has x = true → x ∈ stack ∨ ∃ L, dsucc P T x = some L ∧ ∀ y ∈ L, H.has y = true

theorem dSearch_inv (P : Program) (T : Nat) : ∀ n stack (H H' : DSet), DInv P T stack H →
    dSearch P T n stack H = some H' →
      (∀ x, H.has x = true → H'.has x = true) ∧ H'.Keyed ∧
        ∀ x, H'.has x = true → ∃ L, dsucc P T x = some L ∧ ∀ y ∈ L, H'.has y = true
  | 0, _, _, _, _, h => by simp [dSearch] at h
  | _ + 1, [], H, H', ⟨hK, _, hC⟩, h => by
    simp only [dSearch, Option.some.injEq] at h
    subst h
    refine ⟨fun _ h => h, hK, fun x hx => ?_⟩
    rcases hC x hx with h | h
    · simp at h
    · exact h
  | n + 1, a :: stack, H, H', ⟨hK, hS, hC⟩, h => by
    simp only [dSearch] at h
    split at h
    · cases h
    · next succ hs =>
      have eT : succ.foldl (init := (stack, H)) (fun (st, sn) b =>
          let k := b.key
          if sn.contains k then (st, sn) else (b :: st, sn.insert k b)) =
          succ.foldl dStepT (stack, H) := rfl
      rw [eT] at h
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := fold_inv succ stack H hK
      have inv : DInv P T (succ.foldl dStepT (stack, H)).1 (succ.foldl dStepT (stack, H)).2 := by
        refine ⟨i1, fun x hx => ?_, fun x hx => ?_⟩
        · rcases i6 x hx with h | h
          · exact i2 _ (hS x (List.mem_cons_of_mem _ h))
          · exact h
        · rcases i4 x hx with h | h
          · rcases hC x h with h | ⟨L, hL, hy⟩
            · rcases List.mem_cons.mp h with rfl | h
              · exact .inr ⟨succ, hs, i3⟩
              · exact .inl (i5 x h)
            · exact .inr ⟨L, hL, fun y hy' => i2 y (hy y hy')⟩
          · exact .inl h
      obtain ⟨j1, j2, j3⟩ := dSearch_inv P T n _ _ H' inv h
      exact ⟨fun x hx => j1 x (i2 x hx), j2, j3⟩

theorem dClosed_of_dSearch {P : Program} {T n : Nat} {a0 : DConf} {H : DSet}
    (h : dSearch P T n [a0] ((∅ : DSet).insert a0.key a0) = some H) :
    (H.has a0 && dClosed P T H) = true := by
  have h0 : DSet.has ((∅ : DSet).insert a0.key a0) a0 = true := by
    rw [DSet.has_iff, Std.TreeMap.getElem?_insert]
    simp [Std.ReflCmp.compare_self]
  have inv : DInv P T [a0] ((∅ : DSet).insert a0.key a0) := by
    refine ⟨fun k a h => ?_, fun b hb => ?_, fun x hx => .inl ?_⟩
    · rw [Std.TreeMap.getElem?_insert] at h
      split at h
      · next he => cases h; exact Std.LawfulEqCmp.eq_of_compare he
      · simp at h
    · simp only [List.mem_singleton] at hb
      subst hb
      exact h0
    · rw [DSet.has_iff, Std.TreeMap.getElem?_insert] at hx
      split at hx
      · cases hx; simp
      · simp at hx
  obtain ⟨j1, j2, j3⟩ := dSearch_inv P T n _ _ H inv h
  simp only [Bool.and_eq_true]
  refine ⟨j1 _ h0, ?_⟩
  unfold dClosed
  rw [List.all_eq_true]
  rintro ⟨k, x⟩ hm
  have hx : H[k]? = some x := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hm
  obtain ⟨L, hL, hy⟩ := j3 x (j2.has hx)
  simp only [hL, List.all_eq_true]
  exact hy

theorem deadFrom_eq_fast' (P : Program) (T budget pc : Nat) (regs : Array Nat) :
    deadFrom P T budget pc regs = deadFromFast P T budget pc regs := by
  unfold deadFrom deadFromFast
  dsimp only
  have hr : SimRel ((∅ : DSet).insert (DConf.ofConcrete T pc regs).key (DConf.ofConcrete T pc regs))
      ((∅ : Std.HashSet DConf).insert (DConf.ofConcrete T pc regs)) := by
    intro a
    have : SimRel (∅ : DSet) (∅ : Std.HashSet DConf) := fun a => by simp
    exact this.insert _ a
  rw [← dSearch_sim P T budget _ _ _ hr]
  split
  · next h => rw [h]; rfl
  · next H h => rw [h, dClosed_of_dSearch h]; rfl

/-- Compiled code runs `deadFromFast` for `deadFrom`. -/
@[csimp] theorem deadFrom_eq_fast : @deadFrom = @deadFromFast := by
  funext P T budget pc regs
  exact deadFrom_eq_fast' P T budget pc regs

end Chaitin.U2
