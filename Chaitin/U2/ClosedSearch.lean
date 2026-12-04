module

public import Std.Data.TreeMap.Lemmas
public import Std.Data.HashSet.Lemmas

/-!
# A closed set by worklist search

The dead checks (`Chaitin.U2.Dead`, `Chaitin.U2.TextDead`, `Chaitin.U2.RelDead`) look for a set of
abstract configurations that contains a start `a0` and is *closed* under an abstract step
`succ : α → Option (List α)`: every configuration in it has successors (`succ` is not `none`),
all in it. A worklist collects the configurations reachable from `a0`, for at most `budget`
steps.

Two versions run the same search, in the same order:
* `closedFromK key succ budget a0`, for the kernel, keeps the configurations in a tree map under
  `key`, since a hash set's hash is opaque to the kernel. It then checks the set it found once
  more with `kClosed`, so that its soundness (`closedFromK_sound`) does not depend on the search.
* `closedFromH succ budget a0`, for compiled code, keeps them in a hash set, without the second
  check. `closedFromH_sound` proves it directly, for any type of configurations.

`closedFromK_eq_H` proves the two equal when `key` is injective; an instance proves it once for
its configuration type and makes it a `@[csimp]` lemma (`Chaitin.U2.closedFrom_eq_fast`). The
code runs `closedFromHF`, `closedFromH` with one hash lookup per successor (`hSearchF`), which
`closedFromHF_eq` proves equal to it.
-/

@[expose] public section

namespace Chaitin.U2

variable {α κ : Type}

/-- Every configuration of `S` has successors under `succ`, all in `S`. -/
def StepClosed (succ : α → Option (List α)) (S : α → Prop) : Prop :=
  ∀ a, S a → ∃ L, succ a = some L ∧ ∀ b ∈ L, S b

/-! ## The search for the kernel -/

/-- `a` is in `H`, under its key. -/
def kHas [DecidableEq α] [Ord κ] (key : α → κ) (H : Std.TreeMap κ α) (a : α) : Bool :=
  H[key a]? == some a

/-- Worklist search under `succ` from `stack`; `seen` holds every configuration found so far,
each under its key. `none` if `succ` fails somewhere, or the search runs out of `n` steps. -/
def kSearch [Ord κ] (key : α → κ) (succ : α → Option (List α)) :
    Nat → List α → Std.TreeMap κ α → Option (Std.TreeMap κ α)
  | 0, _, _ => none
  | _ + 1, [], seen => some seen
  | n + 1, a :: stack, seen =>
    match succ a with
    | none => none
    | some next =>
      let (stack, seen) := next.foldl (init := (stack, seen)) fun (st, sn) b =>
        let k := key b
        if sn.contains k then (st, sn) else (b :: st, sn.insert k b)
      kSearch key succ n stack seen

/-- Every configuration of `H` has successors, all in `H`. -/
def kClosed [DecidableEq α] [Ord κ] (key : α → κ) (succ : α → Option (List α))
    (H : Std.TreeMap κ α) : Bool :=
  H.toList.all fun (_, a) =>
    match succ a with
    | none => false
    | some L => L.all (kHas key H)

/-- A set that contains `a0` and is closed under `succ` was found within `budget` steps
(`closedFromK_sound`). -/
def closedFromK [DecidableEq α] [Ord κ] (key : α → κ) (succ : α → Option (List α)) (budget : Nat)
    (a0 : α) : Bool :=
  match kSearch key succ budget [a0] ((∅ : Std.TreeMap κ α).insert (key a0) a0) with
  | none => false
  | some H => kHas key H a0 && kClosed key succ H

/-! ## The search for compiled code -/

/-- `kSearch` over a hash set, saying only whether it succeeds. -/
def hSearch [BEq α] [Hashable α] (succ : α → Option (List α)) :
    Nat → List α → Std.HashSet α → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | n + 1, a :: stack, seen =>
    match succ a with
    | none => false
    | some next =>
      let (stack, seen) := next.foldl (init := (stack, seen)) fun (st, sn) b =>
        if sn.contains b then (st, sn) else (b :: st, sn.insert b)
      hSearch succ n stack seen

/-- `closedFromK` over a hash set, without the second check (`closedFromH_sound`). -/
def closedFromH [BEq α] [Hashable α] (succ : α → Option (List α)) (budget : Nat) (a0 : α) :
    Bool :=
  hSearch succ budget [a0] ((∅ : Std.HashSet α).insert a0)

/-- `hSearch` with one hash lookup per successor (`HashSet.containsThenInsert`). -/
def hSearchF [BEq α] [Hashable α] (succ : α → Option (List α)) :
    Nat → List α → Std.HashSet α → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | n + 1, a :: stack, seen =>
    match succ a with
    | none => false
    | some next =>
      let (stack, seen) := next.foldl (init := (stack, seen)) fun (st, sn) b =>
        match sn.containsThenInsert b with
        | (true, sn) => (st, sn)
        | (false, sn) => (b :: st, sn)
      hSearchF succ n stack seen

/-- The room of the set of `closedFromHF` at the start: most searches stay below it. -/
def hCapacity : Nat := 64

/-- `closedFromH` by `hSearchF`, from a set with room for `hCapacity` configurations
(`closedFromHF_eq`). Inlined, so that a module that calls it specializes the search at its own
`succ`: under the module system a module exports the compiled body only of a definition marked
`@[inline]` or `@[specialize]`, or of a small one. -/
@[inline] def closedFromHF [BEq α] [Hashable α] (succ : α → Option (List α)) (budget : Nat)
    (a0 : α) : Bool :=
  hSearchF succ budget [a0] ((Std.HashSet.emptyWithCapacity hCapacity : Std.HashSet α).insert a0)

/-- `closedFromHF` from a set with room for `cap` configurations (`closedFromHFWith_eq`): a
search that fills its budget saves the rehashing of every resize when `cap` is about its size. -/
@[inline] def closedFromHFWith [BEq α] [Hashable α] (cap : Nat) (succ : α → Option (List α))
    (budget : Nat) (a0 : α) : Bool :=
  hSearchF succ budget [a0] ((Std.HashSet.emptyWithCapacity cap : Std.HashSet α).insert a0)

/-- Room for the configurations of a search that fills its budget of `budget` steps: under the
steps of `deadFrom` and `aDeadWith` it holds about `1.2 · budget` of them, and each resize of the
set rehashes all it holds, which costs more than the room. -/
def budgetCapacity (budget : Nat) : Nat := budget + budget / 2

/-! ## The invariants -/

/-- The fold of `hSearch`. -/
def hStep [BEq α] [Hashable α] (p : List α × Std.HashSet α) (b : α) : List α × Std.HashSet α :=
  if p.2.contains b then p else (b :: p.1, p.2.insert b)

/-- The invariant of `hSearch`: the stack is in `H`, and every configuration of `H` is on the
stack or has its successors in `H`. -/
def HInv [BEq α] [Hashable α] (succ : α → Option (List α)) (stack : List α) (H : Std.HashSet α) :
    Prop :=
  (∀ b ∈ stack, H.contains b = true) ∧
    ∀ x, H.contains x = true → x ∈ stack ∨ ∃ L, succ x = some L ∧ ∀ y ∈ L, H.contains y = true

/-- The fold of `kSearch`. -/
def kStep [Ord κ] (key : α → κ) (p : List α × Std.TreeMap κ α) (b : α) :
    List α × Std.TreeMap κ α :=
  if p.2.contains (key b) then p else (b :: p.1, p.2.insert (key b) b)

/-- Every entry is stored under its key. -/
def Keyed [Ord κ] (key : α → κ) (H : Std.TreeMap κ α) : Prop :=
  ∀ k (a : α), H[k]? = some a → key a = k

/-- The invariant of `kSearch`: every configuration found is on the stack or has its
successors found. -/
def KInv [DecidableEq α] [Ord κ] (key : α → κ) (succ : α → Option (List α)) (stack : List α)
    (H : Std.TreeMap κ α) : Prop :=
  Keyed key H ∧ (∀ b ∈ stack, kHas key H b = true) ∧
    ∀ x, kHas key H x = true → x ∈ stack ∨ ∃ L, succ x = some L ∧ ∀ y ∈ L, kHas key H y = true

/-- The tree map `t` and the hash set `h` hold the same configurations. -/
def SimRel [Ord κ] [BEq α] [Hashable α] (key : α → κ) (t : Std.TreeMap κ α)
    (h : Std.HashSet α) : Prop :=
  ∀ a : α, t.contains (key a) = h.contains a

/-! ## The hash-set search finds a closed set -/

section Hash

variable [BEq α] [LawfulBEq α] [Hashable α]

/-- What the fold of `hSearch` keeps. -/
theorem hFold_inv : ∀ (l st : List α) (H : Std.HashSet α),
    let r := l.foldl hStep (st, H)
    (∀ x, H.contains x = true → r.2.contains x = true) ∧ (∀ b ∈ l, r.2.contains b = true) ∧
      (∀ x, r.2.contains x = true → H.contains x = true ∨ x ∈ r.1) ∧ (∀ x ∈ st, x ∈ r.1) ∧
      (∀ x ∈ r.1, x ∈ st ∨ r.2.contains x = true)
  | [], st, H => by
    refine ⟨fun _ h => h, by simp, fun _ h => .inl h, fun _ h => h, fun _ h => .inl h⟩
  | b :: l, st, H => by
    simp only [List.foldl_cons]
    unfold hStep
    split
    · next hc =>
      obtain ⟨i1, i2, i3, i4, i5⟩ := hFold_inv l st H
      refine ⟨i1, ?_, i3, i4, i5⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact i1 _ hc
      · exact i2 x hx
    · next hc =>
      simp only [Bool.not_eq_true] at hc
      have mono : ∀ x, H.contains x = true → (H.insert b).contains x = true := fun x hx => by
        simp [Std.HashSet.contains_insert, hx]
      have hbn : (H.insert b).contains b = true := by simp [Std.HashSet.contains_insert]
      obtain ⟨i1, i2, i3, i4, i5⟩ := hFold_inv l (b :: st) (H.insert b)
      refine ⟨fun x hx => i1 x (mono x hx), ?_, ?_, fun x hx => i4 x (List.mem_cons_of_mem _ hx),
        ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact i1 _ hbn
        · exact i2 x hx
      · intro x hx
        rcases i3 x hx with h | h
        · rw [Std.HashSet.contains_insert] at h
          rcases Bool.or_eq_true_iff.mp h with h | h
          · simp only [beq_iff_eq] at h
            subst h
            exact .inr (i4 _ (List.mem_cons_self ..))
          · exact .inl h
        · exact .inr h
      · intro x hx
        rcases i5 x hx with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inr (i1 _ hbn)
          · exact .inl h
        · exact .inr h

theorem hSearch_sound (succ : α → Option (List α)) : ∀ n stack (H : Std.HashSet α),
    HInv succ stack H → hSearch succ n stack H = true →
      ∃ S : α → Prop, (∀ x, H.contains x = true → S x) ∧ StepClosed succ S
  | 0, _, _, _, h => by simp [hSearch] at h
  | _ + 1, [], H, ⟨_, hC⟩, _ => by
    refine ⟨fun x => H.contains x = true, fun _ h => h, fun x hx => ?_⟩
    rcases hC x hx with h | h
    · simp at h
    · exact h
  | n + 1, a :: stack, H, ⟨hS, hC⟩, h => by
    simp only [hSearch] at h
    split at h
    · cases h
    · next next hs =>
      have eH : next.foldl (init := (stack, H)) (fun (st, sn) b =>
          if sn.contains b then (st, sn) else (b :: st, sn.insert b)) =
          next.foldl hStep (stack, H) := rfl
      rw [eH] at h
      obtain ⟨i1, i2, i3, i4, i5⟩ := hFold_inv next stack H
      have inv : HInv succ (next.foldl hStep (stack, H)).1 (next.foldl hStep (stack, H)).2 := by
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · rcases i5 x hx with h | h
          · exact i1 _ (hS x (List.mem_cons_of_mem _ h))
          · exact h
        · rcases i3 x hx with h | h
          · rcases hC x h with h | ⟨L, hL, hy⟩
            · rcases List.mem_cons.mp h with rfl | h
              · exact .inr ⟨next, hs, i2⟩
              · exact .inl (i4 x h)
            · exact .inr ⟨L, hL, fun y hy' => i1 y (hy y hy')⟩
          · exact .inl h
      obtain ⟨S, hHS, hcl⟩ := hSearch_sound succ n _ _ inv h
      exact ⟨S, fun x hx => hHS x (i1 x hx), hcl⟩

/-- `closedFromH` finds a set that contains `a0` and is closed under `succ`. -/
theorem closedFromH_sound {succ : α → Option (List α)} {budget : Nat} {a0 : α}
    (h : closedFromH succ budget a0 = true) : ∃ S : α → Prop, S a0 ∧ StepClosed succ S := by
  have h0 : ((∅ : Std.HashSet α).insert a0).contains a0 = true := by
    simp [Std.HashSet.contains_insert]
  have inv : HInv succ [a0] ((∅ : Std.HashSet α).insert a0) := by
    refine ⟨fun b hb => ?_, fun x hx => .inl ?_⟩
    · simp only [List.mem_singleton] at hb
      subst hb
      exact h0
    · simp only [Std.HashSet.contains_insert, Std.HashSet.contains_empty, Bool.or_false,
        beq_iff_eq] at hx
      simp [hx]
  obtain ⟨S, hS, hcl⟩ := hSearch_sound succ budget _ _ inv h
  exact ⟨S, hS a0 h0, hcl⟩

theorem hSearchF_eq (succ : α → Option (List α)) : ∀ (n : Nat) (stack : List α)
    (H1 H2 : Std.HashSet α), (∀ x, H1.contains x = H2.contains x) →
    hSearchF succ n stack H1 = hSearch succ n stack H2
  | 0, _, _, _, _ => rfl
  | _ + 1, [], _, _, _ => rfl
  | n + 1, a :: stack, H1, H2, h => by
    simp only [hSearchF, hSearch]
    cases succ a with
    | none => rfl
    | some next =>
      have hf : ∀ (L : List α) (st : List α) (S1 S2 : Std.HashSet α),
          (∀ x, S1.contains x = S2.contains x) →
          let r1 := L.foldl (init := (st, S1)) fun (st, sn) b =>
            match sn.containsThenInsert b with
            | (true, sn) => (st, sn)
            | (false, sn) => (b :: st, sn)
          let r2 := L.foldl (init := (st, S2)) fun (st, sn) b =>
            if sn.contains b then (st, sn) else (b :: st, sn.insert b)
          r1.1 = r2.1 ∧ ∀ x, r1.2.contains x = r2.2.contains x := by
        intro L
        induction L with
        | nil => intro st S1 S2 hS; exact ⟨rfl, hS⟩
        | cons b L ih =>
          intro st S1 S2 hS
          simp only [List.foldl_cons]
          have e : S1.containsThenInsert b = (S1.contains b, S1.insert b) := by
            rw [← Std.HashSet.containsThenInsert_fst, ← Std.HashSet.containsThenInsert_snd]
          have hi2 : ∀ x, (S1.insert b).contains x = (S2.insert b).contains x := by
            intro x
            rw [Std.HashSet.contains_insert, Std.HashSet.contains_insert, hS x]
          rw [e]
          cases hb : S1.contains b
          · have hb2 : S2.contains b = false := by rw [← hS]; exact hb
            simp only [hb2]
            exact ih _ _ _ hi2
          · have hb2 : S2.contains b = true := by rw [← hS]; exact hb
            simp only [hb2, ite_true]
            have hi : ∀ x, (S1.insert b).contains x = S2.contains x := by
              intro x
              rw [Std.HashSet.contains_insert, hS x]
              cases hx : (b == x)
              · simp
              · simp only [beq_iff_eq] at hx; subst hx; simp [hb2]
            exact ih _ _ _ hi
      obtain ⟨h1, h2⟩ := hf next stack H1 H2 h
      simp only at h1 h2 ⊢
      rw [h1]
      exact hSearchF_eq succ n _ _ _ h2

theorem closedFromHF_eq (succ : α → Option (List α)) (budget : Nat) (a0 : α) :
    closedFromHF succ budget a0 = closedFromH succ budget a0 :=
  hSearchF_eq succ budget [a0] _ _ fun x => by
    simp [Std.HashSet.contains_insert, Std.HashSet.contains_emptyWithCapacity]

theorem closedFromHFWith_eq (cap : Nat) (succ : α → Option (List α)) (budget : Nat) (a0 : α) :
    closedFromHFWith cap succ budget a0 = closedFromH succ budget a0 :=
  hSearchF_eq succ budget [a0] _ _ fun x => by
    simp [Std.HashSet.contains_insert, Std.HashSet.contains_emptyWithCapacity]

end Hash

/-! ## The tree-map search finds a closed set -/

section Tree

variable [DecidableEq α] [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ]

omit [Std.TransOrd κ] [Std.LawfulEqOrd κ] in
theorem kHas_iff {key : α → κ} {H : Std.TreeMap κ α} {a : α} :
    kHas key H a = true ↔ H[key a]? = some a := by
  simp [kHas]

/-- `closedFromK` finds a set that contains `a0` and is closed under `succ`. -/
theorem closedFromK_sound {key : α → κ} {succ : α → Option (List α)} {budget : Nat} {a0 : α}
    (h : closedFromK key succ budget a0 = true) :
    ∃ H : Std.TreeMap κ α, kHas key H a0 = true ∧ StepClosed succ (kHas key H · = true) := by
  unfold closedFromK at h
  split at h
  · simp at h
  · next H _ =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨h0, hcl⟩ := h
    refine ⟨H, h0, fun a ha => ?_⟩
    unfold kClosed at hcl
    have hm : (key a, a) ∈ H.toList :=
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (kHas_iff.mp ha)
    have hx := List.all_eq_true.mp hcl _ hm
    dsimp only at hx
    split at hx
    · simp at hx
    · next L hL => exact ⟨L, hL, fun b hb => List.all_eq_true.mp hx b hb⟩

/-! ## The two searches agree -/

omit [Std.TransOrd κ] [Std.LawfulEqOrd κ] in
theorem Keyed.has {key : α → κ} {H : Std.TreeMap κ α} (hK : Keyed key H) {k : κ} {a : α}
    (h : H[k]? = some a) : kHas key H a = true := by
  rw [kHas_iff, hK k a h]
  exact h

variable {key : α → κ} (hinj : ∀ a b, key a = key b → a = b)
include hinj

/-- What the fold of `kSearch` keeps. -/
theorem kFold_inv : ∀ (l st : List α) (H : Std.TreeMap κ α), Keyed key H →
    let r := l.foldl (kStep key) (st, H)
    Keyed key r.2 ∧ (∀ x, kHas key H x = true → kHas key r.2 x = true) ∧
      (∀ b ∈ l, kHas key r.2 b = true) ∧
      (∀ x, kHas key r.2 x = true → kHas key H x = true ∨ x ∈ r.1) ∧ (∀ x ∈ st, x ∈ r.1) ∧
      (∀ x ∈ r.1, x ∈ st ∨ kHas key r.2 x = true)
  | [], st, H, hK => by
    refine ⟨hK, fun _ h => h, by simp, fun _ h => .inl h, fun _ h => h, fun _ h => .inl h⟩
  | b :: l, st, H, hK => by
    simp only [List.foldl_cons]
    unfold kStep
    split
    · next hc =>
      have hb : kHas key H b = true := by
        rw [Std.TreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at hc
        obtain ⟨x, hx⟩ := hc
        rw [hinj _ _ (hK _ _ hx)] at hx
        exact hK.has hx
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := kFold_inv l st H hK
      refine ⟨i1, i2, ?_, i4, i5, i6⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact i2 _ hb
      · exact i3 x hx
    · next hc =>
      simp only [Bool.not_eq_true] at hc
      have hK' : Keyed key (H.insert (key b) b) := by
        intro k a h
        rw [Std.TreeMap.getElem?_insert] at h
        split at h
        · next he =>
          cases h
          exact Std.LawfulEqCmp.eq_of_compare he
        · exact hK k a h
      have mono : ∀ x, kHas key H x = true → kHas key (H.insert (key b) b) x = true := by
        intro x hx
        rw [kHas_iff] at hx ⊢
        rw [Std.TreeMap.getElem?_insert]
        split
        · next he =>
          have := Std.LawfulEqCmp.eq_of_compare he
          rw [Std.TreeMap.contains_eq_isSome_getElem?, this, hx] at hc
          cases hc
        · exact hx
      have hbn : kHas key (H.insert (key b) b) b = true := by
        rw [kHas_iff, Std.TreeMap.getElem?_insert]
        simp [Std.ReflCmp.compare_self]
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := kFold_inv l (b :: st) _ hK'
      refine ⟨i1, fun x hx => i2 x (mono x hx), ?_, ?_,
        fun x hx => i5 x (List.mem_cons_of_mem _ hx), ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact i2 _ hbn
        · exact i3 x hx
      · intro x hx
        rcases i4 x hx with h | h
        · rw [kHas_iff, Std.TreeMap.getElem?_insert] at h
          split at h
          · next he =>
            cases h
            exact .inr (i5 _ (List.mem_cons_self ..))
          · exact .inl (kHas_iff.mpr h)
        · exact .inr h
      · intro x hx
        rcases i6 x hx with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inr (i2 _ hbn)
          · exact .inl h
        · exact .inr h

theorem kSearch_inv (succ : α → Option (List α)) : ∀ n stack (H H' : Std.TreeMap κ α),
    KInv key succ stack H → kSearch key succ n stack H = some H' →
      (∀ x, kHas key H x = true → kHas key H' x = true) ∧ Keyed key H' ∧
        StepClosed succ (kHas key H' · = true)
  | 0, _, _, _, _, h => by simp [kSearch] at h
  | _ + 1, [], H, H', ⟨hK, _, hC⟩, h => by
    simp only [kSearch, Option.some.injEq] at h
    subst h
    refine ⟨fun _ h => h, hK, fun x hx => ?_⟩
    rcases hC x hx with h | h
    · simp at h
    · exact h
  | n + 1, a :: stack, H, H', ⟨hK, hS, hC⟩, h => by
    simp only [kSearch] at h
    split at h
    · cases h
    · next next hs =>
      have eT : next.foldl (init := (stack, H)) (fun (st, sn) b =>
          let k := key b
          if sn.contains k then (st, sn) else (b :: st, sn.insert k b)) =
          next.foldl (kStep key) (stack, H) := rfl
      rw [eT] at h
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := kFold_inv hinj next stack H hK
      have inv : KInv key succ (next.foldl (kStep key) (stack, H)).1
          (next.foldl (kStep key) (stack, H)).2 := by
        refine ⟨i1, fun x hx => ?_, fun x hx => ?_⟩
        · rcases i6 x hx with h | h
          · exact i2 _ (hS x (List.mem_cons_of_mem _ h))
          · exact h
        · rcases i4 x hx with h | h
          · rcases hC x h with h | ⟨L, hL, hy⟩
            · rcases List.mem_cons.mp h with rfl | h
              · exact .inr ⟨next, hs, i3⟩
              · exact .inl (i5 x h)
            · exact .inr ⟨L, hL, fun y hy' => i2 y (hy y hy')⟩
          · exact .inl h
      obtain ⟨j1, j2, j3⟩ := kSearch_inv succ n _ _ H' inv h
      exact ⟨fun x hx => j1 x (i2 x hx), j2, j3⟩

/-- The second check of `closedFromK` passes whenever its search succeeds. -/
theorem kClosed_of_kSearch {succ : α → Option (List α)} {n : Nat} {a0 : α} {H : Std.TreeMap κ α}
    (h : kSearch key succ n [a0] ((∅ : Std.TreeMap κ α).insert (key a0) a0) = some H) :
    (kHas key H a0 && kClosed key succ H) = true := by
  have h0 : kHas key ((∅ : Std.TreeMap κ α).insert (key a0) a0) a0 = true := by
    rw [kHas_iff, Std.TreeMap.getElem?_insert]
    simp [Std.ReflCmp.compare_self]
  have inv : KInv key succ [a0] ((∅ : Std.TreeMap κ α).insert (key a0) a0) := by
    refine ⟨fun k a h => ?_, fun b hb => ?_, fun x hx => .inl ?_⟩
    · rw [Std.TreeMap.getElem?_insert] at h
      split at h
      · next he => cases h; exact Std.LawfulEqCmp.eq_of_compare he
      · simp at h
    · simp only [List.mem_singleton] at hb
      subst hb
      exact h0
    · rw [kHas_iff, Std.TreeMap.getElem?_insert] at hx
      split at hx
      · cases hx; simp
      · simp at hx
  obtain ⟨j1, j2, j3⟩ := kSearch_inv hinj succ n _ _ H inv h
  simp only [Bool.and_eq_true]
  refine ⟨j1 _ h0, ?_⟩
  unfold kClosed
  rw [List.all_eq_true]
  rintro ⟨k, x⟩ hm
  have hx : H[k]? = some x := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hm
  obtain ⟨L, hL, hy⟩ := j3 x (j2.has hx)
  simp only [hL, List.all_eq_true]
  exact hy

variable [Hashable α]

theorem SimRel.insert {t : Std.TreeMap κ α} {h : Std.HashSet α} (r : SimRel key t h) (b : α) :
    SimRel key (t.insert (key b) b) (h.insert b) := by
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
    exact hb (hinj _ _ (Std.LawfulEqCmp.eq_of_compare hc))

theorem fold_sim : ∀ (l st : List α) (t : Std.TreeMap κ α) (h : Std.HashSet α),
    SimRel key t h → (l.foldl (kStep key) (st, t)).1 = (l.foldl hStep (st, h)).1 ∧
      SimRel key (l.foldl (kStep key) (st, t)).2 (l.foldl hStep (st, h)).2
  | [], _, _, _, r => ⟨rfl, r⟩
  | b :: l, st, t, h, r => by
    simp only [List.foldl_cons]
    unfold kStep hStep
    simp only
    rw [r b]
    split
    · exact fold_sim l st t h r
    · exact fold_sim l (b :: st) _ _ (r.insert hinj b)

theorem kSearch_sim (succ : α → Option (List α)) : ∀ n stack (t : Std.TreeMap κ α)
    (h : Std.HashSet α), SimRel key t h →
      (kSearch key succ n stack t).isSome = hSearch succ n stack h
  | 0, _, _, _, _ => rfl
  | _ + 1, [], _, _, _ => rfl
  | n + 1, a :: stack, t, h, r => by
    rw [kSearch, hSearch]
    cases succ a with
    | none => rfl
    | some next =>
      have := fold_sim hinj next stack t h r
      change (kSearch key succ n (next.foldl (kStep key) (stack, t)).1
        (next.foldl (kStep key) (stack, t)).2).isSome =
        hSearch succ n (next.foldl hStep (stack, h)).1 (next.foldl hStep (stack, h)).2
      rw [this.1]
      exact kSearch_sim succ n _ _ _ this.2

/-- With an injective key, the two searches agree. -/
theorem closedFromK_eq_H (succ : α → Option (List α)) (budget : Nat) (a0 : α) :
    closedFromK key succ budget a0 = closedFromH succ budget a0 := by
  unfold closedFromK closedFromH
  have hr : SimRel key ((∅ : Std.TreeMap κ α).insert (key a0) a0)
      ((∅ : Std.HashSet α).insert a0) := by
    have : SimRel key (∅ : Std.TreeMap κ α) (∅ : Std.HashSet α) := fun a => by simp
    exact this.insert hinj _
  rw [← kSearch_sim hinj succ budget _ _ _ hr]
  split
  · next h => rw [h]; rfl
  · next H h => rw [h, kClosed_of_kSearch hinj h]; rfl

end Tree

end Chaitin.U2
