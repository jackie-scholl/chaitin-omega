module

public import Chaitin.U2.Dead

/-!
# A faster `closedFrom` for compiled code

`closedFrom` is the tree-map search `closedFromK` at `DConf.key`, so that the kernel can evaluate
it. Compiled code runs `closedFromFast` instead (`closedFrom_eq_fast`, a `@[csimp]` lemma): the
hash-set search `closedFromH`, in the same order and without the second check
(`Chaitin.U2.closedFromK_eq_H`, since `DConf.key` is injective). Both `deadFrom`
(`deadFrom_eq_fast`) and the dead check on unfinished text run it.
-/

@[expose] public section

namespace Chaitin.U2

/-- A hash of the label and the codes of the values, in one loop (the derived instance calls
`DVal`'s for each value). -/
instance : Hashable DConf where
  hash a := a.regs.foldl (init := a.pc.toUInt64) fun h v =>
    mixHash h (match v with
      | .exact n => n.toUInt64 <<< 1
      | .ge n => (n.toUInt64 <<< 1) ||| 1)

/-- `hSearch` with one hash lookup per successor (`HashSet.containsThenInsert`). -/
def hSearchF {α : Type} [BEq α] [Hashable α] (succ : α → Option (List α)) :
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

/-- The room of the set of `closedFromFast` at the start: most searches stay below it. -/
def hCapacity : Nat := 64

section Hash

variable {α : Type} [BEq α] [LawfulBEq α] [Hashable α]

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

end Hash

/-- `closedFrom` over a hash set, without the second check: `hSearchF` from a set with room for
`hCapacity` configurations (`closedFromH_eq_fast`). Inlined, so that a module that calls
it specializes the search at its own `succ`: under the module system a module exports the
compiled body only of a definition marked `@[inline]` or `@[specialize]`, or of a small one. -/
@[inline] def closedFromFast (succ : DConf → Option (List DConf)) (budget : Nat) (a0 : DConf) :
    Bool :=
  hSearchF succ budget [a0] ((Std.HashSet.emptyWithCapacity hCapacity : Std.HashSet DConf).insert a0)

theorem closedFromH_eq_fast (succ : DConf → Option (List DConf)) (budget : Nat) (a0 : DConf) :
    closedFromFast succ budget a0 = closedFromH succ budget a0 :=
  hSearchF_eq succ budget [a0] _ _ fun x => by
    simp [Std.HashSet.contains_insert, Std.HashSet.contains_emptyWithCapacity]

theorem DVal.code_inj {a b : DVal} (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> simp only [DVal.code] at h <;> first | (congr 1; omega) | omega

theorem DConf.key_inj {a b : DConf} (h : a.key = b.key) : a = b := by
  obtain ⟨pa, ra⟩ := a
  obtain ⟨pb, rb⟩ := b
  simp only [DConf.key, List.cons.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [List.map_inj_right fun _ _ => DVal.code_inj, Array.toList_inj] at h2
  rw [h1, h2]

theorem closedFrom_eq_fast' (succ : DConf → Option (List DConf)) (budget : Nat) (a0 : DConf) :
    closedFrom succ budget a0 = closedFromFast succ budget a0 :=
  (closedFromK_eq_H (fun _ _ => DConf.key_inj) succ budget a0).trans
    (closedFromH_eq_fast succ budget a0).symm

/-- Compiled code runs `closedFromFast` for `closedFrom`. -/
@[csimp] theorem closedFrom_eq_fast : @closedFrom = @closedFromFast := by
  funext succ budget a0
  exact closedFrom_eq_fast' succ budget a0

/-- `deadFrom` by `closedFromFast`. -/
def deadFromFast (P : Program) (T budget pc : Nat) (regs : Array Nat) : Bool :=
  closedFromFast (dsucc P T) budget (DConf.ofConcrete T pc regs)

/-- Compiled code runs `deadFromFast` for `deadFrom`, which was compiled before
`closedFrom_eq_fast`. -/
@[csimp] theorem deadFrom_eq_fast : @deadFrom = @deadFromFast := by
  funext P T budget pc regs
  exact closedFrom_eq_fast' _ _ _

end Chaitin.U2
