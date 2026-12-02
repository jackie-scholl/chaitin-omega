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

/-- `closedFrom` over a hash set, without the second check. Inlined, so that a module that calls
it specializes `closedFromH` at its own `succ`: under the module system a module exports the
compiled body only of a definition marked `@[inline]` or `@[specialize]`, or of a small one. -/
@[inline] def closedFromFast (succ : DConf → Option (List DConf)) (budget : Nat) (a0 : DConf) :
    Bool :=
  closedFromH succ budget a0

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
  closedFromK_eq_H (fun _ _ => DConf.key_inj) succ budget a0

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
