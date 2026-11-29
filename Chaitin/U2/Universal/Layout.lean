import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Chaitin.U2.Universal.CodeAt

/-!
# Laying out U2 programs

U2 jumps to the label held in a register, so code refers to labels as constants. A `Piece` is
code that depends on the labels `A i` of the pieces and on its own label `p`, and whose length
depends on neither (`LenOK`). `layout N fs` is the program with `N` registers: the prologue
`&a,0…`, then the pieces one after another, then the only `%`, which counts as piece
`fs.length`. `codeAt_layout` (the layout lemma) says where each piece ends up, and
`layout_WF` that the program is well formed when every piece is.
-/

namespace Chaitin.U2.Universal

open Chaitin.U2

/-- Code placed at label `p`, where `A i` is the label of piece `i`. -/
abbrev Piece := (Nat → Nat) → Nat → List Instr

/-- The length of a piece, which does not depend on the labels (`LenOK`). -/
def plen (f : Piece) : Nat := (f (fun _ => 0) 0).length

/-- The length of every piece is independent of the labels. -/
def LenOK (fs : List Piece) : Prop := ∀ f ∈ fs, ∀ A p, (f A p).length = plen f

theorem LenOK.append {fs gs : List Piece} (hf : LenOK fs) (hg : LenOK gs) : LenOK (fs ++ gs) :=
  fun f h => (List.mem_append.1 h).elim (hf f) (hg f)

/-- The label of piece `i` when the pieces start at `base`. -/
def addrs (base : Nat) (fs : List Piece) (i : Nat) : Nat := base + ((fs.take i).map plen).sum

/-- The pieces `fs` placed one after another from label `p`, where `A i` is the label of piece
`i`. -/
def place (A : Nat → Nat) : Nat → List Piece → List Instr
  | _, [] => []
  | p, f :: fs => f A p ++ place A (p + plen f) fs

/-- The program with `N` registers and pieces `fs`, then `%`. -/
def layout (N : Nat) (fs : List Piece) : Program :=
  ⟨(prologue N ++ place (addrs N fs) N fs ++ [Instr.halt]).toArray, N⟩

theorem length_place (A : Nat → Nat) {fs : List Piece} (hl : LenOK fs) :
    ∀ p, (place A p fs).length = (fs.map plen).sum := by
  induction fs with
  | nil => intro p; rfl
  | cons f fs ih =>
    intro p
    simp only [place, List.length_append, hl f (by simp), List.map_cons, List.sum_cons,
      ih (fun g hg => hl g (by simp [hg])) (p + plen f)]

theorem place_getElem (A : Nat → Nat) {fs : List Piece} (hl : LenOK fs) :
    ∀ (p i : Nat) (hi : i < fs.length) (j : Nat), j < plen fs[i] →
      (place A p fs)[((fs.take i).map plen).sum + j]? =
        (fs[i] A (p + ((fs.take i).map plen).sum))[j]? := by
  induction fs with
  | nil => intro p i hi; simp at hi
  | cons f fs ih =>
    intro p i hi j hj
    have hl' : LenOK fs := fun g hg => hl g (by simp [hg])
    cases i with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, place,
        List.getElem_cons_zero, Nat.add_zero] at hj ⊢
      rw [List.getElem?_append_left (by rw [hl f (by simp)]; exact hj)]
    | succ i =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, place,
        List.getElem_cons_succ] at hj ⊢
      rw [List.getElem?_append_right (by rw [hl f (by simp)]; omega), hl f (by simp),
        show plen f + ((fs.take i).map plen).sum + j - plen f =
          ((fs.take i).map plen).sum + j by omega,
        ih hl' (p + plen f) i (by simpa using hi) j hj, Nat.add_assoc]

theorem length_layout (N : Nat) {fs : List Piece} (hl : LenOK fs) :
    (layout N fs).body.size = addrs N fs fs.length + 1 := by
  simp only [layout, prologue, List.size_toArray, List.length_append, List.length_map,
    List.length_range, length_place _ hl, List.length_singleton, addrs, List.take_length]

/-- The layout lemma: piece `i` sits at its label. -/
theorem codeAt_layout (N : Nat) {fs : List Piece} (hl : LenOK fs) (i : Nat) (hi : i < fs.length) :
    CodeAt (layout N fs) (addrs N fs i) (fs[i] (addrs N fs) (addrs N fs i)) := by
  intro j hj
  have hj' : j < plen fs[i] := by rw [← hl _ (List.getElem_mem hi)]; exact hj
  have hlt : ((fs.take i).map plen).sum + j < (place (addrs N fs) N fs).length := by
    rw [length_place _ hl]
    have h1 := List.sum_take_succ (fs.map plen) i (by simpa using hi)
    have h2 := ((fs.map plen).take_sublist (i + 1)).sum_le_sum fun _ _ => Nat.zero_le _
    simp only [← List.map_take, List.getElem_map] at h1 h2
    omega
  change (prologue N ++ place (addrs N fs) N fs ++ [Instr.halt]).toArray[addrs N fs i + j]? = _
  rw [List.getElem?_toArray, List.append_assoc,
    List.getElem?_append_right (by simp [prologue, addrs]; omega),
    show addrs N fs i + j - (prologue N).length = ((fs.take i).map plen).sum + j by
      simp [prologue, addrs]; omega,
    List.getElem?_append_left hlt, place_getElem _ hl N i hi j hj']
  exact List.getElem?_eq_getElem hj

/-- The final `%` is piece `fs.length`. -/
theorem layout_halt (N : Nat) {fs : List Piece} (hl : LenOK fs) :
    (layout N fs).body[addrs N fs fs.length]? = some .halt := by
  change (prologue N ++ place (addrs N fs) N fs ++ [Instr.halt]).toArray[_]? = _
  rw [List.getElem?_toArray, List.getElem?_append_right (by simp [prologue, length_place _ hl,
    addrs])]
  simp [prologue, length_place _ hl, addrs]

theorem addrs_le (N : Nat) (fs : List Piece) (i : Nat) :
    addrs N fs i ≤ addrs N fs fs.length := by
  unfold addrs
  rw [List.take_length]
  have := ((fs.map plen).take_sublist i).sum_le_sum fun _ _ => Nat.zero_le _
  rw [← List.map_take] at this
  omega

/-- Piece `i + 1` starts where piece `i` ends. -/
theorem addrs_succ (N : Nat) (fs : List Piece) (i : Nat) (hi : i < fs.length) :
    addrs N fs (i + 1) = addrs N fs i + plen fs[i] := by
  have h := List.sum_take_succ (fs.map plen) i (by simpa using hi)
  simp only [← List.map_take, List.getElem_map] at h
  simp only [addrs, h, Nat.add_assoc]

/-- Every piece label, and the label of the final `%`, is a label of the program. -/
theorem addrs_lt (N : Nat) {fs : List Piece} (hl : LenOK fs) (i : Nat) :
    addrs N fs i < (layout N fs).body.size := by
  rw [length_layout N hl]; have := addrs_le N fs i; omega

/-- A laid-out program is well formed when its pieces use registers below `N` and have no
`%`. -/
theorem layout_WF (N : Nat) {fs : List Piece}
    (hok : ∀ f ∈ fs, ∀ A p, ∀ i ∈ f A p, i.ok N = true) : (layout N fs).WF = true := by
  have hmem : ∀ gs : List Piece, (∀ f ∈ gs, ∀ A p, ∀ i ∈ f A p, i.ok N = true) →
      ∀ A p, ∀ i ∈ place A p gs, i.ok N = true := by
    intro gs
    induction gs with
    | nil => intro _ A p i hi; simp [place] at hi
    | cons f gs ih =>
      intro h A p i hi
      simp only [place, List.mem_append] at hi
      rcases hi with hi | hi
      · exact h f (by simp) A p i hi
      · exact ih (fun g hg => h g (by simp [hg])) A _ i hi
  have hbody : (layout N fs).body.toList = prologue N ++ (place (addrs N fs) N fs ++ [.halt]) := by
    simp [layout]
  have hn : (layout N fs).nregs = N := rfl
  have hlen : (prologue N).length = N := by simp [prologue]
  simp only [Program.WF, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, hbody, hn]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]; simp
  · rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append, List.dropLast_concat]
    exact hmem fs hok _ _

/-- The prologue: from the start, U2 reaches the first piece with every register `0`. -/
theorem layout_start (N : Nat) (fs : List Piece) (d : List Bool) :
    ∃ c, Reach (layout N fs) ((layout N fs).start d) c ∧ c.pc = N ∧ c.input = d ∧
      c.regs.size = N ∧ ∀ r, c.get r = 0 := by
  have hpro : ∀ k, k < N → (layout N fs).body[k]? = some (.set k (.const 0)) := by
    intro k hk
    change (prologue N ++ place (addrs N fs) N fs ++ [Instr.halt]).toArray[k]? = _
    rw [List.getElem?_toArray, List.append_assoc,
      List.getElem?_append_left (by simpa [prologue] using hk)]
    simp [prologue, hk]
  have key : ∀ k, k ≤ N → ∃ c, Reach (layout N fs) ((layout N fs).start d) c ∧ c.pc = k ∧
      c.input = d ∧ c.regs.size = N ∧ ∀ r, c.get r = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨_, Reach.refl _ _, rfl, rfl, by simp [Program.start, layout], fun r => ?_⟩
      simp only [Program.start, Config.get, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split <;> rfl
    | succ k ih =>
      intro hk
      obtain ⟨c, r1, p1, i1, z1, g1⟩ := ih (by omega)
      have hs : U2.step (layout N fs) c = .next (c.put k 0).adv := by
        simp [U2.step, p1, hpro k (by omega), exec]
      refine ⟨_, r1.trans (Reach.step hs (Reach.refl _ _)), by simp [p1], by simp [i1],
        by simp [z1], fun r => ?_⟩
      by_cases e : r = k
      · subst e; rw [Config.get_adv, Config.get_put_self (by omega)]
      · rw [Config.get_adv, Config.get_put_ne (Ne.symm e), g1]
  exact key N (Nat.le_refl N)

end Chaitin.U2.Universal
