import Mathlib.Computability.StateTransition
import Chaitin.Universal.Render

/-!
# An assembler with symbolic labels

A program is a list of fragments. An instruction's label is either `.ext i`, the start of
fragment `i`, or `.loc n`, offset `n` within the instruction's own fragment. `assemble` lays
the fragments out one after another and resolves the labels; `codeAt_assemble` (the layout
lemma) says where each fragment ends up. `f ++ₗ g` joins two fragments, moving `g`'s local
labels, and `CodeAt.app_left`/`CodeAt.app_right` split a joined fragment again. These are the
only facts about label arithmetic that the compiler proofs use.

`Asm.program N fs` appends a final fragment `[halt]` (fragment `fs.length`), and declares `N`
registers, all starting at 0. `ustep` turns `step` into a state-transition function, which
connects runs of `U` to Mathlib's `StateTransition.eval`.
-/

namespace Chaitin.Asm

open Chaitin

inductive Lbl where
  /-- The start of fragment `i`. -/
  | ext (i : Nat)
  /-- Offset `n` within the current fragment. -/
  | loc (n : Nat)
  deriving DecidableEq, Repr

/-- `Instr` with symbolic labels. -/
inductive AInstr where
  | goto (l : Lbl)
  | jump (r : Nat) (l : Lbl)
  | goback (r : Nat)
  | eq (r : Nat) (x : Operand) (l : Lbl)
  | neq (r : Nat) (x : Operand) (l : Lbl)
  | right (r : Nat)
  | left (r : Nat) (x : Operand)
  | set (r : Nat) (x : Operand)
  | read (r : Nat)
  | dump
  | halt
  deriving DecidableEq, Repr

abbrev Frag := List AInstr

def Lbl.resolve (A : Nat → Nat) (base : Nat) : Lbl → Nat
  | .ext i => A i
  | .loc n => base + n

def Lbl.shift (m : Nat) : Lbl → Lbl
  | .ext i => .ext i
  | .loc n => .loc (m + n)

def AInstr.mapLbl (g : Lbl → Lbl) : AInstr → AInstr
  | .goto l => .goto (g l)
  | .jump r l => .jump r (g l)
  | .goback r => .goback r
  | .eq r x l => .eq r x (g l)
  | .neq r x l => .neq r x (g l)
  | .right r => .right r
  | .left r x => .left r x
  | .set r x => .set r x
  | .read r => .read r
  | .dump => .dump
  | .halt => .halt

/-- The instruction with its labels resolved: `A i` is the address of fragment `i`, and `base`
the address of this instruction's fragment. -/
def AInstr.resolve (A : Nat → Nat) (base : Nat) : AInstr → Instr
  | .goto l => .goto (l.resolve A base)
  | .jump r l => .jump r (l.resolve A base)
  | .goback r => .goback r
  | .eq r x l => .eq r x (l.resolve A base)
  | .neq r x l => .neq r x (l.resolve A base)
  | .right r => .right r
  | .left r x => .left r x
  | .set r x => .set r x
  | .read r => .read r
  | .dump => .dump
  | .halt => .halt

def AInstr.shift (m : Nat) : AInstr → AInstr := AInstr.mapLbl (Lbl.shift m)

theorem AInstr.resolve_shift (A : Nat → Nat) (p m : Nat) (i : AInstr) :
    (i.shift m).resolve A p = i.resolve A (p + m) := by
  have hl : ∀ l : Lbl, (l.shift m).resolve A p = l.resolve A (p + m) := by
    intro l; cases l <;> simp [Lbl.shift, Lbl.resolve, Nat.add_assoc]
  cases i <;> simp [AInstr.shift, AInstr.mapLbl, AInstr.resolve, hl]

/-- `f` then `g`, with `g`'s local labels moved past `f`. -/
def Frag.app (f g : Frag) : Frag := f ++ g.map (AInstr.shift f.length)

infixl:65 " ++ₗ " => Frag.app

@[simp] theorem Frag.length_app (f g : Frag) : (f ++ₗ g).length = f.length + g.length := by
  simp [Frag.app]

/-! ## Layout -/

/-- Fragment `f` sits at address `p` of `body`, with fragment addresses `A`. -/
def CodeAt (body : List Instr) (A : Nat → Nat) (p : Nat) (f : Frag) : Prop :=
  ∀ j (h : j < f.length), body[p + j]? = some (f[j].resolve A p)

theorem CodeAt.app_left {body : List Instr} {A : Nat → Nat} {p : Nat} {f g : Frag}
    (h : CodeAt body A p (f ++ₗ g)) : CodeAt body A p f := by
  intro j hj
  have := h j (by simp; omega)
  simpa [Frag.app, List.getElem_append_left hj] using this

theorem CodeAt.app_right {body : List Instr} {A : Nat → Nat} {p : Nat} {f g : Frag}
    (h : CodeAt body A p (f ++ₗ g)) : CodeAt body A (p + f.length) g := by
  intro j hj
  have := h (f.length + j) (by simp; omega)
  rw [← Nat.add_assoc] at this
  simpa [Frag.app, List.getElem_append_right, AInstr.resolve_shift] using this

theorem CodeAt.cons {body : List Instr} {A : Nat → Nat} {p : Nat} {i : AInstr} {f : Frag}
    (h : CodeAt body A p (i :: f)) : body[p]? = some (i.resolve A p) :=
  h 0 (by simp)

/-- Offsets of the fragments, relative to the first. -/
def offset (fs : List Frag) (i : Nat) : Nat := ((fs.take i).map List.length).sum

def assembleAux (A : Nat → Nat) : Nat → List Frag → List Instr
  | _, [] => []
  | b, f :: fs => f.map (AInstr.resolve A b) ++ assembleAux A (b + f.length) fs

def assemble (fs : List Frag) : List Instr := assembleAux (offset fs) 0 fs

theorem length_assembleAux (A : Nat → Nat) (b : Nat) (fs : List Frag) :
    (assembleAux A b fs).length = (fs.map List.length).sum := by
  induction fs generalizing b with
  | nil => rfl
  | cons f fs ih => simp [assembleAux, ih]

theorem assembleAux_getElem (A : Nat → Nat) (fs : List Frag) :
    ∀ (b i : Nat) (hi : i < fs.length) (j : Nat) (hj : j < fs[i].length),
      (assembleAux A b fs)[offset fs i + j]? = some (fs[i][j].resolve A (b + offset fs i)) := by
  induction fs with
  | nil => intro b i hi; simp at hi
  | cons f fs ih =>
    intro b i hi j hj
    cases i with
    | zero =>
      simp only [offset, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
        Nat.add_zero, assembleAux] at hj ⊢
      have hj' : j < f.length := by simpa using hj
      rw [List.getElem?_append_left (by simpa using hj)]
      simp [List.getElem?_eq_getElem hj']
    | succ k =>
      have hk : k < fs.length := by simpa using hi
      have hoff : offset (f :: fs) (k + 1) = f.length + offset fs k := by
        simp [offset]
      simp only [hoff, assembleAux]
      rw [Nat.add_assoc, List.getElem?_append_right (by simp)]
      simp only [List.length_map, Nat.add_sub_cancel_left]
      rw [ih (b + f.length) k hk j (by simpa using hj)]
      simp [Nat.add_assoc]

/-- The layout lemma: fragment `i` of `assemble fs` sits at `offset fs i`. -/
theorem codeAt_assemble (fs : List Frag) (i : Nat) (hi : i < fs.length) :
    CodeAt (assemble fs) (offset fs) (offset fs i) fs[i] := by
  intro j hj
  simpa [assemble] using assembleAux_getElem (offset fs) fs 0 i hi j hj

theorem length_assemble (fs : List Frag) : (assemble fs).length = (fs.map List.length).sum :=
  length_assembleAux _ _ _

/-! ## Programs -/

/-- The program with fragments `fs` and a final fragment `[halt]` (fragment `fs.length`), and
`N` registers. -/
def program (N : Nat) (fs : List Frag) : Program :=
  ⟨Array.replicate N 0, (assemble (fs ++ [[.halt]])).toArray⟩

/-- Fragment addresses in `program N fs`. -/
def addr (fs : List Frag) : Nat → Nat := offset (fs ++ [[.halt]])

theorem codeAt_program (N : Nat) (fs : List Frag) (i : Nat) (hi : i < fs.length) :
    CodeAt (program N fs).body.toList (addr fs) (addr fs i) fs[i] := by
  have := codeAt_assemble (fs ++ [[.halt]]) i (by simp; omega)
  simpa [program, addr, List.getElem_append_left hi] using this

theorem program_halt (N : Nat) (fs : List Frag) :
    (program N fs).body[addr fs fs.length]? = some .halt := by
  have := codeAt_assemble (fs ++ [[.halt]]) fs.length (by simp)
  simpa [program, addr, AInstr.resolve] using this 0 (by simp)

/-- One step at an instruction of a fragment. -/
theorem step_codeAt {P : Program} {A : Nat → Nat} {p : Nat} {f : Frag}
    (h : CodeAt P.body.toList A p f) {j : Nat} (hj : j < f.length) (c : Config)
    (hc : c.pc = p + j) : step P c = exec P (f[j].resolve A p) c := by
  have := h j hj
  rw [Array.getElem?_toList] at this
  simp [step, hc, this]

/-! ## Runs -/

/-- `c` reaches `c'` in some number of steps. -/
def Reach (P : Program) (c c' : Config) : Prop := ∃ n, run P n c = .next c'

theorem Reach.refl (P : Program) (c : Config) : Reach P c c := ⟨0, rfl⟩

theorem Reach.trans {P : Program} {a b c : Config} (h1 : Reach P a b) (h2 : Reach P b c) :
    Reach P a c := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, by rw [run_add, hn]; exact hm⟩

theorem Reach.step {P : Program} {a b c : Config} (h1 : Chaitin.step P a = .next b)
    (h2 : Reach P b c) : Reach P a c := by
  obtain ⟨m, hm⟩ := h2
  exact ⟨m + 1, by simp [run, h1, hm]⟩

/-- `c` reaches `c'` in at least one step. -/
def Reach1 (P : Program) (c c' : Config) : Prop := ∃ n, run P (n + 1) c = .next c'

theorem Reach1.step {P : Program} {a b c : Config} (h1 : Chaitin.step P a = .next b)
    (h2 : Reach P b c) : Reach1 P a c := by
  obtain ⟨m, hm⟩ := h2
  exact ⟨m, by simp [run, h1, hm]⟩

theorem Reach1.trans {P : Program} {a b c : Config} (h1 : Reach1 P a b) (h2 : Reach P b c) :
    Reach1 P a c := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, by rw [Nat.add_right_comm, run_add, hn]; exact hm⟩

theorem Reach.of_reach1 {P : Program} {a b : Config} (h : Reach1 P a b) : Reach P a b := by
  obtain ⟨n, hn⟩ := h; exact ⟨n + 1, hn⟩

theorem Reach.trans1 {P : Program} {a b c : Config} (h1 : Reach P a b) (h2 : Reach1 P b c) :
    Reach1 P a c := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, by rw [Nat.add_assoc, run_add, hn]; exact hm⟩

/-- `step` as a state-transition function: `none` on `halt`, `fatal` and `eof`. -/
def ustep (P : Program) (c : Config) : Option Config :=
  match Chaitin.step P c with
  | .next c' => some c'
  | _ => none

theorem ustep_eq_some {P : Program} {c c' : Config} :
    ustep P c = some c' ↔ Chaitin.step P c = .next c' := by
  unfold ustep
  split <;> simp_all

theorem reaches₁_of_reach1 {P : Program} {a b : Config} (h : Reach1 P a b) :
    StateTransition.Reaches₁ (ustep P) a b := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing a with
  | zero =>
    simp only [run] at hn
    cases hs : Chaitin.step P a with
    | next a' =>
      rw [hs] at hn
      cases hn
      exact Relation.TransGen.single (ustep_eq_some.mpr hs)
    | _ => rw [hs] at hn; cases hn
  | succ n ih =>
    simp only [run] at hn
    cases hs : Chaitin.step P a with
    | next a' =>
      rw [hs] at hn
      exact Relation.TransGen.head (ustep_eq_some.mpr hs) (ih hn)
    | _ => rw [hs] at hn; cases hn

theorem reach_of_reaches {P : Program} {a b : Config}
    (h : StateTransition.Reaches (ustep P) a b) : Reach P a b := by
  induction h with
  | refl => exact Reach.refl P a
  | tail _ hbc ih => exact ih.trans ⟨1, by simp [run, ustep_eq_some.mp hbc]⟩

theorem reaches_of_reach {P : Program} {a b : Config} (h : Reach P a b) :
    StateTransition.Reaches (ustep P) a b := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing a with
  | zero => cases hn; exact Relation.ReflTransGen.refl
  | succ n ih =>
    simp only [run] at hn
    cases hs : Chaitin.step P a with
    | next a' =>
      rw [hs] at hn
      exact Relation.ReflTransGen.head (ustep_eq_some.mpr hs) (ih hn)
    | _ => rw [hs] at hn; cases hn

/-- A run halts exactly when it reaches a configuration at which `step` halts. -/
theorem run_halt_iff {P : Program} {c : Config} :
    (∃ n, run P n c = .halt) ↔ ∃ c', Reach P c c' ∧ Chaitin.step P c' = .halt := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing c with
    | zero => simp [run] at hn
    | succ n ih =>
      simp only [run] at hn
      cases hs : Chaitin.step P c with
      | next c1 =>
        rw [hs] at hn
        obtain ⟨c', h1, h2⟩ := ih hn
        exact ⟨c', Reach.step hs h1, h2⟩
      | halt => exact ⟨c, Reach.refl P c, hs⟩
      | _ => rw [hs] at hn; cases hn
  · rintro ⟨c', ⟨n, hn⟩, hs⟩
    exact ⟨n + 1, by rw [run_add, hn]; simp [run, hs]⟩

/-! ## Well-formed assembled programs -/

/-- Fragment labels point at one of the `nfr + 1` fragments (the last is the final `halt`);
local labels stay inside a fragment of length `len`. -/
def Lbl.okIn (nfr len : Nat) : Lbl → Bool
  | .ext i => i ≤ nfr
  | .loc n => n < len

/-- `Instr.ok` with label bounds. -/
def AInstr.okIn (N nfr len : Nat) : AInstr → Bool
  | .goto l => l.okIn nfr len
  | .dump => true
  | .jump r l => r < N && l.okIn nfr len
  | .goback r | .right r | .read r => r < N
  | .eq r x l | .neq r x l => r < N && x.ok N && l.okIn nfr len
  | .left r x | .set r x => r < N && x.ok N
  | .halt => false

def AInstr.isSet : AInstr → Bool
  | .set _ _ => true
  | _ => false

/-- A nonempty fragment of a program with `nfr` fragments (before the final `halt`). -/
def Frag.ok (N nfr : Nat) (f : Frag) : Bool := !f.isEmpty && f.all (AInstr.okIn N nfr f.length)

/-- Every instruction of `f` is `okIn` for an enclosing fragment of length `L` that starts
where `f` starts. -/
def OkAt (N nfr : Nat) (f : Frag) (L : Nat) : Prop := ∀ x ∈ f, x.okIn N nfr L

theorem Lbl.okIn_mono {nfr L L' : Nat} {l : Lbl} (h : l.okIn nfr L) (hL : L ≤ L') :
    l.okIn nfr L' := by
  cases l <;> simp_all [Lbl.okIn]; omega

theorem AInstr.okIn_mono {N nfr L L' : Nat} {x : AInstr} (h : x.okIn N nfr L) (hL : L ≤ L') :
    x.okIn N nfr L' := by
  cases x <;> simp_all [AInstr.okIn, Lbl.okIn_mono _ hL]

theorem AInstr.okIn_shift {N nfr L m : Nat} {x : AInstr} (h : x.okIn N nfr L) :
    (x.shift m).okIn N nfr (m + L) := by
  have hl : ∀ l : Lbl, l.okIn nfr L → (l.shift m).okIn nfr (m + L) := by
    intro l hl; cases l <;> simp_all [Lbl.okIn, Lbl.shift]
  cases x <;> simp_all [AInstr.okIn, AInstr.shift, AInstr.mapLbl]

theorem OkAt.mono {N nfr L L' : Nat} {f : Frag} (h : OkAt N nfr f L) (hL : L ≤ L') :
    OkAt N nfr f L' := fun x hx => AInstr.okIn_mono (h x hx) hL

theorem OkAt.app {N nfr L L' : Nat} {f g : Frag} (hf : OkAt N nfr f L) (hg : OkAt N nfr g L')
    (hL : f.length + L' ≤ L) : OkAt N nfr (f ++ₗ g) L := by
  intro x hx
  simp only [Frag.app, List.mem_append, List.mem_map] at hx
  rcases hx with hx | ⟨y, hy, rfl⟩
  · exact hf x hx
  · exact AInstr.okIn_mono (AInstr.okIn_shift (hg y hy)) hL

theorem OkAt.singleton {N nfr L : Nat} {x : AInstr} (h : x.okIn N nfr L) :
    OkAt N nfr [x] L := by
  intro y hy; simp at hy; subst hy; exact h

theorem Frag.ok_iff {N nfr : Nat} {f : Frag} : f.ok N nfr ↔ f ≠ [] ∧ OkAt N nfr f f.length := by
  simp [Frag.ok, OkAt]

theorem AInstr.ok_resolve {N nfr len : Nat} {i : AInstr} (h : i.okIn N nfr len) (A : Nat → Nat)
    (b : Nat) : (i.resolve A b).ok N := by
  cases i <;> simp_all [AInstr.okIn, AInstr.resolve, Instr.ok]

theorem AInstr.isSet_resolve (i : AInstr) (A : Nat → Nat) (b : Nat) :
    Chaitin.isSet (i.resolve A b) = i.isSet := by
  cases i <;> rfl

theorem AInstr.labelsOk_resolve {N nfr len : Nat} {i : AInstr} (h : i.okIn N nfr len)
    (A : Nat → Nat) (b L : Nat) (hA : ∀ k ≤ nfr, A k < L) (hb : b + len ≤ L) :
    (i.resolve A b).labelsOk L := by
  have hl : ∀ l : Lbl, l.okIn nfr len → l.resolve A b < L := by
    intro l hl
    cases l with
    | ext k => exact hA k (by simpa [Lbl.okIn] using hl)
    | loc n => simp [Lbl.okIn] at hl; simp [Lbl.resolve]; omega
  cases i <;> simp_all [AInstr.okIn, AInstr.resolve, Instr.labelsOk]

theorem mem_assembleAux {A : Nat → Nat} {x : Instr} :
    ∀ {b : Nat} {fs : List Frag}, x ∈ assembleAux A b fs →
      ∃ k, ∃ hk : k < fs.length, ∃ i ∈ fs[k], x = i.resolve A (b + offset fs k)
  | _, [], h => by simp [assembleAux] at h
  | b, f :: fs, h => by
    simp only [assembleAux, List.mem_append, List.mem_map] at h
    rcases h with ⟨i, hi, rfl⟩ | h
    · exact ⟨0, by simp, i, by simpa using hi, by simp [offset]⟩
    · obtain ⟨k, hk, i, hi, rfl⟩ := mem_assembleAux h
      exact ⟨k + 1, by simpa using hk, i, by simpa using hi, by simp [offset, Nat.add_assoc]⟩

theorem offset_add_length_le (fs : List Frag) (k : Nat) (hk : k < fs.length) :
    offset fs k + fs[k].length ≤ (fs.map List.length).sum := by
  induction fs generalizing k with
  | nil => simp at hk
  | cons f fs ih =>
    cases k with
    | zero => simp [offset]
    | succ k =>
      have := ih k (by simpa using hk)
      simp only [offset, List.take_succ_cons, List.map_cons, List.sum_cons,
        List.getElem_cons_succ] at this ⊢
      omega

theorem assembleAux_append (A : Nat → Nat) (b : Nat) (fs gs : List Frag) :
    assembleAux A b (fs ++ gs) =
      assembleAux A b fs ++ assembleAux A (b + (fs.map List.length).sum) gs := by
  induction fs generalizing b with
  | nil => simp [assembleAux]
  | cons f fs ih => simp [assembleAux, ih, Nat.add_assoc]

/-- An assembled program is well formed when its fragments are: so it is the program of its
own text (`decode_render`). -/
theorem program_WF {N : Nat} (hN : N ≤ 26) (fs : List Frag)
    (hfs : ∀ f ∈ fs, f.ok N fs.length)
    (h0 : ((fs.head?.bind List.head?).map AInstr.isSet).getD false = false) :
    (program N fs).WF = true := by
  obtain ⟨gs, hgs⟩ : ∃ gs, gs = fs ++ [[AInstr.halt]] := ⟨_, rfl⟩
  have hprog : (program N fs).body.toList = assemble gs := by simp [program, hgs]
  have hbody : (program N fs).body.toList =
      assembleAux (offset gs) 0 fs ++ [Instr.halt] := by
    rw [hprog, assemble]
    conv => lhs; rw [hgs]
    rw [assembleAux_append]
    simp [assembleAux, AInstr.resolve, hgs]
  have hsize : (program N fs).body.size = (gs.map List.length).sum := by
    rw [← Array.length_toList, hprog, length_assemble]
  have hA : ∀ k ≤ fs.length, offset gs k < (gs.map List.length).sum := by
    intro k hk
    have hk' : k < gs.length := by simp [hgs]; omega
    have h1 := offset_add_length_le gs k hk'
    have h2 : 0 < gs[k].length := by
      by_cases hkf : k < fs.length
      · have := hfs fs[k] (List.getElem_mem hkf)
        simp only [Frag.ok, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at this
        simp only [hgs, List.getElem_append_left hkf]
        exact List.length_pos_iff.mpr this.1
      · have : k = fs.length := by omega
        subst this; simp [hgs]
    omega
  have hmem : ∀ x ∈ assembleAux (offset gs) 0 fs, x.ok N ∧
      x.labelsOk (gs.map List.length).sum := by
    intro x hx
    obtain ⟨k, hk, i, hi, rfl⟩ := mem_assembleAux hx
    have hf := hfs fs[k] (List.getElem_mem hk)
    simp only [Frag.ok, Bool.and_eq_true, List.all_eq_true] at hf
    have hok := hf.2 i hi
    refine ⟨AInstr.ok_resolve hok _ _, AInstr.labelsOk_resolve hok _ _ _ hA ?_⟩
    have h1 := offset_add_length_le gs k (by simp [hgs]; omega)
    have h2 : offset gs k = offset fs k := by
      simp [offset, hgs, List.take_append_of_le_length (by omega : k ≤ fs.length)]
    simp only [hgs, List.getElem_append_left hk] at h1
    rw [← hgs] at h1
    omega
  simp only [Program.WF, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [program]
  · simpa [program] using hN
  · rw [hbody]; simp
  · rw [hbody]
    cases fs with
    | nil => simp [assembleAux, Chaitin.isSet]
    | cons f fs' =>
      have hf := hfs f (by simp)
      simp only [Frag.ok, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hf
      obtain ⟨i, is, rfl⟩ := List.exists_cons_of_ne_nil hf.1
      simp only [List.head?_cons, Option.bind_some, Option.map_some, Option.getD_some] at h0
      simp [assembleAux, AInstr.isSet_resolve, h0]
  · intro x hx
    rw [hbody, List.dropLast_concat] at hx
    simpa [program] using (hmem x hx).1
  · intro x hx
    rw [hbody, List.mem_append] at hx
    rw [hsize]
    rcases hx with hx | hx
    · exact (hmem x hx).2
    · simp at hx; subst hx; rfl

end Chaitin.Asm
