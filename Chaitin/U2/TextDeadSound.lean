import Chaitin.U2.DeadSound
import Chaitin.U2.FeedFacts
import Chaitin.U2.Omega
import Chaitin.U2.TextDead

/-!
# Soundness of the dead check on unfinished text

* `done_prefix_body`: the finished instructions of a text prefix start the body of every
  program that completes it, and its register count is at most the program's.
* `tsucc_dsucc`: on such a program, `tsucc` on the finished body is `dsucc` on the program, for
  the abstract configuration padded with `exact 0` registers (`DConf.pad`); so `dsucc_sound`
  covers it.
* `textDead_sound`: if `textDead T budget s` holds, no word whose parse passes through `s`
  halts, and `tailOf_textDead`: the mass below it is 0.
* `textCheck_sound`: the check of the combined explorer is sound (`TextCheck.Sound`).
-/

open scoped ENNReal

namespace Chaitin.U2

/-! ## The finished code starts the program -/

/-- **The finished code is a prefix of the program.** If a word extending `p` is a program `P`,
the finished instructions at `p` start `P`'s body, and `P` has at least as many registers. -/
theorem done_prefix_body {p : Word} {x : BState} (hp : parse p = some x) {u : Word}
    {P : Program} {d : List Bool} (hd : decode (p ++ u) = some (P, d)) :
    x.ps.done.reverse <+: P.body.toList ∧ x.ps.nregs ≤ P.nregs := by
  unfold decode at hd
  rw [parse_append, hp, Option.bind_some] at hd
  cases hy : u.foldlM BState.feedBit x with
  | none => simp [hy] at hd
  | some y =>
    rw [hy, Option.bind_some] at hd
    obtain ⟨⟨l, hl⟩, hn⟩ := foldlM_feedBit_ext u x y hy
    unfold PState.finish at hd
    split at hd
    · cases hd
      refine ⟨?_, hn⟩
      rw [List.toList_toArray, hl, List.reverse_append]
      exact List.prefix_append _ _
    · cases hd

/-! ## Padding abstract configurations -/

/-- `a` with `exact 0` registers appended up to `N`. -/
def DConf.pad (N : Nat) (a : DConf) : DConf :=
  ⟨a.pc, a.regs ++ Array.replicate (N - a.regs.size) (.exact 0)⟩

theorem DConf.pad_get (N : Nat) (a : DConf) (r : Nat) : (a.pad N).get r = a.get r := by
  simp only [DConf.get, DConf.pad, Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split
  · rfl
  · next h =>
    simp only [Array.getElem?_replicate]
    rw [Array.getElem?_eq_none (by omega)]
    split <;> rfl

theorem DConf.put_size (a : DConf) (r : Nat) (v : DVal) : (a.put r v).regs.size = a.regs.size := by
  simp [DConf.put]

theorem DConf.pad_put {N : Nat} {a : DConf} {r : Nat} (h : r < a.regs.size) (v : DVal) :
    (a.pad N).put r v = (a.put r v).pad N := by
  simp only [DConf.put, DConf.pad, Array.size_setIfInBounds, Array.setIfInBounds_append_left h]

theorem DConf.pad_val (N : Nat) (a : DConf) (x : Arg) : (a.pad N).val x = a.val x := by
  cases x <;> simp [DConf.val, DConf.pad_get]

theorem DConf.pad_adv (N : Nat) (a : DConf) : (a.pad N).adv = a.adv.pad N := rfl

theorem DConf.pad_pc (N : Nat) (a : DConf) : (a.pad N).pc = a.pc := rfl

theorem DConf.pad_setPc (N : Nat) (a : DConf) (l : Nat) :
    { a.pad N with pc := l } = DConf.pad N { a with pc := l } := rfl

theorem DConf.tjumps_jumps {a : DConf} {size size' : Nat} {v : DVal} {L : List DConf}
    (h : a.tjumps size v = some L) (hs : size ≤ size') (N : Nat) :
    (a.pad N).jumps size' v = L.map (DConf.pad N) := by
  cases v with
  | exact l =>
    simp only [DConf.tjumps] at h
    split at h
    · cases h
      simp [DConf.jumps, show l < size' by omega, DConf.pad_setPc]
    · cases h
  | ge l => simp [DConf.tjumps] at h

/-! ## `tsucc` is `dsucc` on every completion -/

theorem prefix_getElem? {B : Array Instr} {P : Program} (hB : B.toList <+: P.body.toList)
    {i : Nat} {x : Instr} (h : B[i]? = some x) : P.body[i]? = some x := by
  obtain ⟨l, hl⟩ := hB
  have hi : i < B.toList.length := by
    have := (Array.getElem?_eq_some_iff.mp h).1
    simpa using this
  rw [← Array.getElem?_toList, ← hl, List.getElem?_append_left hi, Array.getElem?_toList, h]

/-- `istep` commutes with padding, for jump functions that do, on instructions whose registers
are all below `a.regs.size`. -/
theorem DConf.istep_pad {T N : Nat} {J J' : DConf → DVal → Option (List DConf)}
    (hJ : ∀ b v L, J b v = some L → J' (b.pad N) v = some (L.map (DConf.pad N)))
    {a : DConf} {i : Instr} (hi : i.regsBelow a.regs.size = true) {L : List DConf}
    (h : a.istep T J i = some L) : (a.pad N).istep T J' i = some (L.map (DConf.pad N)) := by
  cases i with
  | halt => simp [DConf.istep] at h
  | read r =>
    simp only [Instr.regsBelow, decide_eq_true_eq] at hi
    simp only [DConf.istep, Option.some.injEq] at h ⊢
    simp [← h, DConf.pad_put hi, DConf.pad_adv]
  | set r x =>
    simp only [Instr.regsBelow, Bool.and_eq_true, decide_eq_true_eq] at hi
    simp only [DConf.istep, Option.some.injEq] at h ⊢
    simp [← h, DConf.pad_put hi.1, DConf.pad_adv, DConf.pad_val]
  | add r x =>
    simp only [Instr.regsBelow, Bool.and_eq_true, decide_eq_true_eq] at hi
    simp only [DConf.istep, Option.some.injEq] at h ⊢
    simp [← h, DConf.pad_put hi.1, DConf.pad_adv, DConf.pad_val, DConf.pad_get]
  | eq r x t =>
    simp only [Instr.regsBelow, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨⟨hr, hx⟩, -⟩ := hi
    have hput : ∀ v, (a.pad N).put r v = (a.put r v).pad N := fun v => DConf.pad_put hr v
    simp only [DConf.istep, DConf.pad_get, DConf.pad_val] at h ⊢
    obtain ⟨L0, hL0, rfl⟩ := Option.map_eq_some_iff.mp h
    cases x with
    | const k =>
      simp only [hput, DConf.pad_get] at hL0 ⊢
      split at hL0
      · next hc => simp only [hc, ↓reduceIte, hJ _ _ _ hL0]; split <;> simp [DConf.pad_adv]
      · next hc =>
        simp only [Option.some.injEq] at hL0
        simp only [hc, ← hL0]
        split <;> simp [DConf.pad_adv]
    | reg s =>
      have hput2 : ∀ v w, ((a.pad N).put r v).put s w = ((a.put r v).put s w).pad N := fun v w => by
        rw [hput, DConf.pad_put (by rw [DConf.put_size]; simpa [Arg.regBelow] using hx)]
      simp only [hput2, DConf.pad_get] at hL0 ⊢
      split at hL0
      · next hc => simp only [hc, ↓reduceIte, hJ _ _ _ hL0]; split <;> simp [DConf.pad_adv]
      · next hc =>
        simp only [Option.some.injEq] at hL0
        simp only [hc, ← hL0]
        split <;> simp [DConf.pad_adv]

theorem tsucc_dsucc {B : Array Instr} {P : Program} (hB : B.toList <+: P.body.toList)
    {T N : Nat} {a : DConf} {L : List DConf} (h : tsucc B T a = some L) :
    dsucc P T (a.pad N) = some (L.map (DConf.pad N)) := by
  have hsize : B.size ≤ P.body.size := by simpa using hB.length_le
  unfold tsucc at h
  cases hb : B[a.pc]? with
  | none => simp [hb] at h
  | some i =>
    simp only [hb] at h
    split at h
    · next hreg =>
      unfold dsucc
      rw [DConf.pad_pc, prefix_getElem? hB hb]
      exact DConf.istep_pad (fun b v L hj => by rw [DConf.tjumps_jumps hj hsize N]) hreg h
    · cases h

/-! ## The check -/

/-- No program whose body starts with `B` and that has at least `n` registers halts, on any
data, if `textDeadBody B n T budget` holds. -/
theorem textDeadBody_sound {B : Array Instr} {n T budget : Nat}
    (h : textDeadBody B n T budget = true) {P : Program} (hB : B.toList <+: P.body.toList)
    (hn : n ≤ P.nregs) (d : List Bool) (m : Nat) : run P m (P.start d) ≠ .halt := by
  refine closedFrom_never_halts (R := fun a c => (a.pad P.nregs).Rel c) ?_ h ?_ m
  · intro a L c hL hac
    obtain ⟨h1, h2⟩ := dsucc_sound hac (tsucc_dsucc hB hL)
    refine ⟨h1, fun c' hc' => ?_⟩
    obtain ⟨a', ha', hr⟩ := h2 c' hc'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha'
    exact ⟨b, hb, hr⟩
  · refine ⟨rfl, by simp [DConf.pad, textStart, Program.start]; omega, fun r => ?_⟩
    rw [DConf.pad_get]
    simp only [DConf.get, textStart, Config.get, Program.start, Array.getD_eq_getD_getElem?,
      Array.getElem?_replicate]
    split <;> split <;> rfl

/-- **Dead unfinished text.** If `textDead T budget s` holds, no word whose parse passes through
`s` halts. -/
theorem textDead_sound {T budget : Nat} {s : PState} (h : textDead T budget s = true)
    {p : Word} {x : BState} (hp : parse p = some x) (hs : x.ps = s) (u : Word) :
    ¬ Halts (p ++ u) := by
  rintro ⟨P, d, hd, m, hm⟩
  obtain ⟨hpre, hn⟩ := done_prefix_body hp hd
  rw [hs] at hpre hn
  simp only [textDead, Bool.and_eq_true] at h
  exact textDeadBody_sound h.2 (by simpa using hpre) hn d m hm

theorem tailOf_textDead {T budget : Nat} {s : PState} (h : textDead T budget s = true)
    {p : Word} {x : BState} (hp : parse p = some x) (hs : x.ps = s) : tailOf Halts p = 0 :=
  tailOf_of_dead (textDead_sound h hp hs)

/-! ## Text checks -/

/-- `chk` accepts only parser states of text prefixes below which no word halts. -/
def TextCheck.Sound (chk : TextCheck) : Prop :=
  ∀ p s, parse p = some ⟨s, 0, 0⟩ → chk s = true → ∀ u, ¬ Halts (p ++ u)

theorem textCheckWith_sound (T budget : Nat) : (textCheckWith T budget).Sound := by
  intro p s hp h u
  simp only [textCheckWith, Bool.and_eq_true] at h
  exact textDead_sound h.2 hp rfl u

theorem textCheck_sound : textCheck.Sound := textCheckWith_sound textCap textBudget

end Chaitin.U2
