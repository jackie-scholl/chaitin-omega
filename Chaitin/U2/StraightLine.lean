module

public import Chaitin.U2.HaltMass
public import Chaitin.U2.LowPot

/-!
# Straight-line code halts

`hmass_straight_one`: from a configuration followed only by instructions without `=` up to a
final `%`, every run halts (mass `1`); `hmass_straight`: the program `B R %`, `R` without `=`,
halts with at least the mass of `B %`. The lower bound on open text (`Chaitin.U2.LowPotSound`)
rests on them.
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

/-- **Straight-line code halts.** From a label at or past `j`, where every instruction up to the
final `%` is without `=`, every run halts once it has read one bit per `!`: the mass is `1`. -/
theorem hmass_straight_one {P : Program} {j m : Nat} (hsize : P.body.size = m + 1)
    (hlast : P.body[m]? = some .halt)
    (hR : ∀ i, j ≤ i → ∀ ins, P.body[i]? = some ins → ins.isEq = false) :
    ∀ n (c : Config), c.pc + n = m → j ≤ c.pc → hmass P c = 1
  | 0, c, h, _ => by
    have : c.pc = m := by omega
    exact hmassOf_halt (stepOf_halts P) (this ▸ hlast)
  | n + 1, c, h, hj => by
    cases hb : P.body[c.pc]? with
    | none =>
      have : c.pc < P.body.size := by omega
      simp [Array.getElem?_eq_getElem this] at hb
    | some ins =>
      have hne := hR c.pc hj ins hb
      cases ins with
      | halt => exact hmassOf_halt (stepOf_halts P) hb
      | read r =>
        unfold hmass
        rw [hmassOf_read (stepOf_halts P) hb]
        have e : ∀ v, hmassOf (HaltsFrom P) (c.put r v).adv = 1 := fun v =>
          hmass_straight_one hsize hlast hR n _ (by simp [Config.put, Config.adv]; omega)
            (by simp [Config.put, Config.adv]; omega)
        rw [e, e, ← two_mul, mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
      | set r x | add r x =>
        unfold hmass
        rcases hmassOf_det (stepOf_halts P) hb (by simp) (by simp) with ⟨hf, -⟩ | ⟨c', hs, he⟩
        · simp [step, hb, exec] at hf
        · rw [he]
          have hpc : c'.pc = c.pc + 1 := by
            simp only [step, hb, exec, Result.next.injEq] at hs
            rw [← hs]; rfl
          exact hmass_straight_one hsize hlast hR n c' (by omega) (by omega)
      | eq r x t => simp [Instr.isEq] at hne

theorem getD_pad (a : Array Nat) (k r : Nat) :
    (a ++ Array.replicate k 0).getD r 0 = a.getD r 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split
  · rfl
  · next h =>
    simp only [Array.getElem?_replicate]
    rw [Array.getElem?_eq_none (by omega)]
    split <;> rfl

/-- `c'` is `c` with `0` registers appended up to `N`. -/
def Config.Pad (N : Nat) (c c' : Config) : Prop :=
  c'.pc = c.pc ∧ c'.regs = c.regs ++ Array.replicate (N - c.regs.size) 0

theorem Config.Pad.get {N : Nat} {c c' : Config} (h : c.Pad N c') (r : Nat) :
    c'.get r = c.get r := by
  simp only [Config.get, h.2, getD_pad]

theorem Config.Pad.val {N : Nat} {c c' : Config} (h : c.Pad N c') (x : Arg) :
    c'.val x = c.val x := by
  cases x <;> simp [Config.val, h.get]

theorem Config.Pad.put {N : Nat} {c c' : Config} (h : c.Pad N c') {r : Nat} (hr : r < c.regs.size)
    (v : Nat) : (c.put r v).adv.Pad N (c'.put r v).adv := by
  refine ⟨by simp [Config.put, Config.adv, h.1], ?_⟩
  simp [Config.put, Config.adv, h.2, Array.setIfInBounds_append_left hr]

theorem Config.Pad.input {N : Nat} {c c' : Config} (h : c.Pad N c') (x y : List Bool) :
    ({ c with input := x } : Config).Pad N { c' with input := y } := h

/-- A step of `Q` that does not read is a step of `P` on the padded configuration, where `P`
has the same instruction at that label and at least as many labels. -/
theorem step_pad {Q P : Program} {N : Nat} {ins : Instr} {c c' d : Config}
    (hQ : Q.body[c.pc]? = some ins) (hP : P.body[c.pc]? = some ins)
    (hsz : Q.body.size ≤ P.body.size) (hreg : ins.regsBelow c.regs.size = true)
    (hpad : c.Pad N c') (hd : step Q { c with input := [] } = .next d) :
    ∃ d', step P { c' with input := [] } = .next d' ∧ d.Pad N d' := by
  have hP' : P.body[({ c' with input := [] } : Config).pc]? = some ins := by
    simp [hpad.1, hP]
  simp only [step, hQ] at hd
  simp only [step, hP']
  have hg : ∀ r,
      ({ c' with input := [] } : Config).get r = ({ c with input := [] } : Config).get r :=
    fun r => (hpad.input [] []).get r
  have hv : ∀ x,
      ({ c' with input := [] } : Config).val x = ({ c with input := [] } : Config).val x :=
    fun x => (hpad.input [] []).val x
  cases ins with
  | halt => simp [exec] at hd
  | read r => simp [exec] at hd
  | set r x =>
    simp only [exec, Result.next.injEq] at hd ⊢
    subst hd
    simp only [Instr.regsBelow, Bool.and_eq_true, decide_eq_true_eq] at hreg
    exact ⟨_, rfl, by rw [hv]; exact (hpad.input [] []).put hreg.1 _⟩
  | add r x =>
    simp only [exec, Result.next.injEq] at hd ⊢
    subst hd
    simp only [Instr.regsBelow, Bool.and_eq_true, decide_eq_true_eq] at hreg
    exact ⟨_, rfl, by rw [hv, hg]; exact (hpad.input [] []).put hreg.1 _⟩
  | eq r x t =>
    simp only [exec] at hd ⊢
    rw [hg, hv, hg]
    split
    · split at hd
      · split at hd
        · next hl =>
          cases hd
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
          exact ⟨_, rfl, ⟨rfl, hpad.2⟩⟩
        · cases hd
      · contradiction
    · split at hd
      · contradiction
      · cases hd
        exact ⟨_, rfl, ⟨by simp [Config.adv, hpad.1], hpad.2⟩⟩

theorem step_regs_size {P : Program} {c d : Config} (h : step P c = .next d) :
    d.regs.size = c.regs.size := by
  unfold step at h
  split at h
  · cases h
  · next i _ =>
    cases i with
    | eq r x t =>
      simp only [exec] at h
      split_ifs at h <;> cases h <;> rfl
    | read r =>
      simp only [exec] at h
      split at h
      · cases h
      · cases h; simp [Config.put, Config.adv]
    | halt => simp only [exec] at h; split_ifs at h
    | set r x | add r x => simp only [exec] at h; cases h; simp [Config.put, Config.adv]

/-- The induction of `hmass_straight`: the runs of `Bl %` that halt within `k` steps, from a
configuration with `n` registers, weigh at most the halting mass of `P` from its padding. -/
theorem hmassN_le_straight {Bl Rl : List Instr} {n : Nat} {P : Program}
    (hgetP : ∀ i : Nat, P.body[i]? = (Bl ++ (Rl ++ [Instr.halt]))[i]?)
    (hB : ∀ i ∈ Bl, i.regsBelow n = true)
    (hone : ∀ c : Config, Bl.length ≤ c.pc → c.pc ≤ Bl.length + Rl.length → hmass P c = 1)
    (hQsz : Bl.length + 1 ≤ P.body.size) :
    ∀ k (c c' : Config), c.regs.size = n → c.Pad P.nregs c' →
      hmassN ⟨(Bl ++ [Instr.halt]).toArray, n⟩ k c ≤ hmass P c' := by
  intro k
  induction k with
  | zero => intro c c' _ _; rw [hmassN_zero]; exact bot_le
  | succ k ih =>
    intro c c' hsz hpad
    by_cases hlt : c.pc < Bl.length
    · have hQi : (Program.body ⟨(Bl ++ [Instr.halt]).toArray, n⟩)[c.pc]? = Bl[c.pc]? := by
        simp [List.getElem?_append_left hlt]
      have hPi : P.body[c.pc]? = Bl[c.pc]? := by rw [hgetP, List.getElem?_append_left hlt]
      obtain ⟨ins, hins⟩ : ∃ ins, Bl[c.pc]? = some ins :=
        ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [hins] at hQi hPi
      have hPi' : P.body[c'.pc]? = some ins := by rw [hpad.1]; exact hPi
      have hreg : ins.regsBelow c.regs.size = true := by
        rw [hsz]; exact hB ins (List.mem_of_getElem? hins)
      cases ins with
      | halt =>
        unfold hmass
        rw [hmassOf_halt (stepOf_halts P) hPi']
        exact hmassN_le_one _ k.succ c
      | read r =>
        unfold hmassN hmass
        rw [hmassOf_read (stepOf_run _ k) hQi, hmassOf_read (stepOf_halts P) hPi']
        simp only [Instr.regsBelow, decide_eq_true_eq] at hreg
        gcongr
        · exact ih _ _ (by simp [Config.put, Config.adv, hsz]) (hpad.put hreg 0)
        · exact ih _ _ (by simp [Config.put, Config.adv, hsz]) (hpad.put hreg 1)
      | eq r x t | set r x | add r x =>
        unfold hmassN
        rcases hmassOf_det (stepOf_run _ k) hQi (by simp) (by simp) with ⟨-, h0⟩ | ⟨d, hd, he⟩
        · rw [h0]; exact bot_le
        · rw [he]
          obtain ⟨d', hd', hpd⟩ := step_pad hQi hPi (by simpa using hQsz) hreg hpad hd
          rcases hmassOf_det (stepOf_halts P) hPi' (by simp) (by simp) with
            ⟨hf, -⟩ | ⟨e, he2, he3⟩
          · rw [hd'] at hf; cases hf
          · rw [hd'] at he2
            cases he2
            unfold hmass
            rw [he3]
            exact ih d d' (by rw [step_regs_size hd]; exact hsz) hpd
    · by_cases heq : c.pc = Bl.length
      · rw [hone c' (by rw [hpad.1]; omega) (by rw [hpad.1]; omega)]
        exact hmassN_le_one _ _ c
      · have hnone : (Program.body ⟨(Bl ++ [Instr.halt]).toArray, n⟩)[c.pc]? = none := by
          simp; omega
        unfold hmassN
        rw [hmassOf_none (stepOf_run _ k) hnone]
        exact bot_le

/-- **The straight-line bound on programs.** `P` runs the instructions `Bl`, then
instructions without `=` up to a final `%`. Its halting mass is at least that of `Bl %`, with
`n ≤ P.nregs` registers, when `Bl` names only registers below `n`. -/
theorem hmass_straight {Bl Rl : List Instr} {n : Nat} {P : Program}
    (hP : P.body.toList = Bl ++ Rl) (hn : n ≤ P.nregs) (hB : ∀ i ∈ Bl, i.regsBelow n = true)
    (hR : ∀ i ∈ Rl, i.isEq = false) (hlast : Rl.getLast? = some .halt) :
    hmass ⟨(Bl ++ [Instr.halt]).toArray, n⟩ (Program.start ⟨(Bl ++ [Instr.halt]).toArray, n⟩ []) ≤
      hmass P (P.start []) := by
  obtain ⟨Rl', rfl⟩ : ∃ l, Rl = l ++ [Instr.halt] := by
    rcases List.eq_nil_or_concat Rl with h | ⟨l, a, h⟩
    · subst h; simp at hlast
    · subst h
      simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton,
        Option.some_or, Option.some.injEq] at hlast
      subst hlast; exact ⟨l, by simp⟩
  have hsize : P.body.size = (Bl.length + Rl'.length) + 1 := by
    rw [← Array.length_toList, hP]; simp; omega
  have hgetP : ∀ i : Nat, P.body[i]? = (Bl ++ (Rl' ++ [Instr.halt]))[i]? := by
    intro i; rw [← Array.getElem?_toList, hP]
  have hlastP : P.body[Bl.length + Rl'.length]? = some .halt := by
    rw [hgetP, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    simp
  have hRP : ∀ i : Nat, Bl.length ≤ i → ∀ ins, P.body[i]? = some ins → ins.isEq = false := by
    intro i hi ins h
    rw [hgetP, List.getElem?_append_right hi] at h
    exact hR ins (List.mem_of_getElem? h)
  have hone : ∀ c : Config, Bl.length ≤ c.pc → c.pc ≤ Bl.length + Rl'.length → hmass P c = 1 :=
    fun c h1 h2 => hmass_straight_one hsize hlastP hRP _ c (Nat.add_sub_cancel' h2) h1
  have h := mul_hmass_le (K := 1) (c := Program.start ⟨(Bl ++ [Instr.halt]).toArray, n⟩ [])
    (y := hmass P (P.start []))
    fun k => by
      rw [one_mul]
      refine hmassN_le_straight hgetP hB hone (by omega) k _ _ (by simp [Program.start])
        ⟨rfl, ?_⟩
      simp [Program.start, Array.replicate_append_replicate, Nat.add_sub_cancel' hn]
  simpa using h

end Chaitin.U2
