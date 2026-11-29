import Chaitin.U2.Bounds

/-!
# The halting mass of a configuration

`hmass P c` is the halting mass from `(c.pc, c.regs)` over fair-coin input, and `hmassN P n c` the
mass of the runs that halt within `n` steps. At `%` it is `1`, at a read the average over the
next bit, and otherwise that of the successor (`hmassOf_halt`, `hmassOf_read`, `hmassOf_det`).
`tailOf_eq_hmass` is the bridge to the explorers: below a data prefix whose run is at `c` with all
its data read, `tail p = 2^{-|p|} · hmass P c`.
-/

open scoped ENNReal

namespace Chaitin.U2

/-! ## The halting mass -/

open Classical in
/-- The mass of the inputs `x` such that `S` holds at `c` with input `x`. -/
noncomputable def hmassOf (S : Config → Prop) (c : Config) : ℝ≥0∞ :=
  ∑' x : Word, if S { c with input := x } then weight x else 0

/-- Some run from `c` halts. -/
def HaltsFrom (P : Program) (c : Config) : Prop := ∃ n, run P n c = .halt

/-- The halting mass from `(c.pc, c.regs)`: the probability that the run halts on fair coins. -/
noncomputable def hmass (P : Program) (c : Config) : ℝ≥0∞ := hmassOf (HaltsFrom P) c

/-- The mass of the inputs on which the run from `(c.pc, c.regs)` halts within `n` steps. -/
noncomputable def hmassN (P : Program) (n : Nat) (c : Config) : ℝ≥0∞ :=
  hmassOf (fun c => run P n c = .halt) c

/-- `S'` holds where one step leads to a halt or to `S`. -/
def StepOf (P : Program) (S' S : Config → Prop) : Prop :=
  ∀ c, S' c ↔ step P c = .halt ∨ ∃ c', step P c = .next c' ∧ S c'

theorem stepOf_run (P : Program) (n : Nat) :
    StepOf P (fun c => run P (n + 1) c = .halt) (fun c => run P n c = .halt) := by
  intro c
  simp only [run]
  cases step P c <;> simp

theorem stepOf_halts (P : Program) : StepOf P (HaltsFrom P) (HaltsFrom P) := by
  intro c
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => simp [run] at hn
    | succ n =>
      simp only [run] at hn
      cases h : step P c with
      | next c' => rw [h] at hn; exact .inr ⟨c', rfl, n, hn⟩
      | halt => exact .inl rfl
      | fatal => rw [h] at hn; cases hn
      | eof => rw [h] at hn; cases hn
  · rintro (h | ⟨c', h, n, hn⟩)
    · exact ⟨1, by simp [run, h]⟩
    · exact ⟨n + 1, by simp [run, h, hn]⟩

theorem hmassOf_zero (S : Config → Prop) (c : Config) (h : ∀ x, ¬ S { c with input := x }) :
    hmassOf S c = 0 := by
  classical
  simp [hmassOf, h]

theorem hmassN_zero (P : Program) (c : Config) : hmassN P 0 c = 0 :=
  hmassOf_zero _ c fun x => by simp [run]

theorem weight_cons (b : Bool) (u : Word) : weight (b :: u) = 2⁻¹ * weight u := by
  simp [weight, pow_succ']

theorem hmassOf_halt {P : Program} {S' S : Config → Prop} (hS : StepOf P S' S) {c : Config}
    (hb : P.body[c.pc]? = some .halt) : hmassOf S' c = 1 := by
  classical
  have hs : ∀ x, S' { c with input := x } ↔ x = [] := by
    intro x
    rw [hS]
    have : step P { c with input := x } = if x = [] then .halt else .fatal := by
      simp [step, hb, exec]
    rw [this]
    split <;> simp_all
  unfold hmassOf
  rw [tsum_eq_single []]
  · simp [hs, weight]
  · intro x hx
    simp [hs, hx]

theorem hmassOf_none {P : Program} {S' S : Config → Prop} (hS : StepOf P S' S) {c : Config}
    (hb : P.body[c.pc]? = none) : hmassOf S' c = 0 :=
  hmassOf_zero _ c fun x => by rw [hS]; simp [step, hb]

theorem hmassOf_read {P : Program} {S' S : Config → Prop} (hS : StepOf P S' S) {c : Config}
    {r : Nat} (hb : P.body[c.pc]? = some (.read r)) :
    hmassOf S' c = 2⁻¹ * (hmassOf S (c.put r 0).adv + hmassOf S (c.put r 1).adv) := by
  classical
  have h0 : ¬ S' { c with input := [] } := by
    rw [hS]; simp [step, hb, exec]
  have hc : ∀ (b : Bool) u, S' { c with input := b :: u } ↔
      S { (c.put r b.toNat).adv with input := u } := by
    intro b u
    rw [hS]
    have : step P { c with input := b :: u } = .next { (c.put r b.toNat).adv with input := u } := by
      simp [step, hb, exec, Config.put, Config.adv]
    simp [this]
  unfold hmassOf
  rw [tsum_word]
  simp only [h0, ite_false, zero_add, hc, weight_cons]
  rw [mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  congr 1 <;> refine tsum_congr fun u => ?_ <;> split <;> simp_all

/-- Away from reads and `%`, the step does not touch the input. -/
theorem step_det {P : Program} {c : Config} {i : Instr} (hb : P.body[c.pc]? = some i)
    (hr : ∀ r, i ≠ .read r) (hh : i ≠ .halt) (x : Word) :
    step P { c with input := x } = match step P { c with input := [] } with
      | .next c' => .next { c' with input := x }
      | r => r := by
  cases i with
  | read r => exact absurd rfl (hr r)
  | halt => exact absurd rfl hh
  | eq r y t =>
    have hg : ∀ (q : Nat) (l : List Bool), ({ c with input := l } : Config).get q = c.get q :=
      fun _ _ => rfl
    have hv : ∀ l : List Bool, ({ c with input := l } : Config).val y = c.val y := by
      cases y <;> intro l <;> rfl
    simp only [step, hb, exec, hg, hv]
    split_ifs <;> rfl
  | set r y =>
    simp only [step, hb, exec, Config.get, Config.val, Config.put, Config.adv]
  | add r y =>
    simp only [step, hb, exec, Config.get, Config.val, Config.put, Config.adv]

theorem step_det_ne {P : Program} {c : Config} {i : Instr} (hb : P.body[c.pc]? = some i)
    (hr : ∀ r, i ≠ .read r) (hh : i ≠ .halt) :
    step P { c with input := [] } ≠ .halt ∧ step P { c with input := [] } ≠ .eof := by
  cases i with
  | read r => exact absurd rfl (hr r)
  | halt => exact absurd rfl hh
  | eq r y t =>
    simp only [step, hb, exec]
    split_ifs <;> simp
  | set r y => simp [step, hb, exec]
  | add r y => simp [step, hb, exec]

theorem hmassOf_det {P : Program} {S' S : Config → Prop} (hS : StepOf P S' S) {c : Config}
    {i : Instr} (hb : P.body[c.pc]? = some i) (hr : ∀ r, i ≠ .read r) (hh : i ≠ .halt) :
    (step P { c with input := [] } = .fatal ∧ hmassOf S' c = 0) ∨
      ∃ c', step P { c with input := [] } = .next c' ∧ hmassOf S' c = hmassOf S c' := by
  classical
  obtain ⟨n1, n2⟩ := step_det_ne hb hr hh
  have hd := step_det hb hr hh
  cases hs : step P { c with input := [] } with
  | halt => exact absurd hs n1
  | eof => exact absurd hs n2
  | fatal =>
    refine .inl ⟨rfl, hmassOf_zero _ c fun x => ?_⟩
    rw [hS, hd x, hs]
    simp
  | next c' =>
    refine .inr ⟨c', rfl, ?_⟩
    unfold hmassOf
    refine tsum_congr fun x => ?_
    have : S' { c with input := x } ↔ S { c' with input := x } := by
      rw [hS, hd x, hs]; simp
    exact if_congr this rfl rfl

/-! ## The mass is at most 1, and the limit of the step-bounded masses -/

theorem haltsFrom_prefixFree (P : Program) (c : Config) :
    PrefixFree fun x => HaltsFrom P { c with input := x } := by
  intro u v ⟨n, hn⟩ ⟨m, hm⟩
  by_contra hne
  have hf : run P n (({ c with input := u } : Config).app v) = .fatal := by
    rw [run_app P v n _ (by simp [hn]), hn]
    simp [Result.app, hne]
  exact run_ne_halt_of_final hf (.inl rfl) m hm

theorem hmass_le_one (P : Program) (c : Config) : hmass P c ≤ 1 :=
  kraft _ (haltsFrom_prefixFree P c)

theorem mul_hmass_le_self (K : ℝ≥0∞) (P : Program) (c : Config) : K * hmass P c ≤ K :=
  calc K * hmass P c ≤ K * 1 := by gcongr; exact hmass_le_one P c
    _ = K := mul_one K

theorem hmassN_le_hmass (P : Program) (n : Nat) (c : Config) : hmassN P n c ≤ hmass P c := by
  classical
  refine tsum_le_tsum fun x => ?_
  split
  · next h => simp [show HaltsFrom P { c with input := x } from ⟨n, h⟩]
  · simp

theorem hmassN_le_one (P : Program) (n : Nat) (c : Config) : hmassN P n c ≤ 1 :=
  (hmassN_le_hmass P n c).trans (hmass_le_one P c)

/-- A bound on every step-bounded mass bounds the mass. -/
theorem mul_hmass_le {P : Program} {c : Config} {K y : ℝ≥0∞}
    (h : ∀ n, K * hmassN P n c ≤ y) : K * hmass P c ≤ y := by
  classical
  have e : ∀ S : Config → Prop, K * hmassOf S c =
      ∑' x, if S { c with input := x } then K * weight x else 0 := by
    intro S
    rw [hmassOf, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    split <;> simp
  rw [hmass, e, tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  let N := F.sup fun x => if h : HaltsFrom P { c with input := x } then Nat.find h else 0
  calc ∑ x ∈ F, (if HaltsFrom P { c with input := x } then K * weight x else 0)
      ≤ ∑ x ∈ F, (if run P N { c with input := x } = .halt then K * weight x else 0) := by
        refine Finset.sum_le_sum fun x hx => ?_
        split
        · next h =>
          have hle : Nat.find h ≤ N := by
            have := Finset.le_sup (f := fun x => if h : HaltsFrom P { c with input := x }
              then Nat.find h else 0) hx
            simpa [h] using this
          simp [run_stopped (by simp) (Nat.find_spec h) hle]
        · simp
    _ ≤ ∑' x, (if run P N { c with input := x } = .halt then K * weight x else 0) :=
        sum_le_tsum _
    _ = K * hmassN P N c := by
        rw [hmassN, e]; exact tsum_congr fun x => by congr
    _ ≤ y := h N

/-! ## The bridge to the explorer -/

theorem haltsFrom_iff_of_next {P : Program} {j : Nat} {s c : Config} (hj : run P j s = .next c) :
    (∃ n, run P n s = .halt) ↔ HaltsFrom P c := by
  constructor
  · rintro ⟨n, hn⟩
    by_contra hc
    exact run_ne_halt_of_next hj (fun m hm => hc ⟨m, hm⟩) n hn
  · rintro ⟨k, hk⟩
    exact ⟨j + k, by rw [run_add, hj]; exact hk⟩

/-- **The bridge**: below a data prefix `p` whose run gets to `c` with every data bit read, the
mass of the halting words is `2^{-|p|} · hmass P c`. -/
theorem tailOf_eq_hmass {p : Word} {P : Program} {d : List Bool} (hd : decode p = some (P, d))
    {j : Nat} {c : Config} (hj : run P j (P.start d) = .next c) (hc : c.input = []) :
    tailOf Halts p = weight p * hmass P c := by
  classical
  rw [tailOf_eq_weight_mul, hmass, hmassOf]
  congr 1
  refine tsum_congr fun u => ?_
  have hj' : run P j ((P.start d).app u) = .next { c with input := u } := by
    rw [run_app P u j _ (by simp [hj]), hj]
    cases c
    simp only at hc
    subst hc
    rfl
  have : Halts (p ++ u) ↔ HaltsFrom P { c with input := u } := by
    rw [halts_append_iff hd]
    exact haltsFrom_iff_of_next hj'
  simp only [this]

theorem step_eof_input {P : Program} {c : Config} (h : step P c = .eof) : c.input = [] := by
  unfold step at h
  split at h
  · cases h
  · next i _ =>
    cases i with
    | read r =>
      simp only [exec] at h
      cases hc : c.input with
      | nil => rfl
      | cons b bs => rw [hc] at h; cases h
    | eq r x t => simp only [exec] at h; split_ifs at h
    | set r x => cases h
    | add r x => cases h
    | halt => simp only [exec] at h; split_ifs at h

/-- The bridge at a read past the data: the outcome `eof c` of the run on `d`. -/
theorem tailOf_eq_hmass_eof {p : Word} {P : Program} {d : List Bool} (hd : decode p = some (P, d))
    {fuel : Nat} {c : Config} (ho : outcome P fuel d = .eof c) :
    tailOf Halts p = weight p * hmass P c := by
  have h := outcome_holds P fuel d
  rw [ho] at h
  obtain ⟨j, hj, hs⟩ := h
  exact tailOf_eq_hmass hd hj (step_eof_input hs)

end Chaitin.U2
