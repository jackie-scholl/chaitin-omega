import Chaitin.U2.DataBound
import Chaitin.U2.PotentialSound

/-!
# Soundness of the data-mode bounds

`hmass P c` is the halting mass from `(c.pc, c.regs)` over fair-coin input, and `hmassN P n c` the
mass of the runs that halt within `n` steps. At `%` it is `1`, at a read the average over the
next bit, and otherwise that of the successor (`hmassOf_halt`, `hmassOf_read`,
`bstep_choice`). `tailOf_eq_hmass` is the bridge to the explorer: below a data prefix whose
run is at `c` with all its data read, `tail p = 2^{-|p|} · hmass P c`.

* `loInv_iter`: each in-place update of `DGraph.loIter` keeps `lo ≤ potD · hmass`, because
  `hmass` satisfies the equations the update rounds down;
* `hiInv_all`: a table that passes `DGraph.hiOk` bounds `potD · hmassN P n` for every `n`, by
  induction on `n`, and so `potD · hmass` (`mul_hmass_le`);
* `dataBound_sound` and `mkTable_sound`.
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
    simp only [step, hb, exec, Config.get, Config.val]
    cases y <;> simp only <;> split_ifs <;> simp_all [Config.adv] <;> split_ifs <;> simp_all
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

theorem run_halt_mono {P : Program} {n m : Nat} {c : Config} (h : run P n c = .halt)
    (hnm : n ≤ m) : run P m c = .halt := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [run_add, h]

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
          simp [run_halt_mono (Nat.find_spec h) hle]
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
    rcases Nat.le_total n j with hle | hle
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [run_add, hn] at hj
      cases hj
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [run_add, hj] at hn
      exact ⟨k, hn⟩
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

/-! ## One node -/

theorem DConf.Rel.withInput {a : DConf} {c : Config} (h : a.Rel c) (x : Word) :
    a.Rel { c with input := x } := ⟨h.pc, h.size, h.regs⟩

theorem bstep_halt {P : Program} {T : Nat} {a : DConf} (hb : bstep P T a = .halt) :
    P.body[a.pc]? = some .halt := by
  unfold bstep at hb
  split at hb <;> first | assumption | cases hb

theorem bstep_read {P : Program} {T : Nat} {a a0 a1 : DConf} (hb : bstep P T a = .read a0 a1) :
    ∃ r, P.body[a.pc]? = some (.read r) ∧ a0 = (a.put r (.exact 0)).adv ∧
      a1 = (a.put r (.exact 1)).adv := by
  unfold bstep at hb
  split at hb <;> cases hb
  next r _ => exact ⟨r, by assumption, rfl, rfl⟩

theorem bstep_read_rel {a : DConf} {c : Config} (h : a.Rel c) (r : Nat) (b : Nat) :
    ((a.put r (.exact b)).adv).Rel (c.put r b).adv :=
  (h.put (v := .exact b) rfl r).adv

/-- At a choice, either the step may fail and the mass is `0`, or the concrete successor is
one of `L`, with the same mass one step later. -/
theorem bstep_choice {P : Program} {T : Nat} {S' S : Config → Prop} (hS : StepOf P S' S)
    {a : DConf} {c : Config} (h : a.Rel c) {L : List DConf} {f : Bool}
    (hb : bstep P T a = .choice L f) :
    (f = true ∧ hmassOf S' c = 0) ∨ ∃ c' a', a' ∈ L ∧ a'.Rel c' ∧ hmassOf S' c = hmassOf S c' := by
  have hpc : c.pc = a.pc := h.pc
  have h0 := h.withInput []
  have next_case : ∀ {i : Instr}, P.body[a.pc]? = some i → (∀ r, i ≠ .read r) → i ≠ .halt →
      L = (dsucc P T a).getD [] → (f = false → step P { c with input := [] } ≠ .fatal) →
      (f = true ∧ hmassOf S' c = 0) ∨
        ∃ c' a', a' ∈ L ∧ a'.Rel c' ∧ hmassOf S' c = hmassOf S c' := by
    intro i hi hr hh hL hf
    rcases hmassOf_det hS (hpc ▸ hi) hr hh with ⟨hs, hm⟩ | ⟨c', hs, hm⟩
    · cases f
      · exact absurd hs (hf rfl)
      · exact .inl ⟨rfl, hm⟩
    · cases hd : dsucc P T a with
      | none => cases i <;> simp_all [dsucc]
      | some L' =>
        obtain ⟨-, h2⟩ := dsucc_sound h0 hd
        obtain ⟨a', ha', hr'⟩ := h2 c' hs
        rw [hd] at hL
        exact .inr ⟨c', a', by simpa [hL] using ha', hr', hm⟩
  unfold bstep at hb
  split at hb
  · next hn =>
    cases hb
    exact .inl ⟨rfl, hmassOf_none hS (hpc ▸ hn)⟩
  · cases hb
  · cases hb
  · next r x t hi =>
    cases hb
    refine next_case hi (by simp) (by simp) rfl fun hf hs => ?_
    have hs' : step P { c with input := [] } = exec P (.eq r x t) { c with input := [] } := by
      simp [step, hpc, hi]
    rw [hs'] at hs
    simp only [exec] at hs
    split_ifs at hs with he hl
    have hA := h.regs r
    have hB := h.val x
    have hc : (a.get r).canEq (a.val x) = true :=
      DVal.canEq_of hA (by have : c.get r = c.val x := he; rw [this]; exact hB)
    have ht := h.regs t
    rw [hc, Bool.true_and] at hf
    have hl' : ¬ c.get t < P.body.size := hl
    cases hat : a.get t with
    | exact l =>
      rw [hat] at ht hf
      simp only [DVal.Rel] at ht
      simp only [decide_eq_false_iff_not] at hf
      omega
    | ge l => rw [hat] at hf; cases hf
  · next r x hi =>
    cases hb
    exact next_case hi (by simp) (by simp) rfl fun _ => by
      simp [step, hpc, hi, exec]
  · next r x hi =>
    cases hb
    exact next_case hi (by simp) (by simp) rfl fun _ => by
      simp [step, hpc, hi, exec]

/-! ## The graph -/

theorem DGraph.ok_at {P : Program} {T : Nat} {G : DGraph} (hG : G.ok P T = true) {i : Nat}
    {a : DConf} (ha : G.nodes[i]? = some a) :
    ∃ k, G.kinds[i]? = some k ∧ G.kindOk P T a k = true := by
  unfold DGraph.ok at hG
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hG
  obtain ⟨hsz, hall⟩ := hG
  have hi : i < G.nodes.size := by
    rcases Nat.lt_or_ge i G.nodes.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at ha
  have := hall i hi
  rw [ha] at this
  cases hk : G.kinds[i]? with
  | none => rw [hk] at this; cases this
  | some k => rw [hk] at this; exact ⟨k, rfl, this⟩

theorem DGraph.edgeOk_cases {G : DGraph} {b : DConf} {j : Nat} (h : G.edgeOk b j = true) :
    G.nodes.size ≤ j ∨ G.nodes[j]? = some b := by
  unfold DGraph.edgeOk at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h

theorem DGraph.edgesOk_mem {G : DGraph} : ∀ {L : List DConf} {js : List Nat},
    G.edgesOk L js = true → ∀ {b}, b ∈ L → ∃ j ∈ js, G.edgeOk b j = true
  | [], [], _, _, hb => by cases hb
  | b :: L, j :: js, h, b', hb => by
    simp only [DGraph.edgesOk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨j, List.mem_cons_self .., h.1⟩
    · obtain ⟨j', hj', he⟩ := edgesOk_mem h.2 hb
      exact ⟨j', List.mem_cons_of_mem _ hj', he⟩
  | [], _ :: _, h, _, _ => by simp [DGraph.edgesOk] at h
  | _ :: _, [], h, _, _ => by simp [DGraph.edgesOk] at h

theorem minL_le : ∀ {l : List Nat} {y : Nat}, y ∈ l → minL l ≤ y
  | [x], y, h => by simp at h; simp [minL, h]
  | x :: z :: l, y, h => by
    simp only [minL]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.min_le_left _ _
    · exact (Nat.min_le_right _ _).trans (minL_le h)

theorem le_maxL : ∀ {l : List Nat} {y : Nat}, y ∈ l → y ≤ maxL l
  | x :: l, y, h => by
    simp only [maxL]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (le_maxL h).trans (Nat.le_max_right _ _)

theorem getD_of_size_le {v : Array Nat} {j d : Nat} (h : v.size ≤ j) : v.getD j d = d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

theorem two_inv_mul_le {x y : ℝ≥0∞} (h : x ≤ 2 * y) : 2⁻¹ * x ≤ y := by
  calc 2⁻¹ * x ≤ 2⁻¹ * (2 * y) := by gcongr
    _ = y := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

theorem natCast_half_le (x : Nat) : ((x / 2 : Nat) : ℝ≥0∞) ≤ 2⁻¹ * x := by
  have h : 2 * (x / 2) ≤ x := Nat.mul_div_le x 2
  calc ((x / 2 : Nat) : ℝ≥0∞) = 2⁻¹ * (2 * (x / 2 : Nat)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 2⁻¹ * x := by gcongr; exact_mod_cast h

/-! ## The upper bound -/

/-- `v` bounds `potD · hmassN P n` at every node. -/
def HiInv (P : Program) (G : DGraph) (v : Array Nat) (n : Nat) : Prop :=
  ∀ j a c, G.nodes[j]? = some a → a.Rel c → (potD : ℝ≥0∞) * hmassN P n c ≤ v.getD j potD

theorem hi_succ {P : Program} {G : DGraph} {v : Array Nat} {n : Nat}
    (hsz : v.size = G.nodes.size) (hI : HiInv P G v n) {b : DConf} {j : Nat}
    (he : G.edgeOk b j = true) {c : Config} (hb : b.Rel c) :
    (potD : ℝ≥0∞) * hmassN P n c ≤ v.getD j potD := by
  rcases G.edgeOk_cases he with h | h
  · rw [getD_of_size_le (hsz ▸ h)]
    calc (potD : ℝ≥0∞) * hmassN P n c ≤ potD * 1 := by gcongr; exact hmassN_le_one P n c
      _ = potD := mul_one _
  · exact hI j b c h hb

theorem hiOk_at {G : DGraph} {v : Array Nat} (h : G.hiOk v = true) :
    v.size = G.nodes.size ∧ ∀ i < G.nodes.size, match G.kinds[i]? with
      | some .halt => potD ≤ v.getD i potD
      | some (.read j0 j1) => v.getD j0 potD + v.getD j1 potD ≤ 2 * v.getD i potD
      | some (.choice js _) => ∀ j ∈ js, v.getD j potD ≤ v.getD i potD
      | none => False := by
  unfold DGraph.hiOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have := h.2 i hi
  split at this <;> simp_all

theorem hiInv_all {P : Program} {T : Nat} {G : DGraph} (hG : G.ok P T = true) {v : Array Nat}
    (hok : G.hiOk v = true) : ∀ n, HiInv P G v n := by
  obtain ⟨hsz, hchk⟩ := hiOk_at hok
  intro n
  induction n with
  | zero => intro j a c _ _; simp [hmassN_zero]
  | succ n ih =>
    intro j a c ha hac
    have hj : j < G.nodes.size := by
      rcases Nat.lt_or_ge j G.nodes.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at ha
    obtain ⟨k, hk, hko⟩ := G.ok_at hG ha
    have hc := hchk j hj
    rw [hk] at hc
    have hS := stepOf_run P n
    unfold DGraph.kindOk at hko
    cases hbs : bstep P T a with
    | halt =>
      rw [hbs] at hko
      cases k <;> simp at hko
      simp only at hc
      rw [hmassN, hmassOf_halt hS (hac.pc ▸ bstep_halt hbs), mul_one]
      exact_mod_cast hc
    | read a0 a1 =>
      rw [hbs] at hko
      cases k with
      | read j0 j1 =>
        simp only [Bool.and_eq_true] at hko
        simp only at hc
        obtain ⟨r, hr, rfl, rfl⟩ := bstep_read hbs
        rw [hmassN, hmassOf_read hS (hac.pc ▸ hr)]
        have h0 := hi_succ hsz ih hko.1 (bstep_read_rel hac r 0)
        have h1 := hi_succ hsz ih hko.2 (bstep_read_rel hac r 1)
        rw [mul_left_comm, mul_add]
        refine two_inv_mul_le ((add_le_add h0 h1).trans ?_)
        exact_mod_cast hc
      | _ => simp at hko
    | choice L f =>
      rw [hbs] at hko
      cases k with
      | choice js f' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hko
        simp only at hc
        rcases bstep_choice hS hac hbs with ⟨-, hm⟩ | ⟨c', a', ha', hr', hm⟩
        · rw [hmassN, hm]; simp
        · obtain ⟨j', hj', he⟩ := G.edgesOk_mem hko.2 ha'
          rw [hmassN, hm]
          refine (hi_succ hsz ih he hr').trans ?_
          exact_mod_cast hc j' hj'
      | _ => simp at hko

/-! ## The lower bound -/

/-- `v` is below `potD · hmass P` at every node, and `0` past the nodes. -/
def LoInv (P : Program) (G : DGraph) (v : Array Nat) : Prop :=
  v.size ≤ G.nodes.size ∧
    ∀ j a c, G.nodes[j]? = some a → a.Rel c → (v.getD j 0 : ℝ≥0∞) ≤ potD * hmass P c

theorem lo_succ {P : Program} {G : DGraph} {v : Array Nat} (hI : LoInv P G v) {b : DConf}
    {j : Nat} (he : G.edgeOk b j = true) {c : Config} (hb : b.Rel c) :
    (v.getD j 0 : ℝ≥0∞) ≤ potD * hmass P c := by
  rcases G.edgeOk_cases he with h | h
  · rw [getD_of_size_le (hI.1.trans h)]; simp
  · exact hI.2 j b c h hb

theorem loAt_le {P : Program} {T : Nat} {G : DGraph} (hG : G.ok P T = true) {v : Array Nat}
    (hI : LoInv P G v) {i : Nat} {a : DConf} (ha : G.nodes[i]? = some a) {c : Config}
    (hac : a.Rel c) : (G.loAt v i : ℝ≥0∞) ≤ potD * hmass P c := by
  obtain ⟨k, hk, hko⟩ := G.ok_at hG ha
  have hS := stepOf_halts P
  unfold DGraph.loAt
  rw [hk]
  unfold DGraph.kindOk at hko
  cases hbs : bstep P T a with
  | halt =>
    rw [hbs] at hko
    cases k <;> simp at hko
    simp only
    rw [hmass, hmassOf_halt hS (hac.pc ▸ bstep_halt hbs), mul_one]
  | read a0 a1 =>
    rw [hbs] at hko
    cases k with
    | read j0 j1 =>
      simp only [Bool.and_eq_true] at hko
      simp only
      obtain ⟨r, hr, rfl, rfl⟩ := bstep_read hbs
      rw [hmass, hmassOf_read hS (hac.pc ▸ hr)]
      have h0 := lo_succ hI hko.1 (bstep_read_rel hac r 0)
      have h1 := lo_succ hI hko.2 (bstep_read_rel hac r 1)
      refine (natCast_half_le _).trans ?_
      rw [mul_left_comm, mul_add]
      gcongr
      push_cast
      exact add_le_add h0 h1
    | _ => simp at hko
  | choice L f =>
    rw [hbs] at hko
    cases k with
    | choice js f' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hko
      obtain ⟨rfl, hko⟩ := hko
      simp only
      split
      · simp
      · next hf =>
        rcases bstep_choice hS hac hbs with ⟨hf', -⟩ | ⟨c', a', ha', hr', hm⟩
        · exact absurd hf' hf
        · obtain ⟨j', hj', he⟩ := G.edgesOk_mem hko ha'
          rw [hmass, hm]
          refine le_trans ?_ (lo_succ hI he hr')
          exact_mod_cast minL_le (List.mem_map_of_mem hj')
    | _ => simp at hko

theorem loInv_set {P : Program} {T : Nat} {G : DGraph} (hG : G.ok P T = true) {v : Array Nat}
    (hI : LoInv P G v) (i : Nat) : LoInv P G (v.setIfInBounds i (G.loAt v i)) := by
  refine ⟨by simpa using hI.1, fun j a c ha hac => ?_⟩
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hij : i = j
  · subst hij
    by_cases hlt : i < v.size
    · simpa [hlt] using loAt_le hG hI ha hac
    · simp [hlt]
  · simpa [hij, Array.getD_eq_getD_getElem?] using hI.2 j a c ha hac

theorem loInv_sweep {P : Program} {T : Nat} {G : DGraph} (hG : G.ok P T = true) :
    ∀ n v, LoInv P G v → LoInv P G (G.loSweep n v)
  | 0, _, h => h
  | n + 1, _, h => loInv_sweep hG n _ (loInv_set hG h n)

theorem loInv_iter {P : Program} {T : Nat} {G : DGraph} (hG : G.ok P T = true) :
    ∀ n v, LoInv P G v → LoInv P G (G.loIter n v)
  | 0, _, h => h
  | n + 1, v, h => by
    simp only [DGraph.loIter]
    split
    · exact h
    · exact loInv_iter hG n _ (loInv_sweep hG _ v h)

theorem loInv_init (P : Program) (G : DGraph) : LoInv P G (Array.replicate G.nodes.size 0) := by
  refine ⟨by simp, fun j a c _ _ => ?_⟩
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> simp

/-! ## Tables and `dataBound` -/

/-- Every bound the table gives holds. -/
def BTable.Sound (P : Program) (tb : BTable) : Prop :=
  ∀ pc regs lo hi, tb.findC pc regs = some (lo, hi) →
    (lo : ℝ≥0∞) ≤ potD * hmass P ⟨pc, regs, []⟩ ∧ (potD : ℝ≥0∞) * hmass P ⟨pc, regs, []⟩ ≤ hi

theorem DConf.ofConcrete_rel (T pc : Nat) (regs : Array Nat) (input : List Bool) :
    (DConf.ofConcrete T pc regs).Rel ⟨pc, regs, input⟩ := by
  refine ⟨rfl, by simp [DConf.ofConcrete], fun r => ?_⟩
  simp only [DConf.ofConcrete, DConf.get, Config.get, Array.getD_eq_getD_getElem?,
    Array.getElem?_map]
  cases regs[r]? with
  | none => simp [DVal.Rel]
  | some v => exact DVal.norm_rel (a := .exact v) T rfl

theorem BTable.find_some {tb : BTable} {a : DConf} {lo hi : Nat}
    (h : tb.find a = some (lo, hi)) :
    ∃ i, tb.nodes[i]? = some a ∧ lo = tb.lo.getD i 0 ∧ hi = tb.hi.getD i potD := by
  unfold BTable.find at h
  split at h
  · next i _ =>
    split at h
    · next he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨i, by simpa using he, h.1.symm, h.2.symm⟩
    · cases h
  · cases h

theorem mkTable_sound (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) :
    (mkTable P prm pc regs).Sound P := by
  intro pc' regs' lo hi h
  unfold mkTable at h
  simp only at h
  generalize bBuild P prm.cap prm.budget (DConf.ofConcrete prm.cap pc regs) = B at h
  obtain ⟨G, idx⟩ := B
  simp only at h
  split at h
  · next hG =>
    obtain ⟨i, hi', rfl, rfl⟩ := BTable.find_some h
    have hrel := DConf.ofConcrete_rel prm.cap pc' regs' []
    refine ⟨(loInv_iter hG _ _ (loInv_init P G)).2 i _ _ hi' hrel, ?_⟩
    simp only
    split
    · next hok =>
      exact mul_hmass_le fun n => hiInv_all hG hok n i _ _ hi' hrel
    · calc (potD : ℝ≥0∞) * hmass P ⟨pc', regs', []⟩ ≤ potD * 1 := by
            gcongr; exact hmass_le_one P _
        _ = ((#[] : Array Nat).getD i potD : Nat) := by simp
  · obtain ⟨i, hi', -, -⟩ := BTable.find_some h
    simp at hi'

/-- **`dataBound` is sound**: `lo ≤ potD · h(pc, regs) ≤ hi`, where `h` is the halting mass from
`(pc, regs)` over fair-coin input. -/
theorem dataBound_sound (P : Program) (prm : DBParams) (pc : Nat) (regs : Array Nat) :
    ((dataBound P prm pc regs).1 : ℝ≥0∞) ≤ potD * hmass P ⟨pc, regs, []⟩ ∧
      (potD : ℝ≥0∞) * hmass P ⟨pc, regs, []⟩ ≤ (dataBound P prm pc regs).2 := by
  unfold dataBound
  cases h : (mkTable P prm pc regs).findC pc regs with
  | none =>
    simp only [Option.getD_none]
    refine ⟨by simp, ?_⟩
    calc (potD : ℝ≥0∞) * hmass P ⟨pc, regs, []⟩ ≤ potD * 1 := by
          gcongr; exact hmass_le_one P _
      _ = _ := by simp
  | some lh =>
    obtain ⟨lo, hi⟩ := lh
    exact mkTable_sound P prm pc regs pc regs lo hi h

/-- **The data-mode bound at a data prefix**: if the run of `p` gets to `(pc, regs)` with all
its data read, the halting words below `p` weigh between `2^{-|p|} · lo / potD` and
`2^{-|p|} · hi / potD`. -/
theorem tailOf_mem_dataBound {p : Word} {P : Program} {d : List Bool}
    (hd : decode p = some (P, d)) {j : Nat} {c : Config} (hj : run P j (P.start d) = .next c)
    (hc : c.input = []) (prm : DBParams) :
    weight p * (dataBound P prm c.pc c.regs).1 ≤ tailOf Halts p * potD ∧
      tailOf Halts p * potD ≤ weight p * (dataBound P prm c.pc c.regs).2 := by
  rw [tailOf_eq_hmass hd hj hc]
  have hm : hmass P c = hmass P ⟨c.pc, c.regs, []⟩ := rfl
  obtain ⟨h1, h2⟩ := dataBound_sound P prm c.pc c.regs
  rw [hm, mul_assoc, mul_comm (hmass P _)]
  exact ⟨by gcongr, by gcongr⟩

end Chaitin.U2
