module

public import Chaitin.U2.Count
public import Chaitin.U2.RelDeadSound
public import Chaitin.U2.FeedFacts
public import Mathlib.Data.Set.Finite.List

/-!
# `countU2` counts the halting words

`countU2_halts`: when `countU2 R fuel` reports no undecided run, its counts are the numbers of
halting words of each length up to `R` bits, and `countU2_exact` does the same for every length
below the first undecided one (`Counts.exactBelow`). `countU2_maxEqs` proves that `maxEqs` is the
most executions of `=` (`eqsRun`) in the run of a halting word of up to `R` bits (`HaltEqs`).

The steps:
* `runSeg_ok`: what each outcome of `runSeg` says about the run (`SegOk`), with Brent's cycle
  detection as in `brentS_holds`;
* `Spec`: what `countData` and `countText` add to the counts, for the words of a subtree;
  `Spec.trans` adds two disjoint subtrees;
* `countData_spec` and `countText_spec`, by induction on the bits and symbols left, with
  `aDead_sound` for the pruned and dead runs.
-/

@[expose] public section

namespace Chaitin.U2

/-! ## Executions of `=` -/

/-- `1` if the instruction at `c` is `=`. -/
def eqAt (P : Program) (c : Config) : Nat :=
  match P.body[c.pc]? with
  | some (.eq _ _ _) => 1
  | _ => 0

/-- The executions of `=` among the first `n` steps of the run from `c`. -/
def eqsRun (P : Program) : Nat → Config → Nat
  | 0, _ => 0
  | n + 1, c =>
    match step P c with
    | .next c' => eqAt P c + eqsRun P n c'
    | _ => 0

/-- `w` halts, and its run executes `=` exactly `e` times (`HaltEqs.unique`). -/
def HaltEqs (w : Word) (e : Nat) : Prop :=
  ∃ P d n, decode w = some (P, d) ∧ run P n (P.start d) = .halt ∧ eqsRun P n (P.start d) = e

theorem eqsRun_add {P : Program} : ∀ {n m : Nat} {c c' : Config}, run P n c = .next c' →
    eqsRun P (n + m) c = eqsRun P n c + eqsRun P m c'
  | 0, m, c, c', h => by cases h; simp [eqsRun]
  | n + 1, m, c, c', h => by
    rw [Nat.add_right_comm]
    simp only [run] at h
    simp only [eqsRun]
    cases hs : step P c with
    | next c1 =>
      rw [hs] at h
      simp only
      rw [eqsRun_add h, Nat.add_assoc]
    | halt => rw [hs] at h; cases h
    | fatal => rw [hs] at h; cases h
    | eof => rw [hs] at h; cases h

theorem eqsRun_halt {P : Program} : ∀ {n m : Nat} {c : Config}, run P n c = .halt →
    eqsRun P (n + m) c = eqsRun P n c
  | 0, m, c, h => by cases h
  | n + 1, m, c, h => by
    rw [Nat.add_right_comm]
    simp only [run] at h
    simp only [eqsRun]
    cases hs : step P c with
    | next c1 => rw [hs] at h; simp only; rw [eqsRun_halt h]
    | halt => rfl
    | fatal => rfl
    | eof => rfl

theorem eqsRun_halt_eq {P : Program} {n n' : Nat} {c : Config} (h : run P n c = .halt)
    (h' : run P n' c = .halt) : eqsRun P n c = eqsRun P n' c := by
  rcases Nat.le_total n n' with hle | hle
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact (eqsRun_halt h).symm
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact eqsRun_halt h'

/-- The number of executions of `=` of a halting run does not depend on the step bound. -/
theorem HaltEqs.unique {w : Word} {e e' : Nat} (h : HaltEqs w e) (h' : HaltEqs w e') : e = e' := by
  obtain ⟨P, d, n, hd, hn, rfl⟩ := h
  obtain ⟨P', d', n', hd', hn', rfl⟩ := h'
  rw [hd] at hd'
  cases hd'
  exact eqsRun_halt_eq hn hn'

theorem HaltEqs.halts {w : Word} {e : Nat} (h : HaltEqs w e) : Halts w := by
  obtain ⟨P, d, n, hd, hn, -⟩ := h
  exact ⟨P, d, hd, n, hn⟩

theorem Halts.haltEqs {w : Word} (h : Halts w) : ∃ e, HaltEqs w e := by
  obtain ⟨P, d, hd, n, hn⟩ := h
  exact ⟨_, P, d, n, hd, hn, rfl⟩

/-- Executable: the number of executions of `=` of `w`, if it halts within `n` steps. -/
def haltEqsWithin (n : Nat) (w : Word) : Option Nat :=
  match decode w with
  | some (P, d) => if run P n (P.start d) = .halt then some (eqsRun P n (P.start d)) else none
  | none => none

theorem haltEqs_of_within {n : Nat} {w : Word} {e : Nat} (h : haltEqsWithin n w = some e) :
    HaltEqs w e := by
  unfold haltEqsWithin at h
  split at h
  · next P d hd =>
    split at h
    · next hn => cases h; exact ⟨P, d, n, hd, hn, rfl⟩
    · cases h
  · cases h

/-! ## Running between reads -/

/-- What an outcome of `runSeg` says about the run from `c0`, which has executed `eqs0`
instructions `=` before. -/
def SegOk (P : Program) (c0 : Config) (eqs0 : Nat) : Seg → Prop
  | .halt e => ∃ i pc regs, run P i c0 = .next ⟨pc, regs, c0.input⟩ ∧
      P.body[pc]? = some .halt ∧ e = eqs0 + eqsRun P i c0
  | .read r pc regs e => ∃ i, run P i c0 = .next ⟨pc, regs, c0.input⟩ ∧
      P.body[pc]? = some (.read r) ∧ e = eqs0 + eqsRun P i c0
  | .fatal => ∃ i, run P i c0 = .fatal
  | .loops => ∃ i c k, run P i c0 = .next c ∧ 0 < k ∧ run P k c = .next c
  | .unknown pc regs => ∃ i, run P i c0 = .next ⟨pc, regs, c0.input⟩

theorem eqsRun_one {P : Program} {c c' : Config} (h : step P c = .next c') :
    eqsRun P 1 c = eqAt P c := by
  simp [eqsRun, h]

/-- The rest of `runSeg` after a step to `(pc', regs')`. -/
def segNext (P : Program) (n : Nat) (sp : Nat) (sr : Array Nat) (pow lam pc' : Nat)
    (regs' : Array Nat) (eqs' : Nat) : Seg :=
  if (pc' == sp && regs' == sr) = true then .loops
  else if (lam + 1 == pow) = true then runSeg P n pc' regs' pc' regs' (2 * pow) 0 eqs'
  else runSeg P n pc' regs' sp sr pow (lam + 1) eqs'

theorem runSeg_ok (P : Program) (c0 : Config) (eqs0 : Nat) :
    ∀ n pc regs sp sr pow lam eqs j i,
      run P j c0 = .next ⟨sp, sr, c0.input⟩ →
      run P i ⟨sp, sr, c0.input⟩ = .next ⟨pc, regs, c0.input⟩ →
      eqs = eqs0 + eqsRun P (j + i) c0 → SegOk P c0 eqs0 (runSeg P n pc regs sp sr pow lam eqs)
  | 0, pc, regs, _, _, _, _, _, j, i, hj, hi, _ => ⟨j + i, by rw [run_add, hj]; exact hi⟩
  | n + 1, pc, regs, sp, sr, pow, lam, eqs, j, i, hj, hi, he => by
    set u := c0.input
    have h0 : run P (j + i) c0 = .next ⟨pc, regs, u⟩ := by rw [run_add, hj]; exact hi
    have key : ∀ pc' regs' eqs', step P ⟨pc, regs, u⟩ = .next ⟨pc', regs', u⟩ →
        eqs' = eqs + eqAt P ⟨pc, regs, u⟩ →
        SegOk P c0 eqs0 (segNext P n sp sr pow lam pc' regs' eqs') := by
      intro pc' regs' eqs' hs he'
      unfold segNext
      have h1 : run P (i + 1) ⟨sp, sr, u⟩ = .next ⟨pc', regs', u⟩ := by
        rw [run_add, hi]; simp [run, hs]
      have h2 : run P (j + (i + 1)) c0 = .next ⟨pc', regs', u⟩ := by rw [run_add, hj]; exact h1
      have he2 : eqs' = eqs0 + eqsRun P (j + (i + 1)) c0 := by
        rw [← Nat.add_assoc, eqsRun_add h0, eqsRun_one hs, he', he, Nat.add_assoc]
      split_ifs with hl hp
      · simp only [Bool.and_eq_true, beq_iff_eq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        exact ⟨j, _, i + 1, hj, by omega, h1⟩
      · exact runSeg_ok P c0 eqs0 n pc' regs' pc' regs' _ _ eqs' (j + (i + 1)) 0 h2 rfl
          (by rw [Nat.add_zero]; exact he2)
      · exact runSeg_ok P c0 eqs0 n pc' regs' sp sr pow _ eqs' j (i + 1) hj h1 he2
    simp only [runSeg]
    cases hb : P.body[pc]? with
    | none =>
      exact ⟨j + i + 1, by rw [run_add, h0]; simp [run, step, hb]⟩
    | some ins =>
      have hs : step P ⟨pc, regs, u⟩ = exec P ins ⟨pc, regs, u⟩ := by simp [step, hb]
      cases ins with
      | halt => exact ⟨j + i, pc, regs, h0, hb, he⟩
      | read r => exact ⟨j + i, h0, hb, he⟩
      | set r x =>
        refine key _ _ _ ?_ (by simp [eqAt, hb])
        rw [hs]
        cases x <;> rfl
      | add r x =>
        refine key _ _ _ ?_ (by simp [eqAt, hb])
        rw [hs]
        cases x <;> rfl
      | eq r x t =>
        have eqcase : ∀ v, Config.val ⟨pc, regs, u⟩ x = v →
            SegOk P c0 eqs0 (if (regs.getD r 0 == v) = true then
              (if regs.getD t 0 < P.body.size then
                segNext P n sp sr pow lam (regs.getD t 0) regs (eqs + 1) else .fatal)
              else segNext P n sp sr pow lam (pc + 1) regs (eqs + 1)) := by
          intro v hv
          by_cases hx : regs.getD r 0 = v
          · have hc : Config.get ⟨pc, regs, u⟩ r = Config.val ⟨pc, regs, u⟩ x := by
              rw [hv]; exact hx
            have hx' : (regs.getD r 0 == v) = true := by simpa using hx
            simp only [hx', ↓reduceIte]
            by_cases hl : regs.getD t 0 < P.body.size
            · simp only [hl, ↓reduceIte]
              refine key _ _ _ ?_ (by simp [eqAt, hb])
              rw [hs]
              simp only [exec, hc, ↓reduceIte]
              simp only [Config.get, hl, ↓reduceIte]
            · simp only [hl, ↓reduceIte]
              refine ⟨j + i + 1, ?_⟩
              rw [run_add, h0]
              simp only [run, hs, exec, hc, ↓reduceIte]
              simp only [Config.get, hl, ↓reduceIte]
          · have hc : Config.get ⟨pc, regs, u⟩ r ≠ Config.val ⟨pc, regs, u⟩ x := by
              rw [hv]; exact hx
            have hx' : (regs.getD r 0 == v) = false := by simpa using hx
            simp only [hx', Bool.false_eq_true, ↓reduceIte]
            refine key _ _ _ ?_ (by simp [eqAt, hb])
            rw [hs]
            simp only [exec, hc, ↓reduceIte]
            rfl
        cases x with
        | reg s => exact eqcase _ rfl
        | const k => exact eqcase _ rfl

/-! ## What a subtree adds to the counts -/

/-- The number of halting words of `L` bits among the words `W`. -/
noncomputable def cnt (W : Word → Prop) (L : Nat) : Nat := {w | W w ∧ w.length = L ∧ Halts w}.ncard

theorem cnt_finite (W : Word → Prop) (L : Nat) :
    {w | W w ∧ w.length = L ∧ Halts w}.Finite :=
  (List.finite_length_eq Bool L).subset fun _ hw => hw.2.1

theorem cnt_eq_zero {W : Word → Prop} {L : Nat} (h : ∀ w, W w → w.length = L → ¬ Halts w) :
    cnt W L = 0 := by
  unfold cnt
  rw [Set.ncard_eq_zero (cnt_finite W L)]
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  exact h w

theorem cnt_congr {W W' : Word → Prop} (h : ∀ w, Halts w → (W w ↔ W' w)) (L : Nat) :
    cnt W L = cnt W' L := by
  unfold cnt
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨(h w h3).mp h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨(h w h3).mpr h1, h2, h3⟩

theorem cnt_or {W1 W2 : Word → Prop} (h : ∀ w, Halts w → W1 w → W2 w → False) (L : Nat) :
    cnt (fun w => W1 w ∨ W2 w) L = cnt W1 L + cnt W2 L := by
  unfold cnt
  rw [← Set.ncard_union_eq _ (cnt_finite W1 L) (cnt_finite W2 L)]
  · congr 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    tauto
  · rw [Set.disjoint_left]
    rintro w ⟨h1, -, h3⟩ ⟨h2, -, -⟩
    exact h w h3 h1 h2

/-- What `countData` and `countText` add to the counts `acc`, giving `out`, for the words `W` of
a subtree, among the words of at most `maxLen` bits: the counts of each length `L`, unless a run
was left undecided at a length up to `L`, and the most executions of `=`. -/
structure Spec (maxLen : Nat) (W : Word → Prop) (acc out : Counts) : Prop where
  hsize : out.halts.size = acc.halts.size
  usize : out.unknown.size = acc.unknown.size
  umono : ∀ k, acc.unknown.getD k 0 ≤ out.unknown.getD k 0
  halts : ∀ L ≤ maxLen, (∀ k ≤ L, out.unknown.getD k 0 = acc.unknown.getD k 0) →
    out.halts.getD L 0 = acc.halts.getD L 0 + cnt W L
  mono : acc.maxEqs ≤ out.maxEqs
  att : out.maxEqs = acc.maxEqs ∨ ∃ w, W w ∧ w.length ≤ maxLen ∧ HaltEqs w out.maxEqs
  bound : ∀ L ≤ maxLen, (∀ k ≤ L, out.unknown.getD k 0 = acc.unknown.getD k 0) →
    ∀ w e, W w → w.length ≤ L → HaltEqs w e → e ≤ out.maxEqs

/-- A subtree with no halting word of at most `maxLen` bits adds nothing. -/
theorem Spec.short {maxLen : Nat} {W : Word → Prop} (acc : Counts)
    (h : ∀ w, W w → Halts w → maxLen < w.length) : Spec maxLen W acc acc where
  hsize := rfl
  usize := rfl
  umono _ := Nat.le_refl _
  halts L hL _ := by
    rw [cnt_eq_zero fun w hw hl hh => absurd (h w hw hh) (by omega), Nat.add_zero]
  mono := Nat.le_refl _
  att := .inl rfl
  bound L hL _ w e hw hl he := absurd (h w hw he.halts) (by omega)

theorem Spec.dead {maxLen : Nat} {W : Word → Prop} (acc : Counts)
    (h : ∀ w, W w → ¬ Halts w) : Spec maxLen W acc acc :=
  Spec.short acc fun w hw hh => absurd hh (h w hw)

theorem Spec.congr {maxLen : Nat} {W W' : Word → Prop} {acc out : Counts}
    (h : Spec maxLen W acc out) (hW : ∀ w, Halts w → (W w ↔ W' w)) : Spec maxLen W' acc out where
  hsize := h.hsize
  usize := h.usize
  umono := h.umono
  halts L hL hu := by rw [h.halts L hL hu, cnt_congr hW]
  mono := h.mono
  att := by
    rcases h.att with h1 | ⟨w, hw, hl, he⟩
    · exact .inl h1
    · exact .inr ⟨w, (hW w he.halts).mp hw, hl, he⟩
  bound L hL hu w e hw hl he := h.bound L hL hu w e ((hW w he.halts).mpr hw) hl he

/-- Two disjoint subtrees, one after the other. -/
theorem Spec.trans {maxLen : Nat} {W1 W2 : Word → Prop} {acc mid out : Counts}
    (h1 : Spec maxLen W1 acc mid) (h2 : Spec maxLen W2 mid out)
    (hd : ∀ w, Halts w → W1 w → W2 w → False) :
    Spec maxLen (fun w => W1 w ∨ W2 w) acc out := by
  have hu : ∀ L, (∀ k ≤ L, out.unknown.getD k 0 = acc.unknown.getD k 0) →
      (∀ k ≤ L, mid.unknown.getD k 0 = acc.unknown.getD k 0) ∧
        ∀ k ≤ L, out.unknown.getD k 0 = mid.unknown.getD k 0 := fun L h => by
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩ <;>
    · have := h1.umono k; have := h2.umono k; have := h k hk; omega
  refine ⟨h2.hsize.trans h1.hsize, h2.usize.trans h1.usize,
    fun k => Nat.le_trans (h1.umono k) (h2.umono k), fun L hL h => ?_,
    Nat.le_trans h1.mono h2.mono, ?_, fun L hL h w e hw hl he => ?_⟩
  · obtain ⟨ha, hb⟩ := hu L h
    rw [h2.halts L hL hb, h1.halts L hL ha, cnt_or hd, Nat.add_assoc]
  · rcases h2.att with e2 | ⟨w, hw, hl, he⟩
    · rcases h1.att with e1 | ⟨w, hw, hl, he⟩
      · exact .inl (e2.trans e1)
      · exact .inr ⟨w, .inl hw, hl, e2 ▸ he⟩
    · exact .inr ⟨w, .inr hw, hl, he⟩
  · obtain ⟨ha, hb⟩ := hu L h
    rcases hw with hw | hw
    · exact Nat.le_trans (h1.bound L hL ha w e hw hl he) h2.mono
    · exact h2.bound L hL hb w e hw hl he

/-! ## The data -/

/-- The run of the program `P` of `p` on its data `d` followed by any `u` reaches `(pc, regs)`
with input `u`, having executed `=` `eqs` times. -/
def Node (P : Program) (p : Word) (pc : Nat) (regs : Array Nat) (eqs : Nat) : Prop :=
  ∃ d, decode p = some (P, d) ∧ ∀ u, ∃ j, run P j (P.start (d ++ u)) = .next ⟨pc, regs, u⟩ ∧
    eqsRun P j (P.start (d ++ u)) = eqs

theorem Node.halts_iff {P : Program} {p : Word} {pc : Nat} {regs : Array Nat} {eqs : Nat}
    (h : Node P p pc regs eqs) (u : Word) :
    Halts (p ++ u) ↔ ∃ n, run P n ⟨pc, regs, u⟩ = .halt := by
  obtain ⟨d, hd, hr⟩ := h
  obtain ⟨j, hj, -⟩ := hr u
  rw [halts_append_iff hd, ← Program.start_append]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨_, (run_halt_after hj hn).2⟩
  · rintro ⟨n, hn⟩
    exact ⟨j + n, by rw [run_add, hj]; exact hn⟩

theorem Node.haltEqs {P : Program} {p : Word} {pc : Nat} {regs : Array Nat} {eqs : Nat}
    (h : Node P p pc regs eqs) {u : Word} {e : Nat} (he : HaltEqs (p ++ u) e) :
    ∃ n, run P n ⟨pc, regs, u⟩ = .halt ∧ e = eqs + eqsRun P n ⟨pc, regs, u⟩ := by
  obtain ⟨d, hd, hr⟩ := h
  obtain ⟨j, hj, hje⟩ := hr u
  obtain ⟨P', d', n, hd', hn, rfl⟩ := he
  rw [decode_append hd] at hd'
  cases hd'
  obtain ⟨hlt, h2⟩ := run_halt_after hj hn
  refine ⟨n - j, h2, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  rw [show j + m + 1 - j = m + 1 by omega, ← hje, ← eqsRun_add hj,
    show j + (m + 1) = j + m + 1 by omega]

theorem Node.haltEqs_of {P : Program} {p : Word} {pc : Nat} {regs : Array Nat} {eqs : Nat}
    (h : Node P p pc regs eqs) {u : Word} {n : Nat} (hn : run P n ⟨pc, regs, u⟩ = .halt) :
    HaltEqs (p ++ u) (eqs + eqsRun P n ⟨pc, regs, u⟩) := by
  obtain ⟨d, hd, hr⟩ := h
  obtain ⟨j, hj, hje⟩ := hr u
  refine ⟨P, d ++ u, j + n, decode_append hd u, by rw [run_add, hj]; exact hn, ?_⟩
  rw [eqsRun_add hj, hje]

/-- A node from which no run halts, on any input, has no halting word below it. -/
theorem Node.dead {P : Program} {p : Word} {pc : Nat} {regs : Array Nat} {eqs : Nat}
    (h : Node P p pc regs eqs) (hd : ∀ u n, run P n ⟨pc, regs, u⟩ ≠ .halt) :
    ∀ w, p <+: w → ¬ Halts w := by
  rintro w ⟨u, rfl⟩ hw
  obtain ⟨n, hn⟩ := (h.halts_iff u).mp hw
  exact hd u n hn

theorem Node.reach {P : Program} {p : Word} {pc : Nat} {regs : Array Nat} {eqs : Nat}
    (h : Node P p pc regs eqs) {pc' : Nat} {regs' : Array Nat}
    (hr : ∀ u : Word, ∃ i, run P i ⟨pc, regs, u⟩ = .next ⟨pc', regs', u⟩)
    (hd : ∀ u n, run P n ⟨pc', regs', u⟩ ≠ .halt) : ∀ w, p <+: w → ¬ Halts w :=
  h.dead fun u n => by
    obtain ⟨i, hi⟩ := hr u
    exact run_ne_halt_of_next hi (hd u) n

theorem getD_modify_succ (a : Array Nat) (i k : Nat) :
    (a.modify i (· + 1)).getD k 0 = a.getD k 0 + if i = k ∧ i < a.size then 1 else 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases hik : i = k
  · subst hik
    by_cases hi : i < a.size
    · simp [hi]
    · simp [hi]
  · simp [hik]

theorem cnt_prefix_halt {p : Word} (hp : Halts p) (L : Nat) :
    cnt (p <+: ·) L = if p.length = L then 1 else 0 := by
  have hw : ∀ w, p <+: w → Halts w → w = p := by
    rintro w ⟨u, rfl⟩ hw
    rw [isPrefixFree_iff.1 halts_prefixFree p u hp hw, List.append_nil]
  split
  · next hl =>
    unfold cnt
    rw [← Set.ncard_singleton p]
    congr 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, -, h3⟩; exact hw w h1 h3
    · rintro rfl; exact ⟨List.prefix_refl _, hl, hp⟩
  · next hl =>
    exact cnt_eq_zero fun w h1 h2 h3 => hl (by rw [← hw w h1 h3, h2])

/-- A halting word, counted at its length. -/
theorem Spec.halt {maxLen : Nat} {p : Word} {e : Nat} (hp : HaltEqs p e) (hl : p.length ≤ maxLen)
    {acc out : Counts} (hs : acc.halts.size = maxLen + 1)
    (h1 : out.halts = acc.halts.modify p.length (· + 1)) (h2 : out.unknown = acc.unknown)
    (h3 : out.maxEqs = if e > acc.maxEqs then e else acc.maxEqs) :
    Spec maxLen (p <+: ·) acc out := by
  have hw : ∀ w, p <+: w → Halts w → w = p := by
    rintro w ⟨u, rfl⟩ hw
    rw [isPrefixFree_iff.1 halts_prefixFree p u hp.halts hw, List.append_nil]
  refine ⟨by rw [h1, Array.size_modify], by rw [h2], fun k => by rw [h2], fun L _ _ => ?_,
    ?_, ?_, fun L _ _ w e' hw' _ he' => ?_⟩
  · rw [h1, getD_modify_succ, cnt_prefix_halt hp.halts]
    congr 1
    have : p.length < acc.halts.size := by omega
    simp [this]
  · rw [h3]; split <;> omega
  · rw [h3]
    split
    · exact .inr ⟨p, List.prefix_refl p, hl, hp⟩
    · exact .inl rfl
  · rw [hw w hw' he'.halts] at he'
    rw [he'.unique hp, h3]
    split <;> omega

/-- A run left undecided, counted at its length. -/
theorem Spec.unknown {maxLen : Nat} {p : Word} (hl : p.length ≤ maxLen) {acc out : Counts}
    (hs : acc.unknown.size = maxLen + 1) (h1 : out.halts = acc.halts)
    (h2 : out.unknown = acc.unknown.modify p.length (· + 1)) (h3 : out.maxEqs = acc.maxEqs) :
    Spec maxLen (p <+: ·) acc out := by
  have hu : ∀ L, (∀ k ≤ L, out.unknown.getD k 0 = acc.unknown.getD k 0) → L < p.length :=
    fun L h => by
      refine Nat.lt_of_not_le fun hle => ?_
      have := h p.length hle
      rw [h2, getD_modify_succ] at this
      simp only [true_and, show p.length < acc.unknown.size by omega, ↓reduceIte] at this
      omega
  refine ⟨by rw [h1], by rw [h2, Array.size_modify], fun k => ?_, fun L _ h => ?_, by rw [h3],
    .inl h3, fun L _ h w e hw hwl _ => ?_⟩
  · rw [h2, getD_modify_succ]; omega
  · rw [h1, cnt_eq_zero, Nat.add_zero]
    rintro w ⟨u, rfl⟩ hwl
    have := hu L h
    simp at hwl
    omega
  · have := hu L h
    obtain ⟨u, rfl⟩ := hw
    simp at hwl
    omega

/-- After a read of `x` at `(pc', regs')`, the run goes on with the bit read. -/
theorem Node.read {P : Program} {p : Word} {pc : Nat} {regs : Array Nat} {eqs : Nat}
    (h : Node P p pc regs eqs) {r pc' : Nat} {regs' : Array Nat} {e : Nat}
    (hseg : ∀ u : Word, ∃ i, run P i ⟨pc, regs, u⟩ = .next ⟨pc', regs', u⟩ ∧
      P.body[pc']? = some (.read r) ∧ e = eqs + eqsRun P i ⟨pc, regs, u⟩) (x : Bool) :
    Node P (p ++ [x]) (pc' + 1) (regs'.setIfInBounds r x.toNat) e := by
  obtain ⟨d, hd, hr⟩ := h
  refine ⟨d ++ [x], decode_append hd _, fun u => ?_⟩
  obtain ⟨j, hj, hje⟩ := hr (x :: u)
  obtain ⟨i, hi, hb, he⟩ := hseg (x :: u)
  have hs : step P ⟨pc', regs', x :: u⟩ = .next ⟨pc' + 1, regs'.setIfInBounds r x.toNat, u⟩ := by
    simp [step, hb, exec, Config.put, Config.adv]
  have h1 : run P (j + i) (P.start (d ++ x :: u)) = .next ⟨pc', regs', x :: u⟩ := by
    rw [run_add, hj]; exact hi
  rw [List.append_assoc, List.singleton_append]
  refine ⟨j + i + 1, by rw [run_add, h1]; simp [run, hs], ?_⟩
  rw [eqsRun_add h1, eqsRun_add hj, hje, eqsRun_one hs, he]
  simp [eqAt, hb]

theorem countData_spec (P : Program) (fuel base : Nat) (text : List Code) (maxLen : Nat) :
    ∀ budget depth data pc regs eqs (acc : Counts) (p : Word), Node P p pc regs eqs →
      p.length = base + depth → base + depth + budget = maxLen →
      acc.halts.size = maxLen + 1 → acc.unknown.size = maxLen + 1 →
      Spec maxLen (p <+: ·) acc (countData P fuel base text budget depth data pc regs eqs acc) := by
  intro budget
  induction budget using Nat.strong_induction_on with
  | _ budget ih =>
  intro depth data pc regs eqs acc p hN hlen hsum hhs hus
  have hseg : ∀ u : Word, SegOk P ⟨pc, regs, u⟩ eqs (runSeg P fuel pc regs pc regs 1 0 eqs) :=
    fun u => runSeg_ok P ⟨pc, regs, u⟩ eqs fuel pc regs pc regs 1 0 eqs 0 0 rfl rfl
      (by simp [eqsRun])
  rw [countData]
  generalize runSeg P fuel pc regs pc regs 1 0 eqs = sg at hseg ⊢
  cases sg with
  | halt e =>
    obtain ⟨i, pc1, regs1, hi, hb, he⟩ := hseg []
    have hs : step P ⟨pc1, regs1, []⟩ = .halt := by simp [step, hb, exec]
    have hh : run P (i + 1) ⟨pc, regs, []⟩ = .halt := run_succ_halt hi hs
    have hp : HaltEqs p e := by
      have := hN.haltEqs_of hh
      rw [List.append_nil, eqsRun_add hi, show eqsRun P 1 ⟨pc1, regs1, []⟩ = 0 by
        simp [eqsRun, hs], Nat.add_zero, ← he] at this
      exact this
    refine Spec.halt hp (by omega) hhs ?_ ?_ ?_ <;> simp only [gt_iff_lt, hlen] <;>
      split_ifs <;> rfl
  | fatal =>
    refine Spec.dead acc (hN.dead fun u n => ?_)
    obtain ⟨i, hi⟩ := hseg u
    exact run_ne_halt_of_final hi (.inl rfl) n
  | loops =>
    refine Spec.dead acc (hN.dead fun u n => ?_)
    obtain ⟨i, c, k, hi, hk, hc⟩ := hseg u
    exact run_ne_halt_of_next hi (run_ne_halt_of_cycle hk hc) n
  | unknown pc' regs' =>
    simp only
    split
    · next hd => exact Spec.dead acc (hN.reach hseg (fun u n => aDead_sound hd u n))
    · exact Spec.unknown (by omega) hus rfl (by rw [hlen]) rfl
  | read r pc' regs' e =>
    simp only
    have hrd : ∀ u n, u = [] → run P n ⟨pc, regs, u⟩ ≠ .halt := by
      rintro u n rfl
      obtain ⟨i, hi, hb, -⟩ := hseg []
      have hs : step P ⟨pc', regs', []⟩ = .eof := by simp [step, hb, exec]
      exact run_ne_halt_of_final (n := i + 1) (by rw [run_add, hi]; simp [run, hs]) (.inr rfl) n
    cases budget with
    | zero =>
      refine Spec.short acc fun w hw hh => ?_
      obtain ⟨u, rfl⟩ := hw
      obtain ⟨n, hn⟩ := (hN.halts_iff u).mp hh
      cases u with
      | nil => exact absurd hn (hrd [] n rfl)
      | cons x u => simp only [List.length_append, List.length_cons]; omega
    | succ b =>
      dsimp only
      split
      · next hd =>
        simp only [Bool.and_eq_true] at hd
        refine Spec.dead acc (hN.reach (fun u => ?_) (fun u n => aDead_sound hd.2 u n))
        obtain ⟨i, hi, -⟩ := hseg u
        exact ⟨i, hi⟩
      · have hs0 := ih b (by omega) (depth + 1) (false :: data) (pc' + 1) (regs'.setIfInBounds r 0)
          e acc (p ++ [false]) (hN.read hseg false) (by simp [hlen]; omega) (by omega) hhs hus
        have hs1 := ih b (by omega) (depth + 1) (true :: data) (pc' + 1) (regs'.setIfInBounds r 1)
          e _ (p ++ [true]) (hN.read hseg true) (by simp [hlen]; omega) (by omega)
          (hs0.hsize.trans hhs) (hs0.usize.trans hus)
        refine (hs0.trans hs1 ?_).congr ?_
        · rintro w - ⟨u0, rfl⟩ ⟨u1, h1⟩
          simp at h1
        · rintro w hw
          constructor
          · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩) <;> exact ⟨_, (List.append_assoc _ _ _).symm⟩
          · rintro ⟨u, rfl⟩
            cases u with
            | nil =>
              obtain ⟨n, hn⟩ := (hN.halts_iff []).mp hw
              exact absurd hn (hrd [] n rfl)
            | cons x u =>
              cases x
              · exact .inl ⟨u, by simp⟩
              · exact .inr ⟨u, by simp⟩

/-! ## The program text -/

/-- After `%`, the data starts empty. -/
theorem feed_finish_data {s t : PState} {c : Code} (h : feed s c = some t) {P : Program}
    {d : List Bool} (hf : t.finish = some (P, d)) : d = [] := by
  unfold PState.finish at hf
  split at hf
  · next bits hm =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    rw [← hf.2]
    have hst : ∀ {s1 : PState}, s1.start c = some t → bits = [] := fun hs1 => by
      rcases PState.start_cases hs1 with rfl | ⟨op, rfl⟩
      · simp only at hm; cases hm; rfl
      · simp at hm
    rcases feed_cases h with ⟨-, hs⟩ | ⟨op, args, tok, -, ⟨s1, -, hs⟩ | ⟨-, hm'⟩⟩
    · exact hst hs
    · exact hst hs
    · exact absurd hm (feed_ops_mode hm' bits)
  · cases hf

theorem Code.toBits_inj {c c' : Code} (h : c.toBits = c'.toBits) : c = c' := by
  revert c c'
  decide

theorem prefix_codes_disjoint {p w : Word} {c c' : Code} (h : p ++ c.toBits <+: w)
    (h' : p ++ c'.toBits <+: w) : c = c' := by
  have hl : (p ++ c.toBits).length = (p ++ c'.toBits).length := by
    simp [Code.toBits_length]
  have := (List.prefix_of_prefix_length_le h h' (Nat.le_of_eq hl)).eq_of_length hl
  exact Code.toBits_inj (List.append_cancel_left this)

theorem foldl_spec {maxLen : Nat} (f : Counts → Code → Counts) (W : Code → Word → Prop)
    (hf : ∀ acc c, acc.halts.size = maxLen + 1 → acc.unknown.size = maxLen + 1 →
      Spec maxLen (W c) acc (f acc c))
    (hd : ∀ c c', c ≠ c' → ∀ w, Halts w → W c w → W c' w → False) :
    ∀ l : List Code, l.Nodup → ∀ acc : Counts, acc.halts.size = maxLen + 1 →
      acc.unknown.size = maxLen + 1 → Spec maxLen (fun w => ∃ c ∈ l, W c w) acc (l.foldl f acc)
  | [], _, acc, _, _ => Spec.dead acc fun w hw => by simp at hw
  | c :: l, hl, acc, hs, hu => by
    rw [List.foldl_cons]
    have h1 := hf acc c hs hu
    have h2 := foldl_spec f W hf hd l (List.nodup_cons.mp hl).2 _ (h1.hsize.trans hs)
      (h1.usize.trans hu)
    refine (h1.trans h2 ?_).congr ?_
    · rintro w hw h1 ⟨c', hc', h2⟩
      refine hd c c' ?_ w hw h1 h2
      rintro rfl
      exact (List.nodup_cons.mp hl).1 hc'
    · intro w _
      simp

theorem countText_spec (fuel maxLen : Nat) :
    ∀ b k text s (acc : Counts) (p : Word), OpenText p s → p.length = 4 * k →
      maxLen / 4 = k + b → acc.halts.size = maxLen + 1 → acc.unknown.size = maxLen + 1 →
      Spec maxLen (p <+: ·) acc (countText fuel maxLen b k text s acc)
  | 0, k, text, s, acc, p, ho, hl, hk, _, _ => by
    refine Spec.short acc fun w hw hh => ?_
    obtain ⟨u, rfl⟩ := hw
    have : 4 ≤ u.length := Nat.le_of_not_lt fun h4 => not_halts_partial ho u h4 hh
    simp only [List.length_append]
    omega
  | b + 1, k, text, s, acc, p, ho, hl, hk, hs, hu => by
    rw [countText]
    refine (foldl_spec _ (fun c w => p ++ c.toBits <+: w) ?_ ?_ _ (List.nodup_finRange 16)
      acc hs hu).congr ?_
    · intro acc c hs hu
      have hpc := ho.parse_code c
      cases hf : feed s c with
      | none =>
        rw [hf] at hpc
        refine Spec.dead acc ?_
        rintro w ⟨u, rfl⟩
        exact not_halts_of_parse_none hpc u
      | some s' =>
        rw [hf] at hpc
        simp only
        cases hfin : s'.finish with
        | some x =>
          obtain ⟨P, d⟩ := x
          have hd0 := feed_finish_data hf hfin
          subst hd0
          simp only
          refine countData_spec P fuel _ _ maxLen _ 0 [] 0 _ 0 acc _
            ⟨[], ?_, fun u => ⟨0, rfl, rfl⟩⟩
            (by simp [hl, Code.toBits_length]; omega) (by omega) hs hu
          simp [decode, hpc, hfin]
        | none =>
          simp only
          exact countText_spec fuel maxLen b (k + 1) _ s' acc _ (ho.code hf hfin)
            (by simp [hl, Code.toBits_length]; omega) (by omega) hs hu
    · intro c c' hne w _ h1 h2
      exact hne (prefix_codes_disjoint h1 h2)
    · intro w hw
      constructor
      · rintro ⟨c, -, u, rfl⟩
        exact ⟨_, (List.append_assoc _ _ _).symm⟩
      · rintro ⟨u, rfl⟩
        have h4 : 4 ≤ u.length := Nat.le_of_not_lt fun h4 => not_halts_partial ho u h4 hw
        obtain ⟨c, hc⟩ := exists_code_of_length (u := u.take 4) (by simp; omega)
        refine ⟨c, List.mem_finRange c, u.drop 4, ?_⟩
        rw [hc, List.append_assoc, List.take_append_drop]

/-! ## The counts -/

theorem countU2_spec (R fuel : Nat) :
    Spec R ([] <+: ·) (Counts.empty R) (countU2 R fuel) :=
  countText_spec fuel R (R / 4) 0 [] PState.init _ [] OpenText.init rfl (by omega)
    (by simp [Counts.empty]) (by simp [Counts.empty])

theorem Counts.empty_getD (R k : Nat) : (Counts.empty R).unknown.getD k 0 = 0 := by
  simp only [Counts.empty, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem Counts.empty_getD_halts (R k : Nat) : (Counts.empty R).halts.getD k 0 = 0 := by
  simp only [Counts.empty, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem cnt_all (L : Nat) : cnt ([] <+: ·) L = {w : Word | w.length = L ∧ Halts w}.ncard := by
  unfold cnt
  congr 1
  ext w
  simp

/-- **`countU2` counts the halting words of each length** up to `R` bits, up to the first
length with an undecided run. -/
theorem countU2_exact {R fuel L : Nat} (hL : L ≤ R)
    (hu : ∀ k ≤ L, (countU2 R fuel).unknown.getD k 0 = 0) :
    (countU2 R fuel).halts.getD L 0 = {w : Word | w.length = L ∧ Halts w}.ncard := by
  rw [(countU2_spec R fuel).halts L hL (fun k hk => by rw [hu k hk, Counts.empty_getD]),
    Counts.empty_getD_halts, Nat.zero_add, cnt_all]

theorem countU2_size (R fuel : Nat) :
    (countU2 R fuel).halts.size = R + 1 ∧ (countU2 R fuel).unknown.size = R + 1 := by
  have h := countU2_spec R fuel
  refine ⟨h.hsize.trans ?_, h.usize.trans ?_⟩ <;> simp [Counts.empty]

theorem countU2_unknown_zero {R fuel : Nat} (h : (countU2 R fuel).unknown.all (· == 0) = true)
    (k : Nat) : (countU2 R fuel).unknown.getD k 0 = 0 := by
  rw [Array.all_eq_true'] at h
  simp only [Array.getD_eq_getD_getElem?]
  cases hk : (countU2 R fuel).unknown[k]? with
  | none => rfl
  | some v =>
    have := h v (Array.mem_of_getElem? hk)
    simpa using this

/-- **`countU2` counts the halting words of each length**, when it reports no undecided run:
its `halts` lists the number of halting words of each length from 0 to `R` bits. -/
theorem countU2_halts {R fuel : Nat} (h : (countU2 R fuel).unknown.all (· == 0) = true) :
    (countU2 R fuel).halts.toList =
      (List.range (R + 1)).map fun L => {w : Word | w.length = L ∧ Halts w}.ncard := by
  apply List.ext_getElem
  · simp [(countU2_size R fuel).1]
  · intro L h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [Array.length_toList] at h1
    rw [List.getElem_map, List.getElem_range, Array.getElem_toList,
      ← countU2_exact (fuel := fuel) (by omega) fun k _ => countU2_unknown_zero h k,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some]

theorem Counts.unknown_of_lt_exactBelow {r : Counts} {L : Nat} (h : L < r.exactBelow) {k : Nat}
    (hk : k ≤ L) : r.unknown.getD k 0 = 0 := by
  unfold Counts.exactBelow at h
  simp only [Array.getD_eq_getD_getElem?]
  cases hf : r.unknown.toList.findIdx? (· ≠ 0) with
  | none =>
    rw [List.findIdx?_eq_none_iff] at hf
    cases hk' : r.unknown[k]? with
    | none => rfl
    | some v =>
      have := hf v (by simpa using Array.mem_of_getElem? hk')
      simpa using this
  | some i =>
    rw [hf, Option.getD_some] at h
    rw [List.findIdx?_eq_some_iff_getElem] at hf
    obtain ⟨hi, -, hj⟩ := hf
    have hkl : k < r.unknown.size := by simp at hi; omega
    have := hj k (by omega)
    simp only [Array.getElem_toList, decide_eq_true_eq, not_not] at this
    rw [Array.getElem?_eq_getElem hkl, Option.getD_some, this]

/-- **`countU2` counts the halting words of every length below `exactBelow`**, the first length
with an undecided run (what `omega u2-table` prints as exact). -/
theorem countU2_exactBelow {R fuel L : Nat} (hL : L ≤ R) (h : L < (countU2 R fuel).exactBelow) :
    (countU2 R fuel).halts.getD L 0 = {w : Word | w.length = L ∧ Halts w}.ncard :=
  countU2_exact hL fun _ hk => Counts.unknown_of_lt_exactBelow h hk

/-- **`maxEqs` is the most executions of `=` in a halting run** of up to `L` bits, when no run
of up to `L` bits is undecided: every halting word of up to `L` bits executes `=` at most
`maxEqs` times, and some halting word of up to `R` bits exactly `maxEqs` times. -/
theorem countU2_maxEqs {R fuel L : Nat} (hL : L ≤ R)
    (hu : ∀ k ≤ L, (countU2 R fuel).unknown.getD k 0 = 0) :
    (∀ w e, w.length ≤ L → HaltEqs w e → e ≤ (countU2 R fuel).maxEqs) ∧
      ((countU2 R fuel).maxEqs = 0 ∨
        ∃ w, w.length ≤ R ∧ HaltEqs w (countU2 R fuel).maxEqs) := by
  have h := countU2_spec R fuel
  refine ⟨fun w e hw he => h.bound L hL (fun k hk => by rw [hu k hk, Counts.empty_getD]) w e
    (List.nil_prefix) hw he, ?_⟩
  rcases h.att with h1 | ⟨w, -, hl, he⟩
  · exact .inl h1
  · exact .inr ⟨w, hl, he⟩

end Chaitin.U2
