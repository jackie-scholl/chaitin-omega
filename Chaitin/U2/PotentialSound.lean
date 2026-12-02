module

public import Chaitin.U2.ExploreSound
public import Chaitin.U2.FeedFacts
public import Chaitin.U2.LowPot

/-!
# Soundness of the potential bound on unfinished U2 text

`tailOf_le_pot`: if `parse p = some ⟨s, 0, 0⟩` in program text, then
`tail p · potD ≤ 2^{-|p|} · pot s`, where `pot` is `PotTable.potIf tb tb.ok` for any table `tb`.
For a table that passes `PotTable.ok` this is the per-key bound of `Chaitin.U2.Potential`;
otherwise `pot = potD` and it is `tailOf_le_weight`. The proof is by induction on a length
cutoff: below it, the mass splits over the next symbol (`tailOf_eq_codes`), and `feed_key`
(`Chaitin.U2.FeedFacts`, on the well-formed states that parses reach) transfers the inequality
that `PotTable.ok` checks on the keys to the parser's actual states.

The combined explorer uses it as `Chaitin.U2.u2Pot_sound`. The indices of keys come first: a
state's index is its key's (`PState.kidx_key`), and the key with index `i` is `PState.ofIdx i`
(`PState.ofIdx_kidx`).
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

open InformationTheory (IsPrefixFree)

/-! ## Indices of keys -/

theorem Tok.idx_key (tok : Tok) : tok.key.idx = tok.idx := by cases tok <;> rfl

theorem Mode.idx_key (m : Mode) : m.key.idx = m.idx := by
  cases m with
  | idle => rfl
  | data => rfl
  | ops op args tok => simp [Mode.key, Mode.idx, Tok.idx_key]

theorem PState.kidx_key (s : PState) : s.key.kidx = s.kidx := by
  simp [PState.kidx, PState.key, Mode.idx_key]

theorem Tok.ofIdx_idx {tok : Tok} {t : Nat} (h : tok.idx = some t) :
    t < toksPerSlot ∧ Tok.ofIdx t = tok.key := by
  cases tok with
  | none =>
    simp only [Tok.idx, Option.some.injEq] at h; subst h; simp [Tok.ofIdx, Tok.key, toksPerSlot]
  | name v =>
    simp only [Tok.idx] at h
    split at h
    · next hv =>
      simp only [Option.some.injEq] at h; subst h
      refine ⟨by simp [toksPerSlot]; omega, ?_⟩
      simp [Tok.ofIdx, Tok.key, show v + 1 ≤ 10 by omega]
    · cases h
  | num n z =>
    simp only [Tok.idx, Option.some.injEq] at h; subst h
    cases z <;> simp [Tok.ofIdx, Tok.key, toksPerSlot]

theorem Op.ofIdx_idx (op : Op) : Op.ofIdx op.idx = op := by cases op <;> rfl

theorem Op.idx_lt (op : Op) : op.idx < 4 := by cases op <;> simp [Op.idx]

theorem Mode.ofIdx_idx {m : Mode} {j : Nat} (h : m.idx = some j) :
    j < modesPerRegs ∧ Mode.ofIdx j = m.key := by
  cases m with
  | idle =>
    simp only [Mode.idx, Option.some.injEq] at h; subst h; simp [Mode.ofIdx, Mode.key, modesPerRegs]
  | data => simp [Mode.idx] at h
  | ops op args tok =>
    simp only [Mode.idx] at h
    split at h
    · next hl =>
      cases ht : tok.idx with
      | none => rw [ht] at h; cases h
      | some t =>
        rw [ht] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨htl, hto⟩ := Tok.ofIdx_idx ht
        have ho := op.idx_lt
        refine ⟨by simp only [modesPerRegs]; simp only [toksPerSlot] at htl ⊢; omega, ?_⟩
        obtain ⟨e1, e2, e3⟩ := mixed_radix (a := op.idx) (hb := show args.length < 3 by omega) htl
        have hj : 1 + (op.idx * 3 + args.length) * toksPerSlot + t - 1 =
            (op.idx * 3 + args.length) * toksPerSlot + t := by omega
        rw [Mode.ofIdx, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hj, e1, e2, e3,
          Op.ofIdx_idx, hto]
        rfl
    · cases h

/-- The key with index `i` is `PState.ofIdx i`. -/
theorem PState.ofIdx_kidx {s : PState} {i : Nat} (h : s.kidx = some i) :
    i < keyCount ∧ PState.ofIdx i = s.key := by
  unfold PState.kidx at h
  split at h
  · next hn =>
    cases hm : s.mode.idx with
    | none => rw [hm] at h; cases h
    | some j =>
      rw [hm] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨hj, hk⟩ := Mode.ofIdx_idx hm
      have hM : 0 < modesPerRegs := Nat.zero_lt_of_lt hj
      refine ⟨?_, ?_⟩
      · calc s.nregs * modesPerRegs + j < (s.nregs + 1) * modesPerRegs := by
              rw [Nat.succ_mul]; omega
          _ ≤ keyCount := Nat.mul_le_mul_right _ (by omega)
      · rw [PState.ofIdx, Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hj, Nat.add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hj, hk]
        rfl
  · cases h

theorem PotTable.potT_key (tb : PotTable) (s : PState) : tb.potT s.key = tb.potT s := by
  simp [PotTable.potT, PState.kidx_key]

theorem PotTable.potT_data (tb : PotTable) {s : PState} {bits : List Bool}
    (h : s.mode = .data bits) : tb.potT s = potD := by
  simp [PotTable.potT, PState.kidx, h, Mode.idx]

/-- A state with an index has its key in `allKeys`, where `PotTable.ok` checks it. -/
theorem PState.key_mem {s : PState} {i : Nat} (h : s.kidx = some i) : s.key ∈ allKeys := by
  unfold PState.kidx at h
  split at h
  · next hn =>
    simp only [allKeys, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨s.nregs, by omega, s.mode.key, ?_, rfl⟩
    cases hm : s.mode with
    | idle => simp [allModes, Mode.key]
    | data b => simp [hm, Mode.idx] at h
    | ops op args tok =>
      rw [hm] at h
      simp only [Mode.idx] at h
      split at h
      · next hl =>
        simp only [allModes, Mode.key, List.mem_cons, reduceCtorEq, List.mem_flatMap,
          List.mem_map, List.mem_range, false_or]
        refine ⟨op, by cases op <;> simp [allOps], args.length, by omega, tok.key, ?_, rfl⟩
        cases tok with
        | none => simp [allToks, Tok.key]
        | name v =>
          simp only [Tok.idx] at h
          split at h
          · simp [allToks, Tok.key]; omega
          · simp at h
        | num k z => cases z <;> simp [allToks, Tok.key]
      · simp at h
  · cases h

/-! ## One symbol of the potential -/

/-- The bound after a symbol accepted at `s`, or `0`. -/
def PotTable.after (tb : PotTable) (s : PState) (c : Code) : Nat :=
  match feed s c with
  | none => 0
  | some s' => tb.potT s'

theorem PotTable.after_le_key (tb : PotTable) {s : PState} (hs : s.WF) (c : Code) :
    tb.after s c ≤ tb.after s.key c := by
  unfold PotTable.after
  cases hf : feed s c with
  | none => simp
  | some s' =>
    obtain ⟨t, ht, hkey⟩ := feed_key hs hf
    simp only [ht]
    rw [← tb.potT_key s', ← hkey, tb.potT_key]

theorem PotTable.next_eq (tb : PotTable) (s : PState) :
    tb.next s = (List.finRange 16).foldr (init := 0) fun c acc => tb.after s c + acc := rfl

/-- `PotTable.ok` at the key of `s`, transferred to `s`. -/
theorem PotTable.next_le (tb : PotTable) (hok : tb.ok = true) {s : PState} (hs : s.WF) {i : Nat}
    (h : s.kidx = some i) : tb.next s ≤ 16 * tb.potT s := by
  have hk := List.all_eq_true.mp hok _ (PState.key_mem h)
  simp only [decide_eq_true_eq] at hk
  calc tb.next s ≤ tb.next s.key := by
        rw [tb.next_eq, tb.next_eq]; exact foldr_mono _ (tb.after_le_key hs)
    _ ≤ 16 * tb.potT s.key := hk
    _ = 16 * tb.potT s := by rw [tb.potT_key]

/-! ## The bound -/

/-- The halting words of at most `m` bits. -/
def HaltsWithin (m : Nat) (w : Word) : Prop := Halts w ∧ w.length ≤ m

theorem haltsWithin_prefixFree (m : Nat) : IsPrefixFree {w | HaltsWithin m w} :=
  isPrefixFree_iff.2 fun u v hu hv => isPrefixFree_iff.1 halts_prefixFree u v hu.1 hv.1

theorem tailOf_within_le_potT (tb : PotTable) (hok : tb.ok = true) :
    ∀ k p s m, OpenText p s → m < p.length + 4 * k →
      tailOf (HaltsWithin m) p * potD ≤ weight p * tb.potT s := by
  intro k
  induction k with
  | zero =>
    intro p s m _ hlen
    rw [tailOf_of_dead (fun u hu => by have := hu.2; simp at this; omega)]
    simp
  | succ k ih =>
    intro p s m ho hlen
    cases hk : s.kidx with
    | none =>
      simp only [PotTable.potT, hk]
      gcongr
      exact tailOf_le_weight (haltsWithin_prefixFree m) p
    | some i =>
      refine tailOf_mul_le_of_codes (fun c => (tb.after s c : ℝ≥0∞))
        (tailOf_eq_codes_of (fun _ h => h.1) ho) (fun c => ?_) ?_
      · have hpc := ho.parse_code c
        unfold PotTable.after
        cases hf : feed s c with
        | none =>
          rw [hf] at hpc
          rw [tailOf_of_dead (fun u hu => not_halts_of_parse_none hpc u hu.1)]
          simp
        | some s' =>
          rw [hf] at hpc
          simp only
          by_cases hd : ∃ bits, s'.mode = .data bits
          · obtain ⟨bits, hb⟩ := hd
            rw [tb.potT_data hb]
            gcongr
            exact tailOf_le_weight (haltsWithin_prefixFree m) _
          · simp only [not_exists] at hd
            exact ih _ _ _ ⟨by simpa using hpc, hd⟩ (by simp [Code.toBits_length]; omega)
      · rw [← cast_foldr, ← tb.next_eq]
        exact_mod_cast tb.next_le hok (parse_wf ho.parse_eq) hk

/-- **The potential bound** for a table that passes `PotTable.ok`. -/
theorem tailOf_le_potT (tb : PotTable) (hok : tb.ok = true) {p : Word} {s : PState}
    (ho : OpenText p s) :
    tailOf Halts p * potD ≤ weight p * tb.potT s := by
  classical
  rw [tailOf, ← ENNReal.tsum_mul_right]
  simp_rw [ite_mul, zero_mul]
  refine tsum_le_of_length_le fun n => ?_
  have := tailOf_within_le_potT tb hok (n + 1) p s (p.length + n) ho (by omega)
  rw [tailOf, ← ENNReal.tsum_mul_right] at this
  simp_rw [ite_mul, zero_mul] at this
  refine le_of_eq_of_le (tsum_congr fun u => ?_) this
  simp [HaltsWithin]

/-- **The potential bound.** For any table, the words extending a text prefix `p` at a symbol
boundary weigh at most `2^{-|p|} · pot s / potD`, where `s` is the parser state of `p`. -/
theorem tailOf_le_pot (tb : PotTable) {p : Word} {s : PState} (ho : OpenText p s) :
    tailOf Halts p * potD ≤ weight p * tb.potIf tb.ok s := by
  unfold PotTable.potIf
  split
  · next hok => exact tailOf_le_potT tb hok ho
  · gcongr
    exact tailOf_le_weight halts_prefixFree p

/-- `pot` bounds the mass below open text from above, in units of `1 / potD` of its weight. -/
def Pot.UpperSound (pot : PState → Nat) : Prop :=
  ∀ p s, OpenText p s → tailOf Halts p * potD ≤ weight p * pot s

/-- `potL` bounds the mass below open text from below, in units of `1 / potD` of its weight. -/
def Pot.LowerSound (potL : PState → Nat) : Prop :=
  ∀ p s, OpenText p s → weight p * potL s ≤ tailOf Halts p * potD

end Chaitin.U2
