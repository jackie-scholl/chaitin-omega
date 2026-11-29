import Chaitin.U2.Bounds
import Chaitin.U2.Potential

/-!
# Soundness of the potential bound on unfinished U2 text

`tailOf_le_pot`: if `parse p = some ⟨s, 0, 0⟩` in program text, then
`tail p · potD ≤ 2^{-|p|} · pot s`, where `pot` is `PotTable.potIf tb tb.ok` for any table `tb`.
For a table that passes `PotTable.ok` this is the per-key bound of `Chaitin.U2.Potential`;
otherwise `pot = potD` and it is `tailOf_le_weight`. The proof is by induction on a length
cutoff: below it, the mass splits over the next symbol (`tailOf_eq_codes`), and `feed_key`
transfers the inequality that `PotTable.ok` checks on the keys to the parser's actual states.

`omega2_bounds_potK` turns `u2BoundsPotK fuel r k = (lo, hi)` into
`lo / 2^(r+k) ≤ Ω_U2 ≤ hi / 2^(r+k)` (`omega2_bounds_potK_with` for any cap and budget of
`deadFrom`), and `omega2_bounds_pot` is the case `k = 0`. They apply `exploreTP_sound`
(`Chaitin.U2.Bounds`) with `D = potD`.
-/

open scoped ENNReal

namespace Chaitin.U2

/-! ## `feed` on keys -/

theorem finishTok_key {n : Nat} {tok : Tok} {a : Arg} {n' : Nat}
    (h : finishTok n tok = some (a, n')) :
    ∃ a', finishTok n tok.key = some (a', n') ∧ (∀ r, a = .reg r → a' = .reg r) ∧
      (∀ k, a = .const k → ∃ m, a' = .const m) := by
  cases tok with
  | none => simp [finishTok] at h
  | name v =>
    simp only [finishTok, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Tok.key, finishTok]
  | num k z =>
    simp only [finishTok, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Tok.key, finishTok]

/-- An instruction that builds on a state also builds on its key. -/
theorem build_key {op : Op} {args : List Arg} {a a' : Arg} {i : Instr}
    (h : op.build (args ++ [a]) = some i) (hr : ∀ r, a = .reg r → a' = .reg r)
    (hn : ∀ k, a = .const k → ∃ m, a' = .const m) :
    ∃ i', op.build (List.replicate args.length (.reg 0) ++ [a']) = some i' := by
  rcases args with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩ <;>
    cases op <;> (try cases a1) <;> (try cases a2) <;> cases a <;>
    simp [Op.build] at h <;>
    first
    | (obtain ⟨m, rfl⟩ := hn _ rfl; simp [Op.build])
    | (rw [hr _ rfl]; simp [Op.build])

theorem start_key {s t : PState} (h : s.nregs = t.nregs) (c : Code) :
    (s.start c).map PState.key = (t.start c).map PState.key := by
  unfold PState.start
  split
  · simp [PState.key, Mode.key, h]
  · cases opOf c <;> simp [PState.key, Mode.key, h]

theorem close_key {s s1 : PState} {op : Op} {args : List Arg} {tok : Tok}
    (hm : s.mode = .ops op args tok) (h : s.close = some s1) :
    ∃ t1, s.key.close = some t1 ∧ t1.nregs = s1.nregs := by
  unfold PState.close at h ⊢
  have hk : s.key.mode = .ops op (List.replicate args.length (.reg 0)) tok.key := by
    simp [PState.key, hm, Mode.key]
  rw [hm] at h
  rw [hk]
  dsimp only at h ⊢
  cases ha : finishTok s.nregs tok with
  | none => simp [ha] at h
  | some x =>
    obtain ⟨a, n⟩ := x
    rw [ha] at h
    cases hb : op.build (args ++ [a]) with
    | none => simp [hb] at h
    | some i =>
      simp [hb] at h
      subst h
      obtain ⟨a', ha', hr, hn⟩ := finishTok_key ha
      obtain ⟨i', hi'⟩ := build_key hb hr hn
      have : s.key.nregs = s.nregs := rfl
      simp [this, ha', hi']

/-- Whatever `feed` accepts on a state, it accepts on the state's key, with the same key
afterwards. -/
theorem feed_key {s s' : PState} {c : Code} (h : feed s c = some s') :
    ∃ t, feed s.key c = some t ∧ t.key = s'.key := by
  have hnr : s.key.nregs = s.nregs := rfl
  rcases hm : s.mode with _ | ⟨op, args, tok⟩ | bits
  · have hk : s.key.mode = .idle := by simp [PState.key, hm, Mode.key]
    unfold feed at h ⊢
    rw [hm] at h; rw [hk]
    simp only at h ⊢
    have := start_key hnr.symm c
    rw [h] at this
    cases ht : s.key.start c with
    | none => rw [ht] at this; cases this
    | some t => rw [ht] at this; exact ⟨t, rfl, (Option.some.inj this).symm⟩
  · have hk : s.key.mode = .ops op (List.replicate args.length (.reg 0)) tok.key := by
      simp [PState.key, hm, Mode.key]
    unfold feed at h ⊢
    rw [hm] at h; rw [hk]
    simp only [List.length_replicate, hnr] at h ⊢
    by_cases hl : c.val < 8
    · simp only [hl, ↓reduceIte] at h ⊢
      cases tok with
      | num k z => simp at h
      | none =>
        simp only [Tok.key] at h ⊢
        split at h
        · cases h; simp_all [PState.key, Mode.key, Tok.key]
        · cases h
      | name v =>
        simp only [Tok.key] at h ⊢
        split at h
        · cases h; simp_all [PState.key, Mode.key, Tok.key]
        · cases h
    simp only [hl, ↓reduceIte] at h ⊢
    by_cases hd : c.val = 14 ∨ c.val = 15
    · simp only [hd, ↓reduceIte] at h ⊢
      split at h
      · cases h
      · next hc =>
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        cases tok with
        | name v => simp at h
        | none =>
          cases h; simp_all [PState.key, Mode.key, Tok.key]
        | num k z =>
          simp only [Tok.key] at h ⊢
          split at h
          · cases h
          · next hz =>
            cases h
            simp_all [PState.key, Mode.key, Tok.key]
    simp only [hd, ↓reduceIte] at h ⊢
    by_cases hc : c.val = 9
    · simp only [hc, ↓reduceIte] at h ⊢
      cases ha : finishTok s.nregs tok with
      | none => simp [ha] at h
      | some x =>
        obtain ⟨a, n⟩ := x
        obtain ⟨a', ha', -, -⟩ := finishTok_key ha
        rw [ha] at h
        rw [ha']
        simp only at h ⊢
        split at h
        · next hlt =>
          cases h
          simp_all [PState.key, Mode.key, Tok.key]
        · cases h
    · simp only [hc, ↓reduceIte] at h ⊢
      cases hcl : s.close with
      | none => simp [hcl] at h
      | some s1 =>
        obtain ⟨t1, ht1, hn1⟩ := close_key hm hcl
        simp only [hcl, Option.bind_eq_bind, Option.bind_some] at h
        simp only [ht1, Option.bind_eq_bind, Option.bind_some]
        have := start_key hn1 c
        rw [h] at this
        cases ht : t1.start c with
        | none => rw [ht] at this; cases this
        | some t => rw [ht] at this; exact ⟨t, rfl, Option.some.inj this⟩
  · simp [feed, hm] at h

/-! ## Indices of keys -/

theorem Tok.idx_key (tok : Tok) : tok.key.idx = tok.idx := by cases tok <;> rfl

theorem Mode.idx_key (m : Mode) : m.key.idx = m.idx := by
  cases m with
  | idle => rfl
  | data => rfl
  | ops op args tok => simp [Mode.key, Mode.idx, Tok.idx_key]

theorem PState.kidx_key (s : PState) : s.key.kidx = s.kidx := by
  simp [PState.kidx, PState.key, Mode.idx_key]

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

theorem foldr_mono (l : List Code) {f g : Code → Nat} (h : ∀ c, f c ≤ g c) :
    (l.foldr (init := 0) fun c acc => f c + acc) ≤ l.foldr (init := 0) fun c acc => g c + acc := by
  induction l with
  | nil => simp
  | cons c l ih => simp only [List.foldr_cons]; exact Nat.add_le_add (h c) ih

/-- The bound after a symbol accepted at `s`, or `0`. -/
def PotTable.after (tb : PotTable) (s : PState) (c : Code) : Nat :=
  match feed s c with
  | none => 0
  | some s' => tb.potT s'

theorem PotTable.after_le_key (tb : PotTable) (s : PState) (c : Code) :
    tb.after s c ≤ tb.after s.key c := by
  unfold PotTable.after
  cases hf : feed s c with
  | none => simp
  | some s' =>
    obtain ⟨t, ht, hkey⟩ := feed_key hf
    simp only [ht]
    rw [← tb.potT_key s', ← hkey, tb.potT_key]

theorem PotTable.next_eq (tb : PotTable) (s : PState) :
    tb.next s = (List.finRange 16).foldr (init := 0) fun c acc => tb.after s c + acc := rfl

/-- `PotTable.ok` at the key of `s`, transferred to `s`. -/
theorem PotTable.next_le (tb : PotTable) (hok : tb.ok = true) {s : PState} {i : Nat}
    (h : s.kidx = some i) : tb.next s ≤ 16 * tb.potT s := by
  have hk := List.all_eq_true.mp hok _ (PState.key_mem h)
  simp only [decide_eq_true_eq] at hk
  calc tb.next s ≤ tb.next s.key := by
        rw [tb.next_eq, tb.next_eq]; exact foldr_mono _ (tb.after_le_key s)
    _ ≤ 16 * tb.potT s.key := hk
    _ = 16 * tb.potT s := by rw [tb.potT_key]

/-! ## The bound -/

/-- The halting words of at most `m` bits. -/
def HaltsWithin (m : Nat) (w : Word) : Prop := Halts w ∧ w.length ≤ m

theorem haltsWithin_prefixFree (m : Nat) : PrefixFree (HaltsWithin m) :=
  fun u v hu hv => halts_prefixFree u v hu.1 hv.1

theorem tailOf_within_eq_codes {p : Word} {s : PState} (hp : parse p = some ⟨s, 0, 0⟩)
    (hm : ∀ bits, s.mode ≠ .data bits) (m : Nat) :
    tailOf (HaltsWithin m) p =
      ((List.finRange 16).map fun c => tailOf (HaltsWithin m) (p ++ Code.toBits c)).sum := by
  rw [tailOf_eq_bitStrings _ 4 p (fun v hv h => not_halts_partial hp hm v hv h.1),
    bitStrings_four, List.map_map]
  rfl

theorem weight_append_code (p : Word) (c : Code) :
    weight (p ++ c.toBits) = weight p * 2⁻¹ ^ 4 := by
  rw [weight_append, weight, weight, toBits_length]

theorem tailOf_within_le_potT (tb : PotTable) (hok : tb.ok = true) :
    ∀ k p s m, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
      m < p.length + 4 * k → tailOf (HaltsWithin m) p * potD ≤ weight p * tb.potT s := by
  intro k
  induction k with
  | zero =>
    intro p s m _ _ hlen
    rw [tailOf_of_dead (fun u hu => by have := hu.2; simp at this; omega)]
    simp
  | succ k ih =>
    intro p s m hp hmode hlen
    cases hk : s.kidx with
    | none =>
      simp only [PotTable.potT, hk]
      gcongr
      exact tailOf_le_weight (haltsWithin_prefixFree m) p
    | some i =>
      have hc : ∀ c : Code, tailOf (HaltsWithin m) (p ++ c.toBits) * potD ≤
          weight p * 2⁻¹ ^ 4 * (tb.after s c : ℝ≥0∞) := by
        intro c
        have hpc : parse (p ++ c.toBits) = (feed s c).map (⟨·, 0, 0⟩) := by
          rw [parse_append, hp, Option.bind_some, parse_toBits hmode]
        unfold PotTable.after
        cases hf : feed s c with
        | none =>
          rw [hf] at hpc
          rw [tailOf_of_dead (fun u hu => not_halts_of_parse_none hpc u hu.1)]
          simp
        | some s' =>
          rw [hf] at hpc
          simp only
          rw [← weight_append_code]
          by_cases hd : ∃ bits, s'.mode = .data bits
          · obtain ⟨bits, hb⟩ := hd
            rw [tb.potT_data hb]
            gcongr
            exact tailOf_le_weight (haltsWithin_prefixFree m) _
          · simp only [not_exists] at hd
            exact ih _ _ _ (by simpa using hpc) hd (by simp [toBits_length]; omega)
      rw [tailOf_within_eq_codes hp hmode, ← List.sum_map_mul_right]
      have h16 : (2 : ℝ≥0∞)⁻¹ ^ 4 * 16 = 1 := by
        rw [show (16 : ℝ≥0∞) = 2 ^ 4 by norm_num, mul_comm]; exact pow_mul_inv_pow 4
      calc _ ≤ ((List.finRange 16).map fun c => weight p * 2⁻¹ ^ 4 * (tb.after s c : ℝ≥0∞)).sum :=
            List.sum_le_sum fun c _ => hc c
        _ = weight p * 2⁻¹ ^ 4 * (tb.next s : ℝ≥0∞) := by
            rw [List.sum_map_mul_left, tb.next_eq, cast_foldr]
        _ ≤ weight p * 2⁻¹ ^ 4 * ((16 * tb.potT s : Nat) : ℝ≥0∞) := by
            gcongr; exact tb.next_le hok hk
        _ = weight p * tb.potT s := by
            push_cast
            rw [mul_assoc (weight p), ← mul_assoc _ 16, h16, one_mul]

/-- **The potential bound** for a table that passes `PotTable.ok`. -/
theorem tailOf_le_potT (tb : PotTable) (hok : tb.ok = true) {p : Word} {s : PState}
    (hp : parse p = some ⟨s, 0, 0⟩) (hm : ∀ bits, s.mode ≠ .data bits) :
    tailOf Halts p * potD ≤ weight p * tb.potT s := by
  classical
  rw [tailOf, ← ENNReal.tsum_mul_right]
  simp_rw [ite_mul, zero_mul]
  refine tsum_le_of_length_le fun n => ?_
  have := tailOf_within_le_potT tb hok (n + 1) p s (p.length + n) hp hm (by omega)
  rw [tailOf, ← ENNReal.tsum_mul_right] at this
  simp_rw [ite_mul, zero_mul] at this
  refine le_of_eq_of_le (tsum_congr fun u => ?_) this
  simp [HaltsWithin]

/-- **The potential bound.** For any table, the words extending a text prefix `p` at a symbol
boundary weigh at most `2^{-|p|} · pot s / potD`, where `s` is the parser state of `p`. -/
theorem tailOf_le_pot (tb : PotTable) {p : Word} {s : PState}
    (hp : parse p = some ⟨s, 0, 0⟩) (hm : ∀ bits, s.mode ≠ .data bits) :
    tailOf Halts p * potD ≤ weight p * tb.potIf tb.ok s := by
  unfold PotTable.potIf
  split
  · next hok => exact tailOf_le_potT tb hok hp hm
  · gcongr
    exact tailOf_le_weight halts_prefixFree p

/-! ## The explorer with the potential -/

/-- **Bounds on `Ω_U2` with the potential**, the check for unreachable `%` capped at `T` and
searching for at most `budget` steps, and a data margin of `k` bits:
`lo / 2^(r+k) ≤ Ω_U2 ≤ hi / 2^(r+k)`. -/
theorem omega2_bounds_potK_with (T budget fuel r k lo hi : Nat)
    (h : u2BoundsPotWith T budget fuel r k = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ (r + k) ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ (r + k) := by
  simp only [u2BoundsPotWith, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact omega2_bounds_potOf deadFrom_check_sound fuel r k (by simp [potD])
    (fun _ _ hp hm => tailOf_le_pot (mkPotTable potRounds) hp hm)

/-- **Bounds on `Ω_U2` with the potential**, the check for unreachable `%` and a data margin of
`k` bits: `lo / 2^(r+k) ≤ Ω_U2 ≤ hi / 2^(r+k)`. -/
theorem omega2_bounds_potK (fuel r k lo hi : Nat) (h : u2BoundsPotK fuel r k = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ (r + k) ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ (r + k) :=
  omega2_bounds_potK_with deadCap deadBudget fuel r k lo hi h

/-- **Bounds on `Ω_U2` with the potential** and the check for unreachable `%`:
`lo / 2^r ≤ Ω_U2 ≤ hi / 2^r`. -/
theorem omega2_bounds_pot (fuel r lo hi : Nat) (h : u2BoundsPot fuel r = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ r :=
  omega2_bounds_potK fuel r 0 lo hi h

end Chaitin.U2
