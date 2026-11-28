import Chaitin.Deciders
import Chaitin.Tail

/-!
# Soundness of the explorer, and the certified bounds on Ω

`exploreC` (in `Chaitin.Potential`) reads a whole character at a boundary in program text. Its
soundness rests on splitting `tail p` over the next 7 bits (`tail_eq_chars`): at a character
boundary in program text, `tail p` is the sum of `tail (p ++ c.toBits)` over the alphabet
characters `c`, because no word that ends inside the character halts and the other 80
characters are rejected. `parse_char` shows that `parse` reads the 7 bits of `c` exactly as
`feed` reads `c`, and `charsFor_eq` that the candidates the explorer tries include every
character the parser accepts. `exploreC_sound` is then an induction on the bit budget; between
boundaries, and in data mode, it splits `tail p` over the next bit (`tail_eq`).

With `keep = false` the explorer doesn't build the words, only the parser states; that is sound
for classifiers that ignore the word (`Classifier.StateOnly`), such as `Classifier.base`.

`omega_bounds_of` turns the explorer's result into bounds on Ω for any potential;
`omega_bounds_char` (and `omega_bounds_base` for `Classifier.base`) uses the potential of
`Chaitin.Tail`, and `omega_bounds_plain` the full weight `2^{-|p|}` of every open prefix.
-/

open scoped ENNReal

namespace Chaitin

/-! ## Reading the 7 bits of a character -/

theorem BState.feedBitLazy_of_feedBit {s t : BState} {b : Bool} (h : s.feedBit b = some t) :
    s.feedBitLazy b = some t := by
  by_cases hp : s.InProgram
  · rw [BState.feedBit_prog hp] at h
    rw [BState.feedBitLazy_prog hp]
    split at h
    · next hlt =>
      simp only [hlt, ↓reduceIte]
      split at h
      · exact h
      · simp at h
    · next hge => simp only [hge, ↓reduceIte]; exact h
  · simp only [BState.InProgram, ne_eq, not_forall, not_not] at hp
    obtain ⟨bits, hb⟩ := hp
    unfold BState.feedBit at h
    unfold BState.feedBitLazy
    rw [hb] at h ⊢
    exact h

theorem foldlM_lazy_of_eager : ∀ (w : Word) (s t : BState),
    w.foldlM BState.feedBit s = some t → w.foldlM BState.feedBitLazy s = some t := by
  intro w
  induction w with
  | nil => intro s t h; simpa using h
  | cons b w ih =>
    intro s t h
    simp only [List.foldlM_cons] at h ⊢
    cases h1 : s.feedBit b with
    | none => simp [h1] at h
    | some s1 =>
      rw [h1] at h
      rw [BState.feedBitLazy_of_feedBit h1]
      exact ih s1 t h

theorem foldlM_eager_of_lazy : ∀ (w : Word) (s t : BState),
    w.foldlM BState.feedBitLazy s = some t → ¬ t.Doomed → w.foldlM BState.feedBit s = some t := by
  intro w
  induction w with
  | nil => intro s t h _; simpa using h
  | cons b w ih =>
    intro s t h hd
    simp only [List.foldlM_cons] at h ⊢
    cases h1 : s.feedBitLazy b with
    | none => simp [h1] at h
    | some s1 =>
      rw [h1] at h
      rcases s.feedBitLazy_cases b s1 h1 with he | ⟨-, hs1⟩
      · rw [he]; exact ih s1 t h hd
      · exact absurd (hs1.foldlM w t h) hd

/-- The value of a bit string, most significant bit first. -/
def bitsVal (v : Word) : Nat := v.foldl (fun a b => 2 * a + b.toNat) 0

theorem foldlM_lazy_prog : ∀ (v : Word) (ps : PState) (n acc : Nat),
    (∀ bits, ps.mode ≠ .data bits) → n + v.length < 7 →
    v.foldlM BState.feedBitLazy ⟨ps, n, acc⟩ =
      some ⟨ps, n + v.length, v.foldl (fun a b => 2 * a + b.toNat) acc⟩ := by
  intro v
  induction v with
  | nil => intro ps n acc _ _; simp
  | cons b v ih =>
    intro ps n acc hp hn
    simp only [List.length_cons] at hn
    simp only [List.foldlM_cons, List.length_cons, List.foldl_cons]
    rw [BState.feedBitLazy_prog (s := ⟨ps, n, acc⟩) hp]
    simp only [show n + 1 < 7 by omega, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
    rw [ih ps (n + 1) _ hp (by omega)]
    congr 2
    omega

theorem toBits_val : ∀ c : Code, bitsVal c.toBits = c.val ∧ c.toBits.length = 7 := by decide

theorem foldlM_lazy_char (ps : PState) (hp : ∀ bits, ps.mode ≠ .data bits) (c : Code) :
    c.toBits.foldlM BState.feedBitLazy ⟨ps, 0, 0⟩ = (feed ps c).map (⟨·, 0, 0⟩) := by
  obtain ⟨hv, hl⟩ := toBits_val c
  have hne : c.toBits ≠ [] := by intro h; rw [h] at hl; simp at hl
  obtain ⟨u, b, hu⟩ : ∃ u b, c.toBits = u ++ [b] :=
    ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
  have hul : u.length = 6 := by rw [hu] at hl; simpa using hl
  have hval : 2 * u.foldl (fun a b => 2 * a + b.toNat) 0 + b.toNat = c.val := by
    rw [← hv, bitsVal, hu, List.foldl_append]; rfl
  rw [hu, List.foldlM_append, foldlM_lazy_prog u ps 0 0 hp (by omega)]
  simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, hul,
    zero_add]
  rw [BState.feedBitLazy_prog (s := ⟨ps, 6, _⟩) hp]
  simp only [show ¬ (6 + 1 < 7) by omega, ↓reduceIte, hval, c.isLt, ↓reduceDIte, Fin.eta]
  cases feed ps c <;> rfl

theorem not_doomed_boundary (ps : PState) : ¬ (⟨ps, 0, 0⟩ : BState).Doomed := by
  rintro ⟨-, -, h⟩
  simp only at h
  rw [show viable 0 0 = true by decide] at h
  exact Bool.noConfusion h

/-- At a character boundary in program text, reading the 7 bits of `c` is reading `c`. -/
theorem parse_char {p : Word} {s : BState} (hp : parse p = some s) (hs : s.InProgram)
    (hn : s.n = 0) (c : Code) : parse (p ++ c.toBits) = (feed s.ps c).map (⟨·, 0, 0⟩) := by
  have hwf := parse_wf hp
  obtain ⟨ps, n, acc⟩ := s
  simp only at hn
  subst hn
  have hacc : acc = 0 := by have := hwf.2; simp at this; omega
  subst hacc
  have hl := foldlM_lazy_char ps hs c
  rw [parse_append, hp]
  simp only [Option.bind_some]
  cases he : c.toBits.foldlM BState.feedBit ⟨ps, 0, 0⟩ with
  | some t =>
    have := foldlM_lazy_of_eager _ _ _ he
    rw [hl] at this
    exact this.symm
  | none =>
    cases hf : feed ps c with
    | none => rfl
    | some ps' =>
      have := foldlM_eager_of_lazy _ _ _ (hl.trans (by simp [hf])) (not_doomed_boundary ps')
      rw [he] at this
      simp at this

/-- No word that ends inside the character after a boundary in program text halts. -/
theorem not_halts_inside {p : Word} {s : BState} (hp : parse p = some s) (hs : s.InProgram)
    (hn : s.n = 0) {v : Word} (hv : v.length < 7) : ¬ Halts (p ++ v) := by
  cases h : parse (p ++ v) with
  | none => simpa using not_halts_of_parse_none h []
  | some t =>
    apply not_halts_of_prog h
    rw [parse_append, hp] at h
    simp only [Option.bind_some] at h
    obtain ⟨ps, n, acc⟩ := s
    simp only at hn
    have := foldlM_lazy_of_eager v _ t h
    rw [foldlM_lazy_prog v ps n acc hs (by omega)] at this
    cases this
    exact hs

/-! ## Splitting `tail` over a character -/

/-- Every bit string of length `k`, in lexicographic order. -/
def allWords : Nat → List Word
  | 0 => [[]]
  | k + 1 => (allWords k).map (false :: ·) ++ (allWords k).map (true :: ·)

theorem tail_eq_allWords : ∀ k p, (∀ v : Word, v.length < k → ¬ Halts (p ++ v)) →
    tail p = ((allWords k).map fun v => tail (p ++ v)).sum := by
  intro k
  induction k with
  | zero => intro p _; simp [allWords]
  | succ k ih =>
    intro p h
    rw [tail_eq, ite_eq_right (by simpa using h [] (by simp)), zero_add,
      ih (p ++ [false]) (fun v hv => by simpa using h (false :: v) (by simp; omega)),
      ih (p ++ [true]) (fun v hv => by simpa using h (true :: v) (by simp; omega))]
    simp only [allWords, List.map_append, List.map_map, List.sum_append, Function.comp_def,
      List.append_assoc, List.singleton_append]

theorem allWords_seven : allWords 7 = (List.finRange 128).map Code.toBits := by decide +kernel

theorem sum_map_filter_of_zero {α : Type*} (L : List α) (g : α → Bool) (f : α → ℝ≥0∞)
    (h : ∀ x ∈ L, g x = false → f x = 0) : ((L.filter g).map f).sum = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases hx : g x
    · simp [hx, ih', h x (by simp) hx]
    · simp [hx, ih']

/-- **One character at a time.** At a character boundary in program text, the mass of the
words extending `p` is the sum over the alphabet of the mass of the words extending `p ++ c`. -/
theorem tail_eq_chars {p : Word} {s : BState} (hp : parse p = some s) (hs : s.InProgram)
    (hn : s.n = 0) : tail p = (alphabet.map fun c => tail (p ++ c.toBits)).sum := by
  rw [tail_eq_allWords 7 p (fun v hv => not_halts_inside hp hs hn hv), allWords_seven,
    List.map_map, alphabet, sum_map_filter_of_zero]
  · rfl
  intro c _ hc
  apply tail_of_dead
  have := parse_char hp hs hn c
  rw [feed_eq_none_of_not_isAlpha _ _ hc] at this
  exact not_halts_of_parse_none this

/-! ## The candidate characters -/

theorem feed_badLetter {ps : PState} {c : Code} (h : ps.badLetter c = true) : feed ps c = none := by
  simp only [PState.badLetter, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hr⟩ := h
  have hl' := hl
  simp only [Code.isLetter, Bool.and_eq_true, decide_eq_true_eq] at hl'
  have hd : c.isDigit = false := by simp [Code.isDigit]; omega
  have hop : opOf c = none := by
    unfold opOf
    split <;> first | rfl | omega
  unfold feed
  split
  · rfl
  · simp [show c.val ≠ 37 by omega, PState.opcode, hop]
  · simp only [hd, hl, Bool.false_eq_true, ↓reduceIte]
    split
    all_goals first
      | rfl
      | (split
         · rfl
         · rw [ite_eq_right (by omega), ite_eq_right (by omega)])

theorem allModes_idx_ok : (allModes.zipIdx.all fun (m, i) => m.idx == i) = true := by
  decide +kernel

theorem allModes_getElem_idx (m : Mode) (hm : ∀ b, m ≠ .data b) : allModes[m.idx]? = some m.norm := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (m.norm_mem_allModes hm)
  have := List.all_eq_true.mp allModes_idx_ok (m.norm, i) (List.mem_zipIdx_iff_getElem?.mpr ?_)
  · simp only [beq_iff_eq, Mode.idx_norm] at this
    rw [this, List.getElem?_eq_getElem hi, hget]
  · simp [List.getElem?_eq_getElem hi, hget]

/-- The candidates are the alphabet minus characters that the parser rejects. -/
theorem charsFor_eq (ps : PState) (hp : ∀ b, ps.mode ≠ .data b) :
    charsFor ps = alphaBits.filter fun cb => (feed ps.norm cb.1).isSome := by
  simp [charsFor, charTable, allModes_getElem_idx _ hp, PState.norm]

/-! ## Soundness -/

/-- `x` bounds `T` from both sides, in units of `W`: `x.1` is halting mass and `x.2` is the
open mass in units of `W / E`. -/
def PB (E : Nat) (x : Nat × Nat) (W T : ℝ≥0∞) : Prop :=
  (x.1 : ℝ≥0∞) * W ≤ T ∧ T * E ≤ ((x.1 * E + x.2 : ℕ) : ℝ≥0∞) * W

theorem PB.zero (E : Nat) (W : ℝ≥0∞) : PB E (0, 0) W 0 := by simp [PB]

theorem PB.add {E : Nat} {x y : Nat × Nat} {W T U : ℝ≥0∞} (h1 : PB E x W T) (h2 : PB E y W U) :
    PB E (addPair x y) W (T + U) := by
  unfold PB addPair at *
  refine ⟨?_, ?_⟩
  · push_cast
    rw [add_mul]
    exact add_le_add h1.1 h2.1
  · have e : (x.1 + y.1) * E + (x.2 + y.2) = (x.1 * E + x.2) + (y.1 * E + y.2) := by ring
    rw [e, Nat.cast_add, add_mul, add_mul]
    exact add_le_add h1.2 h2.2

theorem pushBits_eq (bits rev : List Bool) : pushBits bits rev = bits ++ rev := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simp [pushBits, ih]

theorem sumChars_sound {E : Nat} {ps : PState} {keep : Bool} {rev : List Bool}
    {k : PState → List Bool → Nat × Nat} {W : ℝ≥0∞} (t : Code → ℝ≥0∞)
    (hk : ∀ c ps', feed ps c = some ps' →
      PB E (k ps' (if keep then pushBits c.toBits.reverse rev else rev)) W (t c))
    (ht : ∀ c, feed ps c = none → t c = 0) (g : Code × List Bool → Bool) :
    ∀ A : List (Code × List Bool), (∀ x ∈ A, x.2 = x.1.toBits.reverse) →
      (∀ x ∈ A, g x = false → feed ps x.1 = none) →
      PB E (sumChars ps keep rev k (A.filter g)) W ((A.map fun x => t x.1).sum) := by
  intro A
  induction A with
  | nil => intro _ _; exact PB.zero E W
  | cons x A ih =>
    intro hA hg
    obtain ⟨c, bits⟩ := x
    have hb : bits = c.toBits.reverse := hA (c, bits) (by simp)
    subst hb
    have ih' := ih (fun y hy => hA y (by simp [hy])) (fun y hy => hg y (by simp [hy]))
    have hz : feed ps c = none → PB E (sumChars ps keep rev k (A.filter g)) W
        ((((c, c.toBits.reverse) :: A).map fun x => t x.1).sum) := by
      intro hf
      simpa [ht c hf] using ih'
    simp only [List.filter_cons]
    cases hgx : g (c, c.toBits.reverse)
    · exact hz (hg _ (by simp) hgx)
    · simp only [↓reduceIte, sumChars]
      split
      · next hbad => exact hz (feed_badLetter hbad)
      · split
        · next hf => exact hz hf
        · next ps' hf =>
          simpa using PB.add (hk c ps' hf) ih'

/-- A classifier that looks only at the parser state, not at the word. -/
def Classifier.StateOnly (C : Classifier) : Prop := ∀ rev rev' s, C.f rev s = C.f rev' s

theorem Classifier.base_stateOnly (fuel : Nat) : (Classifier.base fuel).StateOnly :=
  fun _ _ _ => rfl

theorem weight_mul_pow_char (p : Word) (c : Code) {r : Nat} (hr : 6 ≤ r) :
    weight (p ++ c.toBits) * 2⁻¹ ^ (r - 6) = weight p * 2⁻¹ ^ (r + 1) := by
  rw [weight_append, mul_assoc]
  congr 1
  rw [weight, (toBits_val c).2, ← pow_add]
  congr 1
  omega

/-- `exploreC` bounds `tail p` from both sides. With `keep = false` it
needs a classifier that ignores the word; with `keep = true`, `rev` is the reversed word. -/
theorem exploreC_sound (C : Classifier) {pot : BState → Nat} {E : Nat}
    (hpot : ∀ p s, parse p = some s → tail p * E ≤ weight p * pot s) {keep : Bool}
    (hkeep : keep = false → C.StateOnly) :
    ∀ r p s rev, parse p = some s → (keep = true → rev = p.reverse) →
      PB E (exploreC C.f pot keep r rev s) (weight p * 2⁻¹ ^ r) (tail p) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro p s rev hp hrev
  have hv : C.f rev s = C.f p.reverse s := by
    cases keep
    · exact hkeep rfl rev p.reverse s
    · rw [hrev rfl]
  have hs := C.sound p s hp
  rw [← hv] at hs
  rw [exploreC.eq_def]
  rcases r with _ | r
  · simp only [pow_zero, mul_one]
    split
    · next h => rw [h] at hs; simp [PB, tail_of_halts hs, mul_comm]
    · next h => rw [h] at hs; simp [PB, tail_of_dead hs]
    · simpa [PB, mul_comm] using hpot p s hp
  · simp only [pow2_eq]
    split
    · next h =>
      rw [h] at hs
      rw [tail_of_halts hs]
      unfold PB
      push_cast
      refine ⟨?_, ?_⟩
      · rw [mul_left_comm, pow_mul_inv_pow, mul_one]
      · rw [add_zero, mul_comm (_ ^ _ : ℝ≥0∞), mul_assoc, mul_left_comm (_ ^ _ : ℝ≥0∞),
          pow_mul_inv_pow, mul_one, mul_comm]
    · next h => rw [h] at hs; simp [PB, tail_of_dead hs]
    · refine ⟨by simp, (hpot p s hp).trans_eq ?_⟩
      push_cast
      rw [zero_mul, zero_add, mul_comm (_ ^ _ : ℝ≥0∞), mul_assoc, mul_left_comm (_ ^ _ : ℝ≥0∞),
        pow_mul_inv_pow, mul_one, mul_comm]
    · next h =>
      rw [h] at hs
      have hnh : ¬ Halts p := hs
      split
      · next hb =>
        obtain ⟨hr, hbd⟩ := hb
        simp only [BState.atBoundary, Bool.and_eq_true, beq_iff_eq] at hbd
        obtain ⟨hn, hm⟩ := hbd
        have hprog : s.InProgram := by
          intro bits hb'
          rw [hb'] at hm
          simp at hm
        rw [charsFor_eq s.ps hprog, tail_eq_chars hp hprog hn]
        have hsum : (alphabet.map fun c => tail (p ++ c.toBits)) =
            alphaBits.map fun x => tail (p ++ x.1.toBits) := by
          simp [alphaBits, Function.comp_def]
        rw [hsum]
        refine sumChars_sound (fun c => tail (p ++ c.toBits)) ?_ ?_ _ alphaBits ?_ ?_
        · intro c ps' hf
          rw [← weight_mul_pow_char p c hr]
          refine ih (r - 6) (by omega) _ _ _ (by rw [parse_char hp hprog hn c, hf]; rfl) ?_
          intro hk
          simp [hk, hrev hk, pushBits_eq]
        · intro c hf
          apply tail_of_dead
          refine not_halts_of_parse_none ?_
          rw [parse_char hp hprog hn c, hf]
          rfl
        · intro x hx
          simp only [alphaBits, List.mem_map] at hx
          obtain ⟨c, -, rfl⟩ := hx
          rfl
        · intro x _ hx
          cases hf : feed s.ps x.1 with
          | none => rfl
          | some ps' =>
            obtain ⟨t, ht, -⟩ := feed_norm hf
            simp [ht] at hx
      · have key : ∀ b, PB E (((s.feedBit b).map
            (exploreC C.f pot keep r (if keep then b :: rev else rev))).getD (0, 0))
            (weight p * 2⁻¹ ^ (r + 1)) (tail (p ++ [b])) := by
          intro b
          have hpb : parse (p ++ [b]) = s.feedBit b := by simp [parse_append, hp]
          cases hf : s.feedBit b with
          | none =>
            rw [hf] at hpb
            rw [tail_of_dead (not_halts_of_parse_none hpb)]
            exact PB.zero E _
          | some t =>
            rw [hf] at hpb
            have hw : weight p * 2⁻¹ ^ (r + 1) = weight (p ++ [b]) * 2⁻¹ ^ r := by
              rw [weight_snoc, pow_succ']; ring
            rw [hw]
            refine ih r (by omega) _ _ _ hpb ?_
            intro hk
            simp [hk, hrev hk]
        rw [tail_eq, ite_eq_right hnh, zero_add]
        exact PB.add (key false) (key true)

/-- Bounds on Ω from the explorer, for any `pot` that bounds `tail` in units of
`2^{-|p|} / E`. -/
theorem omega_bounds_of (C : Classifier) (pot : BState → Nat) (E : Nat) (hE : E ≠ 0)
    (hpot : ∀ p s, parse p = some s → tail p * E ≤ weight p * pot s) (keep : Bool)
    (hkeep : keep = false → C.StateOnly) (r lo hi : Nat)
    (h : exploreBounds C.f pot E keep r = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ r ≤ Ω ∧ Ω ≤ (hi : ℝ≥0∞) / (E * 2 ^ r) := by
  have hx := exploreC_sound C hpot hkeep r [] BState.init [] rfl (by simp)
  simp only [exploreBounds, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hx' : ((exploreC C.f pot keep r [] BState.init).1 : ℝ≥0∞) / 2 ^ r ≤ Ω ∧
      Ω * E ≤ (((exploreC C.f pot keep r [] BState.init).1 * E +
        (exploreC C.f pot keep r [] BState.init).2 : ℕ) : ℝ≥0∞) / 2 ^ r := by
    unfold PB at hx
    simpa [weight, Ω, div_eq_mul_inv, ENNReal.inv_pow] using hx
  refine ⟨hx'.1, ?_⟩
  have h2 : (2 : ℝ≥0∞) ^ r ≠ 0 := by simp
  have h2' : (2 : ℝ≥0∞) ^ r ≠ ⊤ := by simp
  rw [ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero (by exact_mod_cast hE) h2))
    (Or.inl (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h2')), ← mul_assoc]
  exact (ENNReal.le_div_iff_mul_le (Or.inl h2) (Or.inl h2')).mp hx'.2

/-- **Certified bounds on Ω**, from the per-character explorer with the potential bound on the
prefixes it leaves open: `lo / 2^r ≤ Ω ≤ hi / (tailE · 2^r)`. With `keep = true` it works for any
classifier (overrides included); with `keep = false` the explorer skips building the words, which
needs a classifier that ignores them, such as `Classifier.base`. -/
theorem omega_bounds_char (C : Classifier) (keep : Bool) (r lo hi : Nat)
    (h : tailBounds C.f keep r = (lo, hi))
    (hkeep : keep = false → C.StateOnly := by
      first | (intro h; exact absurd h (by decide)) | exact fun _ _ _ _ => rfl) :
    (lo : ℝ≥0∞) / 2 ^ r ≤ Ω ∧ Ω ≤ (hi : ℝ≥0∞) / (tailE * 2 ^ r) :=
  omega_bounds_of C _ tailE (by simp [tailE, tailDt]) (fun _ _ hp => tail_le_pot _ hp) keep hkeep
    r lo hi h

/-- `omega_bounds_char` for `Classifier.base fuel`, computed by the parallel explorer, which
splits the tree after the first 2 characters (`tailBoundsBasePar_eq`). -/
theorem omega_bounds_base (fuel r lo hi : Nat) (h : tailBoundsBasePar fuel 2 r = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ r ≤ Ω ∧ Ω ≤ (hi : ℝ≥0∞) / (tailE * 2 ^ r) :=
  omega_bounds_char (.base fuel) false r lo hi (tailBoundsBasePar_eq fuel 2 r ▸ h)

/-- `omega_bounds_char` for `Classifier.base fuel`, from the sum over the jobs below the first
`d` characters, which a chunked certificate (`Chaitin.Chunked`) proves slice by slice. -/
theorem omega_bounds_chunked (fuel d r lo q hi : Nat) (h : jobsFrom fuel d r 0 = (lo, q))
    (hhi : lo * tailE + q = hi) :
    (lo : ℝ≥0∞) / 2 ^ r ≤ Ω ∧ Ω ≤ (hi : ℝ≥0∞) / (tailE * 2 ^ r) :=
  omega_bounds_char (.base fuel) false r lo hi (hhi ▸ tailBounds_of_jobsFrom h)

/-- Certified bounds on Ω that count the full weight `2^{-|p|}` of every prefix `p` left open
(Kraft's inequality on the prefix-free domain): `lo / 2^r ≤ Ω ≤ hi / 2^r`. `omega_bounds_char`
is tighter. -/
theorem omega_bounds_plain (C : Classifier) (keep : Bool) (r lo hi : Nat)
    (h : exploreBounds C.f (fun _ => 1) 1 keep r = (lo, hi))
    (hkeep : keep = false → C.StateOnly := by
      first | (intro h; exact absurd h (by decide)) | exact fun _ _ _ _ => rfl) :
    (lo : ℝ≥0∞) / 2 ^ r ≤ Ω ∧ Ω ≤ (hi : ℝ≥0∞) / 2 ^ r := by
  simpa using omega_bounds_of C (fun _ => 1) 1 one_ne_zero
    (fun p _ _ => by simpa using tail_le_weight p) keep hkeep r lo hi h

end Chaitin
