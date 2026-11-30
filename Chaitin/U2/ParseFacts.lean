module

public import Chaitin.U2.Syntax

/-!
# Facts about U2's parser

`feedText` feeds a text to the symbol parser `feed`; `foldlM_toBits` says that the bit parser
`BState.feedBit` reads the 4 bits of a symbol as `feed` reads the symbol, `foldlM_partial` that
fewer bits stay inside the symbol, `foldlM_text` that a text's bits read as the text, and
`foldlM_data` that after `%` every bit is appended to the data.
-/

@[expose] public section

namespace Chaitin.U2

/-! ## Reading symbols -/

/-- The parser state after feeding the symbols of `t` one by one, or `none` on a parse error. -/
def feedText (s : PState) (t : Text) : Option PState := t.foldlM feed s

theorem feedText_append (s : PState) (a b : Text) :
    feedText s (a ++ b) = (feedText s a).bind fun s' => feedText s' b := by
  simp [feedText, List.foldlM_append]

theorem feedText_cons (s : PState) (c : Code) (t : Text) :
    feedText s (c :: t) = (feed s c).bind fun s' => feedText s' t := by
  simp [feedText]

theorem feedText_nil (s : PState) : feedText s [] = some s := rfl

/-! ## Reading bits -/

theorem code_bits : ∀ c : Code, ∃ b3 b2 b1 b0 : Bool, c.toBits = [b3, b2, b1, b0] ∧
    b3.toNat = c.val >>> 3 ∧ 2 * b3.toNat + b2.toNat = c.val >>> 2 ∧
    2 * (2 * b3.toNat + b2.toNat) + b1.toNat = c.val >>> 1 ∧
    2 * (2 * (2 * b3.toNat + b2.toNat) + b1.toNat) + b0.toNat = c.val := by
  decide

theorem Code.toBits_length (c : Code) : c.toBits.length = 4 := by simp [Code.toBits]

theorem length_toBits (t : Text) : t.toBits.length = 4 * t.length := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    simp only [Text.toBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [Code.toBits_length, ih]; omega

theorem feedBit_prog {s : BState} (hs : ∀ bits, s.ps.mode ≠ .data bits) (b : Bool) :
    s.feedBit b = s.feedProg b := by
  unfold BState.feedBit
  cases hm : s.ps.mode with
  | data bits => exact absurd hm (hs bits)
  | _ => rfl

/-- A symbol that `feed` accepts is viable after each of its leading bits. -/
theorem viable_of_feed {s : PState} {c : Code} {x : PState} (h : feed s c = some x) (n : Nat) :
    viable s n (c.val >>> (4 - n)) = true := by
  unfold viable
  rw [List.any_eq_true]
  exact ⟨c, List.mem_finRange c, by simp [h]⟩

/-- The four bits of a symbol parse as `feed` reads the symbol. -/
theorem foldlM_toBits {s : PState} (hm : ∀ bits, s.mode ≠ .data bits) (c : Code) :
    c.toBits.foldlM BState.feedBit ⟨s, 0, 0⟩ = (feed s c).map (⟨·, 0, 0⟩) := by
  have hp : ∀ n acc b, BState.feedBit ⟨s, n, acc⟩ b = BState.feedProg ⟨s, n, acc⟩ b :=
    fun _ _ _ => feedBit_prog hm _
  obtain ⟨b3, b2, b1, b0, hb, e3, e2, e1, e0⟩ := code_bits c
  have s1 : BState.feedBit ⟨s, 0, 0⟩ b3 =
      if viable s 1 (c.val >>> 3) then some ⟨s, 1, c.val >>> 3⟩ else none := by
    rw [hp, BState.feedProg, show 2 * 0 + b3.toNat = c.val >>> 3 by omega]; rfl
  have s2 : BState.feedBit ⟨s, 1, c.val >>> 3⟩ b2 =
      if viable s 2 (c.val >>> 2) then some ⟨s, 2, c.val >>> 2⟩ else none := by
    rw [hp, BState.feedProg, ← e3, e2]; rfl
  have s3 : BState.feedBit ⟨s, 2, c.val >>> 2⟩ b1 =
      if viable s 3 (c.val >>> 1) then some ⟨s, 3, c.val >>> 1⟩ else none := by
    rw [hp, BState.feedProg, ← e2, e1]; rfl
  have s4 : BState.feedBit ⟨s, 3, c.val >>> 1⟩ b0 = (feed s c).map (⟨·, 0, 0⟩) := by
    rw [hp, BState.feedProg, ← e1, e0]; simp
  rw [hb]
  cases hf : feed s c with
  | none =>
    cases h1 : viable s 1 (c.val >>> 3) <;> cases h2 : viable s 2 (c.val >>> 2) <;>
      cases h3 : viable s 3 (c.val >>> 1) <;> simp [s1, s2, s3, s4, h1, h2, h3, hf]
  | some x =>
    have h1 := viable_of_feed hf 1
    have h2 := viable_of_feed hf 2
    have h3 := viable_of_feed hf 3
    simp only [Nat.reduceSub] at h1 h2 h3
    simp [s1, s2, s3, s4, h1, h2, h3, hf]

/-- The four bits of a symbol that `feed` accepts. -/
theorem foldlM_code {ps ps' : PState} {c : Code} (h : feed ps c = some ps') :
    c.toBits.foldlM BState.feedBit ⟨ps, 0, 0⟩ = some ⟨ps', 0, 0⟩ := by
  have hnd : ∀ bits, ps.mode ≠ .data bits := by
    intro bits hb; simp [feed, hb] at h
  rw [foldlM_toBits hnd, h]; rfl

/-- Fewer than 4 bits after a symbol boundary leave the parser inside the symbol. -/
theorem foldlM_partial {s : PState} (hm : ∀ bits, s.mode ≠ .data bits) :
    ∀ (q : Word) (n acc : Nat), n + q.length < 4 → ∀ t,
      q.foldlM BState.feedBit ⟨s, n, acc⟩ = some t → t.ps = s := by
  intro q
  induction q with
  | nil =>
    intro n acc _ t ht
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at ht
    rw [← ht]
  | cons b q ih =>
    intro n acc hl t ht
    simp only [List.length_cons] at hl
    rw [List.foldlM_cons, feedBit_prog (s := ⟨s, n, acc⟩) hm] at ht
    simp only [BState.feedProg] at ht
    rw [ite_eq_left (by omega)] at ht
    split at ht
    · exact ih (n + 1) _ (by omega) t (by simpa using ht)
    · simp at ht

theorem parse_append (w u : Word) : parse (w ++ u) = (parse w).bind (u.foldlM BState.feedBit) := by
  simp [parse, List.foldlM_append]

theorem parse_append_code {p : Word} {s : PState} (hp : parse p = some ⟨s, 0, 0⟩)
    (hm : ∀ bits, s.mode ≠ .data bits) (c : Code) :
    parse (p ++ c.toBits) = (feed s c).map (⟨·, 0, 0⟩) := by
  rw [parse_append, hp, Option.bind_some, foldlM_toBits hm]

theorem length_append_code (p : Word) (c : Code) (b : Nat) :
    p.length + (b + 4) = (p ++ c.toBits).length + b := by
  simp [Code.toBits_length]; omega

theorem PState.finish_eq_none_iff {s : PState} : s.finish = none ↔ ∀ bits, s.mode ≠ .data bits := by
  unfold PState.finish
  split <;> simp_all

/-- `p` is unfinished program text at a symbol boundary, with parser state `s`. -/
structure OpenText (p : Word) (s : PState) : Prop where
  parse_eq : parse p = some ⟨s, 0, 0⟩
  mode_ne : ∀ bits, s.mode ≠ .data bits

theorem OpenText.init : OpenText [] PState.init := ⟨rfl, by intro bits h; cases h⟩

theorem OpenText.parse_code {p : Word} {s : PState} (h : OpenText p s) (c : Code) :
    parse (p ++ c.toBits) = (feed s c).map (⟨·, 0, 0⟩) :=
  parse_append_code h.parse_eq h.mode_ne c

/-- A symbol that `feed` accepts and that does not finish the program keeps the text open. -/
theorem OpenText.code {p : Word} {s s' : PState} (h : OpenText p s) {c : Code}
    (hf : feed s c = some s') (hfin : s'.finish = none) : OpenText (p ++ c.toBits) s' :=
  ⟨by rw [h.parse_code c, hf]; rfl, PState.finish_eq_none_iff.mp hfin⟩

/-- Every bit string of length `k`, in lexicographic order. -/
def bitStrings : Nat → List Word
  | 0 => [[]]
  | k + 1 => (bitStrings k).map (false :: ·) ++ (bitStrings k).map (true :: ·)

theorem bitStrings_four : bitStrings 4 = (List.finRange 16).map Code.toBits := by decide

theorem foldlM_text (t : Text) : ∀ ps ps' : PState, feedText ps t = some ps' →
    t.toBits.foldlM BState.feedBit ⟨ps, 0, 0⟩ = some ⟨ps', 0, 0⟩ := by
  induction t with
  | nil => intro ps ps' h; cases h; rfl
  | cons c t ih =>
    intro ps ps' h
    rw [feedText_cons] at h
    cases h1 : feed ps c with
    | none => rw [h1] at h; cases h
    | some ps1 =>
      rw [h1, Option.bind_some] at h
      simp only [Text.toBits, List.flatMap_cons, List.foldlM_append]
      rw [foldlM_code h1]
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact ih ps1 ps' h

theorem foldlM_data (s : BState) (bits : List Bool) (hs : s.ps.mode = .data bits) (d : List Bool) :
    d.foldlM BState.feedBit s = some { s with ps := { s.ps with mode := .data (bits ++ d) } } := by
  induction d generalizing s bits with
  | nil => rw [List.append_nil, ← hs]; rfl
  | cons b d ih =>
    simp only [List.foldlM_cons]
    have h1 : s.feedBit b = some { s with ps := { s.ps with mode := .data (bits ++ [b]) } } := by
      unfold BState.feedBit; rw [hs]
    rw [h1]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ih _ (bits ++ [b]) rfl]
    simp

end Chaitin.U2
