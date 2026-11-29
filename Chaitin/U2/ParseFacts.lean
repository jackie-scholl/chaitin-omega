import Chaitin.U2.Machine

/-!
# Facts about U2's parser

`feedText` feeds a text to the symbol parser `feed`; `foldlM_text` says that the bit parser
`BState.feedBit` reads the bits of a text the same way, and `foldlM_data` that after `%` it
appends every bit to the data.
-/

namespace Chaitin.U2

/-! ## Reading symbols -/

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

/-- `BState.feedBit` in program text: collect 4 bits, then `feed` the symbol. -/
def BState.feedProg (s : BState) (b : Bool) : Option BState :=
  if s.n + 1 < 4 then
    (if viable s.ps (s.n + 1) (2 * s.acc + b.toNat) then
      some ⟨s.ps, s.n + 1, 2 * s.acc + b.toNat⟩ else none)
  else if h : 2 * s.acc + b.toNat < 16 then (feed s.ps ⟨_, h⟩).map (⟨·, 0, 0⟩) else none

theorem feedBit_prog {s : BState} (hs : ∀ bits, s.ps.mode ≠ .data bits) (b : Bool) :
    s.feedBit b = s.feedProg b := by
  unfold BState.feedBit
  cases hm : s.ps.mode with
  | data bits => exact absurd hm (hs bits)
  | _ => rfl

/-- The four bits of a symbol that `feed` accepts. -/
theorem foldlM_code {ps ps' : PState} {c : Code} (h : feed ps c = some ps') :
    c.toBits.foldlM BState.feedBit ⟨ps, 0, 0⟩ = some ⟨ps', 0, 0⟩ := by
  have hnd : ∀ bits, ps.mode ≠ .data bits := by
    intro bits hb; simp [feed, hb] at h
  have hv : ∀ n, viable ps n (c.val >>> (4 - n)) = true := by
    intro n
    unfold viable
    rw [List.any_eq_true]
    exact ⟨c, List.mem_finRange c, by simp [h]⟩
  obtain ⟨b3, b2, b1, b0, hb, e3, e2, e1, e0⟩ := code_bits c
  have h1 : viable ps 1 (c.val >>> 3) = true := hv 1
  have h2 : viable ps 2 (c.val >>> 2) = true := hv 2
  have h3 : viable ps 3 (c.val >>> 1) = true := hv 3
  have s1 : BState.feedBit ⟨ps, 0, 0⟩ b3 = some ⟨ps, 1, c.val >>> 3⟩ := by
    rw [feedBit_prog hnd, BState.feedProg, show 2 * 0 + b3.toNat = c.val >>> 3 by omega]
    simp [h1]
  have s2 : BState.feedBit ⟨ps, 1, c.val >>> 3⟩ b2 = some ⟨ps, 2, c.val >>> 2⟩ := by
    rw [feedBit_prog hnd, BState.feedProg, ← e3, e2]; simp [h2]
  have s3 : BState.feedBit ⟨ps, 2, c.val >>> 2⟩ b1 = some ⟨ps, 3, c.val >>> 1⟩ := by
    rw [feedBit_prog hnd, BState.feedProg, ← e2, e1]; simp [h3]
  have s4 : BState.feedBit ⟨ps, 3, c.val >>> 1⟩ b0 = some ⟨ps', 0, 0⟩ := by
    rw [feedBit_prog hnd, BState.feedProg, ← e1, e0]; simp [h]
  rw [hb]
  simp [s1, s2, s3, s4]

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
