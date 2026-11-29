import Chaitin.Computability.Kraft
import Chaitin.U2.Machine

/-!
# Ω of U2

`Ω_U2 = ∑_{w halts} 2^{-|w|}` over the words of U2, where a text of `k` symbols with `m` data
bits is a word of `4k + m` bits. The domain of U2 is prefix-free (`halts_prefixFree`), so the
generic facts about `tailOf` in `Chaitin.Computability.Kraft` apply: `Ω_U2 ≤ 1`, and the mass below a prefix
is at most its weight.
-/

open scoped ENNReal

namespace Chaitin.U2

/-! ## Appending data -/

def Config.app (c : Config) (u : List Bool) : Config := { c with input := c.input ++ u }

/-- The result with `u` appended to the input. A halt becomes `fatal`, since `u` is unread. -/
def Result.app (u : List Bool) : Result → Result
  | .next c => .next (c.app u)
  | .halt => if u = [] then .halt else .fatal
  | .fatal => .fatal
  | .eof => .eof

theorem Program.start_append (P : Program) (d u : List Bool) :
    P.start (d ++ u) = (P.start d).app u := rfl

theorem step_app (P : Program) (c : Config) (u : List Bool) (h : step P c ≠ .eof) :
    step P (c.app u) = (step P c).app u := by
  unfold step at *
  have hpc : (c.app u).pc = c.pc := rfl
  rw [hpc]
  cases hi : P.body[c.pc]? with
  | none => rfl
  | some i =>
    rw [hi] at h
    cases i with
    | eq r x t =>
      simp only [exec] at h ⊢
      have hv : (c.app u).val x = c.val x := by cases x <;> rfl
      have hg : ∀ r, (c.app u).get r = c.get r := fun _ => rfl
      rw [hv, hg, hg]
      split_ifs <;> rfl
    | set r x =>
      simp only [exec]
      have hv : (c.app u).val x = c.val x := by cases x <;> rfl
      rw [hv]; rfl
    | add r x =>
      simp only [exec]
      have hv : (c.app u).val x = c.val x := by cases x <;> rfl
      rw [hv]; rfl
    | read r =>
      simp only [exec] at h ⊢
      cases hin : c.input with
      | nil => rw [hin] at h; exact absurd rfl h
      | cons b bs =>
        have : (c.app u).input = b :: (bs ++ u) := by simp [Config.app, hin]
        rw [this]; rfl
    | halt =>
      simp only [exec]
      by_cases hin : c.input = []
      · have : (c.app u).input = u := by simp [Config.app, hin]
        simp [this, hin, Result.app]
      · have : (c.app u).input ≠ [] := by simp [Config.app, hin]
        simp [this, hin, Result.app]

theorem run_app (P : Program) (u : List Bool) :
    ∀ n c, run P n c ≠ .eof → run P n (c.app u) = (run P n c).app u
  | 0, _, _ => rfl
  | n + 1, c, h => by
    simp only [run] at h ⊢
    cases hs : step P c with
    | next c' =>
      rw [hs] at h
      rw [step_app P c u (by simp [hs]), hs]
      exact run_app P u n c' h
    | halt =>
      rw [step_app P c u (by simp [hs]), hs]
      simp only [Result.app]
      split_ifs <;> rfl
    | fatal => rw [step_app P c u (by simp [hs]), hs]; rfl
    | eof => rw [hs] at h; exact absurd rfl h

/-- A run that gets to `c'` and never halts from there never halts. -/
theorem run_ne_halt_of_next {P : Program} {n : Nat} {c c' : Config} (h : run P n c = .next c')
    (h' : ∀ m, run P m c' ≠ .halt) (m : Nat) : run P m c ≠ .halt := by
  intro hm
  rcases Nat.le_total m n with hle | hle
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [run_add, hm] at h
    cases h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [run_add, h] at hm
    exact h' k hm

/-! ## Reading data after `%` -/

theorem foldlM_feedBit_data (u : List Bool) :
    ∀ (s : BState) (bits : List Bool), s.ps.mode = .data bits →
      u.foldlM BState.feedBit s = some { s with ps := { s.ps with mode := .data (bits ++ u) } } := by
  induction u with
  | nil =>
    intro s bits h
    obtain ⟨⟨done, nregs, mode⟩, n, acc⟩ := s
    simp only at h
    subst h
    simp
  | cons b u ih =>
    intro s bits h
    rw [List.foldlM_cons]
    have : BState.feedBit s b = some { s with ps := { s.ps with mode := .data (bits ++ [b]) } } := by
      simp [BState.feedBit, h]
    rw [this]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ih _ (bits ++ [b]) rfl]
    simp

theorem parse_append (w u : Word) : parse (w ++ u) = (parse w).bind (u.foldlM BState.feedBit) := by
  simp [parse, List.foldlM_append]

theorem decode_append {w : Word} {P : Program} {d : List Bool} (h : decode w = some (P, d))
    (u : Word) : decode (w ++ u) = some (P, d ++ u) := by
  unfold decode at h ⊢
  rw [parse_append]
  cases hp : parse w with
  | none => rw [hp] at h; cases h
  | some s =>
    rw [hp] at h
    simp only [Option.bind_some] at h ⊢
    unfold PState.finish at h
    split at h
    · next bits hm =>
      cases h
      rw [foldlM_feedBit_data u s d hm]
      simp [PState.finish]
    · cases h

theorem not_halts_of_parse_none {w : Word} (h : parse w = none) (u : Word) : ¬ Halts (w ++ u) := by
  apply not_halts_of_decode_none
  simp [decode, parse_append, h]

/-- `w ++ u` halts iff the program of `w` halts on its data followed by `u`. -/
theorem halts_append_iff {w : Word} {P : Program} {d : List Bool} (h : decode w = some (P, d))
    (u : Word) : Halts (w ++ u) ↔ ∃ n, run P n ((P.start d).app u) = .halt := by
  constructor
  · rintro ⟨P', d', hd, n, hn⟩
    rw [decode_append h] at hd
    cases hd
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨P, d ++ u, decode_append h u, n, hn⟩

/-! ## The domain of U2 is prefix-free -/

theorem halts_prefixFree : PrefixFree Halts := by
  intro w v ⟨P, d, hd, n, hn⟩ hv
  rw [halts_append_iff hd] at hv
  obtain ⟨m, hm⟩ := hv
  by_contra hne
  have hf : run P n ((P.start d).app v) = .fatal := by
    rw [run_app P v n _ (by simp [hn]), hn]
    simp [Result.app, hne]
  exact run_ne_halt_of_final hf (.inl rfl) m hm

/-- Chaitin's halting probability of U2. -/
noncomputable def Ω_U2 : ℝ≥0∞ := tailOf Halts []

theorem omega2_le_one : Ω_U2 ≤ 1 := by
  simpa [weight, Ω_U2] using tailOf_le_weight halts_prefixFree []

end Chaitin.U2
