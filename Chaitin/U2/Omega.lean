module

public import Chaitin.Computability.Kraft
public import Chaitin.U2.ParseFacts
public import Chaitin.U2.RunFacts

/-!
# Ω of U2

`Ω_U2 = ∑_{w halts} 2^{-|w|}` over the words of U2, where a text of `k` symbols with `m` data
bits is a word of `4k + m` bits. The domain of U2 is prefix-free (`halts_prefixFree`), so the
generic facts about `tailOf` in `Chaitin.Computability.Kraft` apply: the mass below a prefix is at
most its weight. No word starting with the bit `0` is a program, so `Ω_U2 ≤ 1/2`
(`Ω_U2_le_half`).
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

open InformationTheory (IsPrefixFree)

/-! ## Appending data -/

/-- The configuration with the bits `u` appended to its unread input. -/
def Config.app (c : Config) (u : List Bool) : Config := { c with input := c.input ++ u }

@[simp] theorem Config.app_get (c : Config) (u : List Bool) (r : Nat) :
    (c.app u).get r = c.get r := rfl

@[simp] theorem Config.app_val (c : Config) (u : List Bool) (x : Arg) :
    (c.app u).val x = c.val x := by
  cases x <;> rfl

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
      rw [Config.app_val, Config.app_get, Config.app_get]
      split_ifs <;> rfl
    | set r x =>
      simp only [exec, Config.app_val]
      rfl
    | add r x =>
      simp only [exec, Config.app_val]
      rfl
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

/-! ## Reading data after `%` -/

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
      rw [foldlM_data s d hm u]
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

theorem halts_prefixFree : IsPrefixFree {w | Halts w} := by
  rw [isPrefixFree_iff]
  intro w v ⟨P, d, hd, n, hn⟩ hv
  rw [halts_append_iff hd] at hv
  obtain ⟨m, hm⟩ := hv
  by_contra hne
  have hf : run P n ((P.start d).app v) = .fatal := by
    rw [run_app P v n _ (by simp [hn]), hn]
    simp [Result.app, hne]
  exact run_ne_halt_of_final hf (.inl rfl) m hm

/-- Chaitin's halting probability of U2. -/
@[nolint defsWithUnderscore]
noncomputable def Ω_U2 : ℝ≥0∞ := tailOf Halts []

/-! ## `Ω_U2 ≤ 1/2` -/

theorem parse_false : parse [false] = none := by decide

theorem not_halts_nil : ¬ Halts [] := not_halts_of_decode_none (by decide)

/-- No word starting with the bit `0` is a program. -/
theorem not_halts_false_append (u : Word) : ¬ Halts ([false] ++ u) :=
  not_halts_of_parse_none parse_false u

/-- The words of U2 start with `1`, so `Ω_U2` is at most the weight of `[true]`. -/
theorem Ω_U2_le_half : Ω_U2 ≤ 2⁻¹ := by
  rw [Ω_U2, tailOf_eq, ite_eq_right not_halts_nil, List.nil_append, List.nil_append,
    tailOf_of_dead not_halts_false_append, zero_add, zero_add]
  simpa [weight] using tailOf_le_weight halts_prefixFree [true]

theorem Ω_U2_lt_one : Ω_U2 < 1 :=
  Ω_U2_le_half.trans_lt (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)

end Chaitin.U2
