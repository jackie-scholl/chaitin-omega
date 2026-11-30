module

public import Chaitin.U2.Random.Primcodable

/-!
# Copies of U2's semantics

The `primrec` tactic proves most of U2's functions primitive recursive as they are written. Two
need a copy: `run`, as an iteration in place of recursion (`runS`), and `BState.feedProg`, with
`decode₂` in place of a dependent `if` (`feedProgS`). Each `*_eq` lemma states that the copy is
the original function, so a change to the semantics in `Syntax.lean` or `Machine.lean` breaks it.
-/

@[expose] public section

namespace Chaitin.U2.Copies

/-! ## The machine -/

/-- One step on results: `halt`, `fatal` and `eof` are fixed points. -/
def runF (P : Program) : Result → Result
  | .next c => step P c
  | r => r

/-- `run` as an iteration of `runF`. -/
def runS (P : Program) (n : ℕ) (c : Config) : Result := (runF P)^[n] (.next c)

theorem run_eq : run = runS := by
  funext P n c
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [runS, Function.iterate_succ_apply, show runF P (.next c) = step P c from rfl]
    simp only [run]
    cases h : step P c with
    | next c' => exact ih c'
    | halt => exact (Function.iterate_fixed (f := runF P) rfl n).symm
    | fatal => exact (Function.iterate_fixed (f := runF P) rfl n).symm
    | eof => exact (Function.iterate_fixed (f := runF P) rfl n).symm

/-! ## The parser -/

theorem decode₂_code {n : ℕ} (h : n < 16) : Encodable.decode₂ Code n = some ⟨n, h⟩ :=
  Encodable.mem_decode₂.2 rfl

theorem decode₂_code_none {n : ℕ} (h : ¬ n < 16) : Encodable.decode₂ Code n = none := by
  rcases hc : Encodable.decode₂ Code n with _ | c
  · rfl
  · have := Encodable.mem_decode₂.1 hc
    exact absurd (this ▸ c.isLt) h

/-- `BState.feedProg` with `decode₂` in place of the dependent `if`. -/
def feedProgS (s : BState) (b : Bool) : Option BState :=
  if s.n + 1 < 4 then
    (if viable s.ps (s.n + 1) (2 * s.acc + b.toNat) then
      some ⟨s.ps, s.n + 1, 2 * s.acc + b.toNat⟩ else none)
  else (Encodable.decode₂ Code (2 * s.acc + b.toNat)).bind fun c => (feed s.ps c).map (⟨·, 0, 0⟩)

theorem feedProg_eq : BState.feedProg = feedProgS := by
  funext s b
  simp only [BState.feedProg, feedProgS]
  by_cases h1 : s.n + 1 < 4
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h3 : 2 * s.acc + b.toNat < 16
    · simp only [h3, ↓reduceDIte, decode₂_code h3]; rfl
    · simp only [h3, ↓reduceDIte, decode₂_code_none h3]; rfl

end Chaitin.U2.Copies
