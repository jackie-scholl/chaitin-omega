module

public import Challenge.Theory

/-!
# Kraft–Chaitin, for the challenge

A module of its own, as `reqWeight` is in the project (`Chaitin/Computability/KraftChaitin.lean`):
the proof that `2 : ℝ≥0∞` is a numeral inside a definition becomes an auxiliary theorem named
after the first definition of its module that needs it, here `reqWeight._proof_1`, so `weight`
and `reqWeight` cannot share a module. See `Challenge.lean`.
-/

@[expose] public section

open scoped ENNReal

open InformationTheory (IsPrefixFree)

namespace Chaitin.AIT

/-- The weight `2^{-d}` of a request `some (d, y)`; `none` weighs `0`. -/
noncomputable def reqWeight (r : Option (ℕ × ℕ)) : ℝ≥0∞ := r.elim 0 fun p => 2⁻¹ ^ p.1

/-- **Kraft–Chaitin.** A primitive recursive list of requests `(d, y)` of total weight at most
`1` is met by a partial computable prefix-free machine, with a program of length `d` for each
request. -/
theorem exists_kraftChaitin_machine {ι : Type*} [Primcodable ι] {req : ι → Option (ℕ × ℕ)}
    (hreq : Primrec req) (hW : ∑' i, reqWeight (req i) ≤ 1) :
    ∃ C : List Bool →. ℕ, Partrec C ∧ IsPrefixFree {x | (C x).Dom} ∧
      ∀ i d y, req i = some (d, y) → K C y ≤ d := sorry

open Classical in
/-- **Kraft–Chaitin for a c.e. set of requests.** -/
theorem exists_kraftChaitin_machine_re {W : ℕ × ℕ → Prop} (hW : REPred W)
    (hwt : ∑' p, (if W p then (2⁻¹ : ℝ≥0∞) ^ p.1 else 0) ≤ 1) :
    ∃ C : List Bool →. ℕ, Partrec C ∧ IsPrefixFree {x | (C x).Dom} ∧
      ∀ d y, W (d, y) → K C y ≤ d := sorry

/-- **Kraft–Chaitin for computable requests.** -/
theorem exists_kraftChaitin_machine_computable {ι : Type*} [Primcodable ι]
    {req : ι → Option (ℕ × ℕ)} (hreq : Computable req) (hW : ∑' i, reqWeight (req i) ≤ 1) :
    ∃ C : List Bool →. ℕ, Partrec C ∧ IsPrefixFree {x | (C x).Dom} ∧
      ∀ i d y, req i = some (d, y) → K C y ≤ d := sorry

end Chaitin.AIT
