import Chaitin.Computability.Kraft
import Chaitin.U.Run
import Chaitin.U.ParseFacts

/-! **Deprecated.** Part of the machine `U`, which is kept for reference but not extended; the
project's machine is U2 (`Chaitin.U2`). `U` may be removed in the future. -/

set_option linter.deprecated false

/-!
# Chaitin's Ω for `U`

`Ω = ∑_{w halts} 2^{-|w|}` over the halting bit strings `w`.

Main facts:
* `halts_prefixFree`: the domain of `U` is prefix-free, so Kraft's inequality
  (`Chaitin.Computability.Kraft`) applies.
* `tail p`: the part of `Ω` coming from words that extend `p`; `tail_le_weight` bounds it by
  `2^{-|p|}`, and `tail_eq` splits it over the next bit. It is `tailOf Halts`.
-/

open scoped ENNReal

namespace Chaitin.U

noncomputable section

open Classical in
/-- The halting mass of the words extending `p`. -/
def tail (p : Word) : ℝ≥0∞ := ∑' u : Word, if Halts (p ++ u) then weight (p ++ u) else 0

/-- Chaitin's halting probability of `U`. -/
@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
def Ω : ℝ≥0∞ := tail []

/-! ## The domain of `U` is prefix-free -/

@[deprecated "The machine U is deprecated in favour of U2 (Chaitin.U2); it is not being extended." (since := "2026-11-28")]
theorem halts_prefixFree : PrefixFree Halts := by
  intro w v ⟨P, d, hd, n, hn⟩ ⟨P', d', hd', m, hm⟩
  by_contra hv
  obtain ⟨rfl, rfl⟩ := decode_app hd hd'
  exact run_app_not_halt hv n _ hn m (by simpa [Program.start, Config.app] using hm)

theorem tail_eq_tailOf (p : Word) : tail p = tailOf Halts p := rfl

/-! ## Bounds on `tail` -/

open Classical in
theorem tail_eq_weight_mul (p : Word) :
    tail p = weight p * ∑' u, (if Halts (p ++ u) then weight u else 0) :=
  tailOf_eq_weight_mul Halts p

theorem tail_le_weight (p : Word) : tail p ≤ weight p := tailOf_le_weight halts_prefixFree p

open Classical in
/-- Split the mass of the words extending `p` on the next bit. -/
theorem tail_eq (p : Word) :
    tail p = (if Halts p then weight p else 0) + (tail (p ++ [false]) + tail (p ++ [true])) :=
  tailOf_eq Halts p

theorem tail_of_halts {p : Word} (h : Halts p) : tail p = weight p :=
  tailOf_of_mem halts_prefixFree h

theorem tail_of_dead {p : Word} (h : ∀ u, ¬ Halts (p ++ u)) : tail p = 0 := tailOf_of_dead h

/-- A lower bound from explicit halting words. -/
theorem weight_le_omega_of_finset (F : Finset Word) (hF : ∀ w ∈ F, Halts w) :
    ∑ w ∈ F, weight w ≤ Ω := weight_le_tailOf_nil_of_finset F hF

end

end Chaitin.U
