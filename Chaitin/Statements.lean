import Chaitin.U2.Examples
import Chaitin.U2.ParRun
import Chaitin.U2.Universal.Turing
import Chaitin.U2.Random.MartinLof
import Chaitin.Computability.Measure

/-!
# The headline results, for an auditor

This module restates what the project proves, for someone who wants to check the claims without
reading the proofs. It defines nothing and proves nothing new: each `example` repeats the
statement of a headline theorem with the project's definitions unfolded as far as is practical,
and Lean checks that the theorem proves it. Each definition the statements use is printed by
`#print`, pinned by `#guard_msgs`, so the text below is what Lean elaborates. Each theorem's
axioms are pinned too: the standard three (`propext`, `Classical.choice`, `Quot.sound`), plus,
for a computed certificate, the one axiom that its `native_decide` call adds.

What remains to be trusted is the definition of the machine: the parser `decode` and the step
function `run` in `Chaitin/U2/Syntax.lean` and `Chaitin/U2/Machine.lean`, against Calude and
Dinneen's description, and Mathlib's definitions of `tsum`, `Partrec`, `REPred` and the measure.
-/

open scoped ENNReal

namespace Chaitin.Statements

open Chaitin Chaitin.Random Chaitin.U2 Chaitin.U2.Universal Chaitin.Compile

/-! ## Ω_U2 -/

/--
info: def Chaitin.U2.Ω_U2 : ℝ≥0∞ :=
tailOf Halts []
-/
#guard_msgs in
#print Ω_U2

/--
info: def Chaitin.tailOf : (List Bool → Prop) → List Bool → ℝ≥0∞ :=
fun S p ↦ ∑' (u : List Bool), if S (p ++ u) then weight (p ++ u) else 0
-/
#guard_msgs in
#print tailOf

/--
info: def Chaitin.weight : List Bool → ℝ≥0∞ :=
fun w ↦ 2⁻¹ ^ w.length
-/
#guard_msgs in
#print weight

/--
info: def Chaitin.U2.Halts : Word → Prop :=
fun w ↦ ∃ P d, decode w = some (P, d) ∧ ∃ n, run P n (P.start d) = Result.halt
-/
#guard_msgs in
#print Halts

open Classical in
/-- `Ω_U2` is the sum of `2^{-|w|}` over the words `w` on which U2 halts. -/
example : Ω_U2 = ∑' w : List Bool, if Halts w then (2⁻¹ : ℝ≥0∞) ^ w.length else 0 := rfl

/-! ## Bounds -/

/-- The bounds functions are sound: whatever `u2JobsFrom` returns gives a lower and an upper
bound on `Ω_U2`. -/
example {fuel E Ed R : ℕ} {splits : List (List ℕ)} {t : Weights} {lo hi : ℕ}
    (h : u2JobsFrom fuel E Ed R splits 0 = t) (hlo : t.lo potD = lo) (hhi : t.hi potD = hi) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R :=
  omega2_bounds_jobs h hlo hhi

/-- info: 'Chaitin.U2.omega2_bounds_jobs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms omega2_bounds_jobs

/-- What `omega u2-run` computes, `u2RunValue` (`Chaitin.U2.ParRun`: the jobs valued in parallel
tasks), has the weights of `u2JobsFrom … 0`, so the bounds it prints are those above. -/
example (fuel E Ed R : ℕ) (splits : List (List ℕ)) :
    (u2RunValue fuel E Ed R splits).weights = u2JobsFrom fuel E Ed R splits 0 :=
  u2RunValue_eq fuel E Ed R splits

/-- info: 'Chaitin.U2.u2RunValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms u2RunValue_eq

open Classical in
/-- The deepest certificate of the default build. -/
example :
    (4521910968407822 : ℝ≥0∞) / 2 ^ 56 ≤
        ∑' w : List Bool, (if Halts w then (2⁻¹ : ℝ≥0∞) ^ w.length else 0) ∧
      ∑' w : List Bool, (if Halts w then (2⁻¹ : ℝ≥0∞) ^ w.length else 0) ≤
        (4521910968410092 : ℝ≥0∞) / 2 ^ 56 :=
  omega2_bounds_56

/--
info: 'Chaitin.U2.omega2_bounds_56' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_56._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms omega2_bounds_56

/--
info: def Chaitin.binBit : ℝ≥0∞ → ℕ → Bool :=
fun x n ↦ decide (binA x (n + 1) % 2 = 1)
-/
#guard_msgs in
#print binBit

/--
info: def Chaitin.binA : ℝ≥0∞ → ℕ → ℕ :=
fun x n ↦ ⌊x.toReal * 2 ^ n⌋₊
-/
#guard_msgs in
#print binA

/-- The first 38 bits of `Ω_U2`, bit `n` being `⌊2^{n+1} Ω_U2⌋ mod 2`. -/
example : (List.range 38).map (fun n => decide (⌊Ω_U2.toReal * 2 ^ (n + 1)⌋₊ % 2 = 1)) =
    [false, false, false, true, false, false, false, false, false, false, false, true, false,
      false, false, false, true, false, true, false, false, true, true, true, false, true, true,
      true, false, false, false, false, true, true, true, true, true, false] :=
  omega2_pre_38.trans (by decide)

/--
info: 'Chaitin.U2.omega2_pre_38' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 omega2_bounds_56._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms omega2_pre_38

/-! ## Universality -/

/--
info: def Chaitin.U2.HaltsWith : Word → ℕ → Prop :=
fun w y ↦
  ∃ P d, decode w = some (P, d) ∧ ∃ n c, run P n (P.start d) = Result.next c ∧ step P c = Result.halt ∧ c.get 0 = y
-/
#guard_msgs in
#print HaltsWith

/-- The output decoding: `outDec y` reads `y` in base 128, digit `3` as bit `0` and digit `4`
as bit `1`, from the least significant digit, up to the first other digit. -/
example (y : ℕ) : outDec y =
    if y % 128 = 3 ∨ y % 128 = 4 then 2 * outDec (y / 128) + (y % 128 - 3) else 0 := by
  rw [outDec]

/-- `Uf`, U2 as a partial function, is defined exactly on the words on which U2 halts. -/
example (w : List Bool) : (Uf w).Dom ↔ Halts w := Iff.rfl

/-- Its value is `outDec` of register `a` at the halt. -/
example (w : List Bool) (m : ℕ) : m ∈ Uf w ↔ ∃ y, HaltsWith w y ∧ outDec y = m := mem_Uf

/--
info: def Chaitin.Random.ΩOf : (List Bool →. ℕ) → ℝ≥0∞ :=
fun M ↦ ∑' (w : List Bool), if (M w).Dom then weight w else 0
-/
#guard_msgs in
#print ΩOf

/-- The halting probability of `Uf` as a partial function is `Ω_U2`. -/
example : ΩOf Uf = Ω_U2 := ΩOf_Uf

/-- U2 is a universal Turing machine: every partial computable function is computed by a text,
with the argument encoded by `encIn` as data. -/
example (g : ℕ →. ℕ) (hg : Partrec g) :
    ∃ t : Text, ∀ n : ℕ, Uf (t.toBits ++ encIn n) = g n :=
  U2_turing_universal g hg

/--
info: 'Chaitin.U2.Universal.U2_turing_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms U2_turing_universal

/-- U2 is a universal prefix-free machine: every partial computable function with a prefix-free
domain is simulated by a text. -/
example (C : List Bool →. ℕ) (hC : Partrec C) (hpf : ∀ u v, (C u).Dom → (C (u ++ v)).Dom → v = []) :
    ∃ σ : Text, ∀ x : List Bool, Uf (σ.toBits ++ x) = C x :=
  U2_ait_universal C hC hpf

/--
info: 'Chaitin.U2.Universal.U2_ait_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms U2_ait_universal

/--
info: def Chaitin.K : (List Bool →. ℕ) → ℕ → ℕ∞ :=
fun V y ↦ ⨅ w, ⨅ (_ : y ∈ V w), ↑w.length
-/
#guard_msgs in
#print K

/-- The invariance theorem: the prefix complexity on U2 is at most that on any prefix-free
machine plus a constant. -/
example (C : List Bool →. ℕ) (hC : Partrec C) (hpf : ∀ u v, (C u).Dom → (C (u ++ v)).Dom → v = []) :
    ∃ σ : Text, ∀ y, K Uf y ≤ K C y + 4 * σ.length :=
  K_invariance C hC hpf

/--
info: 'Chaitin.U2.Universal.K_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms K_invariance

/-! ## Randomness -/

/-- Chaitin's theorem: the first `n` bits of `Ω_U2` have prefix complexity at least `n - c`. -/
example : ∃ c : ℕ, ∀ n : ℕ,
    (n : ℕ∞) ≤ K Uf (Encodable.encode ((List.range n).map (binBit Ω_U2))) + c :=
  chaitin

/--
info: 'Chaitin.U2.chaitin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms chaitin

/--
info: structure Chaitin.Random.MLTest : Type
number of parameters: 0
fields:
  Chaitin.Random.MLTest.V : ℕ → List Bool → Prop
  Chaitin.Random.MLTest.re : REPred fun p ↦ self.V p.1 p.2
  Chaitin.Random.MLTest.small : ∀ (k : ℕ), coverMeasure (self.V k) ≤ 2⁻¹ ^ k
constructor:
  Chaitin.Random.MLTest.mk (V : ℕ → List Bool → Prop) (re : REPred fun p ↦ V p.1 p.2)
    (small : ∀ (k : ℕ), coverMeasure (V k) ≤ 2⁻¹ ^ k) : MLTest
-/
#guard_msgs in
#print MLTest

/--
info: def Chaitin.Random.coverMeasure : (List Bool → Prop) → ℝ≥0∞ :=
fun S ↦ ∑' (w : List Bool), if MinimalPrefix S w then weight w else 0
-/
#guard_msgs in
#print coverMeasure

/--
info: def Chaitin.Random.MinimalPrefix : (List Bool → Prop) → List Bool → Prop :=
fun S w ↦ S w ∧ ∀ (u v : List Bool), u ++ v = w → v ≠ [] → ¬S u
-/
#guard_msgs in
#print MinimalPrefix

/--
info: def Chaitin.Random.cantor : MeasureTheory.Measure (ℕ → Bool) :=
MeasureTheory.Measure.infinitePi fun x ↦ coin
-/
#guard_msgs in
#print cantor

/--
info: def Chaitin.Random.coin : MeasureTheory.Measure Bool :=
ProbabilityTheory.uniformOn Set.univ
-/
#guard_msgs in
#print coin

/-- The measure of a test's level is the fair-coin measure of the sequences it covers. -/
example (S : List Bool → Prop) :
    coverMeasure S = cantor {x | ∃ n, S ((List.range n).map x)} :=
  coverMeasure_eq S

/-- `Ω_U2` is Martin-Löf random: its bits pass every Martin-Löf test. -/
example : ∀ T : MLTest, ∃ k, ∀ n, ¬ T.V k ((List.range n).map (binBit Ω_U2)) :=
  omega_mlRandom

/--
info: 'Chaitin.U2.omega_mlRandom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms omega_mlRandom

/-- The same in the textbook form, against the fair-coin measure: for every uniformly c.e.
family of open sets `Vₖ` of measure at most `2^{-k}`, the bits of `Ω_U2` are outside some `Vₖ`. -/
example (V : ℕ → List Bool → Prop) (re : REPred fun p : ℕ × List Bool => V p.1 p.2)
    (small : ∀ k, cantor {x | ∃ n, V k ((List.range n).map x)} ≤ 2⁻¹ ^ k) :
    (fun n => binBit Ω_U2 n) ∉ ⋂ k, {x | ∃ n, V k ((List.range n).map x)} :=
  omega_mlRandom_cantor V re small

/--
info: 'Chaitin.U2.omega_mlRandom_cantor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms omega_mlRandom_cantor

end Chaitin.Statements
