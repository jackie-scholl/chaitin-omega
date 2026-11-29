import Chaitin.U2.BestSound
import Chaitin.U2.ChunksTest.B32T32D0.C000
import Chaitin.U2.ChunksTest.B32T32D0.C001
import Chaitin.U2.ChunksTest.B32T32D0.C002

/-! The certificate for Ω_U2 from the combined explorer with depth at most 32, text stopping
below 2^-32 and no data bits walked (td = 0), from 3 slices of the 460 jobs of `B32T32D0.splits`,
written by `omega u2-chunks-best 32 32 0`. Build it with
`lake build Chaitin.U2.ChunksTest.B32T32D0`. -/

open scoped ENNReal

namespace Chaitin.U2.ChunksTest

open Chaitin.U2

theorem B32T32D0.length : (u2Jobs B32T32D0.splits 32).length = 460 := by native_decide

theorem B32T32D0.total :
    u2JobsFromBest 1000 B32T32D0.E B32T32D0.Ed 32 B32T32D0.splits 0 =
      ⟨268469428, 0, 128118639624, 4541788463890388, 4541670217482240, 550, 110⟩ := by
  have e3 : u2JobsFromBest 1000 B32T32D0.E B32T32D0.Ed 32 B32T32D0.splits 460 = 0 :=
    u2JobsFromBest_of_length (Nat.le_of_eq B32T32D0.length)
  have e2 := u2JobsFromBest_step B32T32D0.C002.chunk e3
  have e1 := u2JobsFromBest_step B32T32D0.C001.chunk e2
  have e0 := u2JobsFromBest_step B32T32D0.C000.chunk e1
  exact e0.trans rfl

theorem omega2_bounds_B32T32D0 :
    (269526895 : ℝ≥0∞) / 2 ^ 32 ≤ Ω_U2 ∧ Ω_U2 ≤ 269526898 / 2 ^ 32 :=
  omega2_bounds_jobsBest B32T32D0.total rfl rfl

open Lean in
run_cmd do
  let axs ← collectAxioms ``omega2_bounds_B32T32D0
  let own := axs.filter (`Chaitin.U2.ChunksTest.B32T32D0).isPrefixOf
  unless own.size == 4 && axs.all fun a =>
      own.contains a || [``propext, ``Classical.choice, ``Quot.sound].contains a do
    throwError "unexpected axioms: {axs}"

end Chaitin.U2.ChunksTest
