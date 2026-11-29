import Chaitin.U2.JobsSound
import Chaitin.U2.Digits
import Chaitin.U2.Chunks.D72K4.C000
import Chaitin.U2.Chunks.D72K4.C001
import Chaitin.U2.Chunks.D72K4.C002
import Chaitin.U2.Chunks.D72K4.C003
import Chaitin.U2.Chunks.D72K4.C004
import Chaitin.U2.Chunks.D72K4.C005
import Chaitin.U2.Chunks.D72K4.C006
import Chaitin.U2.Chunks.D72K4.C007
import Chaitin.U2.Chunks.D72K4.C008
import Chaitin.U2.Chunks.D72K4.C009
import Chaitin.U2.Chunks.D72K4.C010
import Chaitin.U2.Chunks.D72K4.C011
import Chaitin.U2.Chunks.D72K4.C012
import Chaitin.U2.Chunks.D72K4.C013
import Chaitin.U2.Chunks.D72K4.C014
import Chaitin.U2.Chunks.D72K4.C015

/-! The certificate for Ω_U2 with text of at most 72 bits and data to 76 bits, from 16 slices of
the 526 jobs of `D72K4.splits`, written by `omega u2-chunks 72 4`. Build it with
`lake build Chaitin.U2.Chunks.D72K4`. -/

open scoped ENNReal

namespace Chaitin.U2.Chunks

open Chaitin.U2

theorem D72K4.length : (u2Jobs D72K4.splits 72).length = 526 := by native_decide

theorem D72K4.total :
    u2JobsFrom 1000 4 72 D72K4.splits 0 = ⟨4741567315610379263291, 212603121254833744, 54769545, 288820⟩ := by
  have e16 : u2JobsFrom 1000 4 72 D72K4.splits 526 = 0 :=
    u2JobsFrom_of_length (Nat.le_of_eq D72K4.length)
  have e15 := u2JobsFrom_step D72K4.C015.chunk e16
  have e14 := u2JobsFrom_step D72K4.C014.chunk e15
  have e13 := u2JobsFrom_step D72K4.C013.chunk e14
  have e12 := u2JobsFrom_step D72K4.C012.chunk e13
  have e11 := u2JobsFrom_step D72K4.C011.chunk e12
  have e10 := u2JobsFrom_step D72K4.C010.chunk e11
  have e9 := u2JobsFrom_step D72K4.C009.chunk e10
  have e8 := u2JobsFrom_step D72K4.C008.chunk e9
  have e7 := u2JobsFrom_step D72K4.C007.chunk e8
  have e6 := u2JobsFrom_step D72K4.C006.chunk e7
  have e5 := u2JobsFrom_step D72K4.C005.chunk e6
  have e4 := u2JobsFrom_step D72K4.C004.chunk e5
  have e3 := u2JobsFrom_step D72K4.C003.chunk e4
  have e2 := u2JobsFrom_step D72K4.C002.chunk e3
  have e1 := u2JobsFrom_step D72K4.C001.chunk e2
  have e0 := u2JobsFrom_step D72K4.C000.chunk e1
  exact e0.trans rfl

theorem omega2_bounds_D72K4 :
    (4741567315610379263291 : ℝ≥0∞) / 2 ^ (72 + 4) ≤ Ω_U2 ∧ Ω_U2 ≤ 4741567315610483822178 / 2 ^ (72 + 4) :=
  omega2_bounds_jobs D72K4.total rfl rfl

/--
info: 'Chaitin.U2.Chunks.omega2_bounds_D72K4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 D72K4.length._native.native_decide.ax_1_1,
 D72K4.C000.chunk._native.native_decide.ax_1_1,
 D72K4.C001.chunk._native.native_decide.ax_1_1,
 D72K4.C002.chunk._native.native_decide.ax_1_1,
 D72K4.C003.chunk._native.native_decide.ax_1_1,
 D72K4.C004.chunk._native.native_decide.ax_1_1,
 D72K4.C005.chunk._native.native_decide.ax_1_1,
 D72K4.C006.chunk._native.native_decide.ax_1_1,
 D72K4.C007.chunk._native.native_decide.ax_1_1,
 D72K4.C008.chunk._native.native_decide.ax_1_1,
 D72K4.C009.chunk._native.native_decide.ax_1_1,
 D72K4.C010.chunk._native.native_decide.ax_1_1,
 D72K4.C011.chunk._native.native_decide.ax_1_1,
 D72K4.C012.chunk._native.native_decide.ax_1_1,
 D72K4.C013.chunk._native.native_decide.ax_1_1,
 D72K4.C014.chunk._native.native_decide.ax_1_1,
 D72K4.C015.chunk._native.native_decide.ax_1_1]
-/
#guard_msgs in #print axioms omega2_bounds_D72K4

/-- **The first 48 bits of Ω_U2**, fixed by `omega2_bounds_D72K4` (`Ω2pre_of_bounds`). Added by
hand: `omega u2-chunks 72 4` does not write it. -/
theorem omega2_pre_48 :
    Ω2pre 48 = Chaitin.Random.numeral 48 0b000100000001000010100111011100001111101001011011 :=
  Ω2pre_of_bounds (by decide) omega2_bounds_D72K4 (by decide) (by decide)

end Chaitin.U2.Chunks
