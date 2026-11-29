import Chaitin.U2.BestSound
import Chaitin.U2.Chunks.B72T72D0.C000
import Chaitin.U2.Chunks.B72T72D0.C001
import Chaitin.U2.Chunks.B72T72D0.C002
import Chaitin.U2.Chunks.B72T72D0.C003
import Chaitin.U2.Chunks.B72T72D0.C004
import Chaitin.U2.Chunks.B72T72D0.C005
import Chaitin.U2.Chunks.B72T72D0.C006
import Chaitin.U2.Chunks.B72T72D0.C007
import Chaitin.U2.Chunks.B72T72D0.C008
import Chaitin.U2.Chunks.B72T72D0.C009
import Chaitin.U2.Chunks.B72T72D0.C010
import Chaitin.U2.Chunks.B72T72D0.C011
import Chaitin.U2.Chunks.B72T72D0.C012
import Chaitin.U2.Chunks.B72T72D0.C013
import Chaitin.U2.Chunks.B72T72D0.C014
import Chaitin.U2.Chunks.B72T72D0.C015

/-! The certificate for Ω_U2 from the combined explorer with depth at most 72, text stopping below 2^-72 and data below
2^-0, from 16 slices of the 476 jobs of `B72T72D0.splits`, written by `omega u2-chunks-best 72 72 0`
before the lower bound on open text, so with `u2JobsFromBest0`.
Build it with `lake build Chaitin.U2.Chunks.B72T72D0`. -/

open scoped ENNReal

namespace Chaitin.U2.Chunks

open Chaitin.U2

theorem B72T72D0.length : (u2Jobs B72T72D0.splits 72).length = 476 := by native_decide

theorem B72T72D0.total :
    u2JobsFromBest0 1000 4294967296 20282409603651670423947251286016 72 B72T72D0.splits 0 =
      ⟨295185273510135125925, 0, 10694540783077121, 4993688533737244826644698772, 4993688533737373577073710448, 45440245, 7850517⟩ := by
  have e16 : u2JobsFromBest0 1000 4294967296 20282409603651670423947251286016 72 B72T72D0.splits 476 = 0 :=
    u2JobsFromBest0_of_length (Nat.le_of_eq B72T72D0.length)
  have e15 := u2JobsFromBest0_step B72T72D0.C015.chunk e16
  have e14 := u2JobsFromBest0_step B72T72D0.C014.chunk e15
  have e13 := u2JobsFromBest0_step B72T72D0.C013.chunk e14
  have e12 := u2JobsFromBest0_step B72T72D0.C012.chunk e13
  have e11 := u2JobsFromBest0_step B72T72D0.C011.chunk e12
  have e10 := u2JobsFromBest0_step B72T72D0.C010.chunk e11
  have e9 := u2JobsFromBest0_step B72T72D0.C009.chunk e10
  have e8 := u2JobsFromBest0_step B72T72D0.C008.chunk e9
  have e7 := u2JobsFromBest0_step B72T72D0.C007.chunk e8
  have e6 := u2JobsFromBest0_step B72T72D0.C006.chunk e7
  have e5 := u2JobsFromBest0_step B72T72D0.C005.chunk e6
  have e4 := u2JobsFromBest0_step B72T72D0.C004.chunk e5
  have e3 := u2JobsFromBest0_step B72T72D0.C003.chunk e4
  have e2 := u2JobsFromBest0_step B72T72D0.C002.chunk e3
  have e1 := u2JobsFromBest0_step B72T72D0.C001.chunk e2
  have e0 := u2JobsFromBest0_step B72T72D0.C000.chunk e1
  exact e0.trans rfl

theorem omega2_bounds_B72T72D0 :
    (296347957225652117099 : ℝ≥0∞) / 2 ^ 72 ≤ Ω_U2 ∧ Ω_U2 ≤ 296347957225654637094 / 2 ^ 72 :=
  omega2_bounds_jobsBest0 B72T72D0.total rfl rfl

/--
info: 'Chaitin.U2.Chunks.omega2_bounds_B72T72D0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 B72T72D0.length._native.native_decide.ax_1_1,
 B72T72D0.C000.chunk._native.native_decide.ax_1_1,
 B72T72D0.C001.chunk._native.native_decide.ax_1_1,
 B72T72D0.C002.chunk._native.native_decide.ax_1_1,
 B72T72D0.C003.chunk._native.native_decide.ax_1_1,
 B72T72D0.C004.chunk._native.native_decide.ax_1_1,
 B72T72D0.C005.chunk._native.native_decide.ax_1_1,
 B72T72D0.C006.chunk._native.native_decide.ax_1_1,
 B72T72D0.C007.chunk._native.native_decide.ax_1_1,
 B72T72D0.C008.chunk._native.native_decide.ax_1_1,
 B72T72D0.C009.chunk._native.native_decide.ax_1_1,
 B72T72D0.C010.chunk._native.native_decide.ax_1_1,
 B72T72D0.C011.chunk._native.native_decide.ax_1_1,
 B72T72D0.C012.chunk._native.native_decide.ax_1_1,
 B72T72D0.C013.chunk._native.native_decide.ax_1_1,
 B72T72D0.C014.chunk._native.native_decide.ax_1_1,
 B72T72D0.C015.chunk._native.native_decide.ax_1_1]
-/
#guard_msgs in #print axioms omega2_bounds_B72T72D0

end Chaitin.U2.Chunks
