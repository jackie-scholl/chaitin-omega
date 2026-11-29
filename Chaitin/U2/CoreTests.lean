import Lean
import Chaitin.U2.Syntax
import Chaitin.U2.Machine
import Chaitin.U2.Count
import Chaitin.U2.Dead
import Chaitin.U2.DeadFast
import Chaitin.U2.Explore
import Chaitin.U2.Potential
import Chaitin.U2.Jobs
import Chaitin.U2.TextDead
import Chaitin.U2.DataBound
import Chaitin.U2.Adaptive
import Chaitin.U2.LowPot
import Chaitin.U2.Best

/-!
The computational core `ChaitinCore` stays free of Mathlib: this module imports every root of
`ChaitinCore` in `lakefile.toml` (keep the two lists the same) and fails if any module they import
is part of Mathlib.
-/

open Lean in
run_cmd do
  let ms := (← getEnv).header.moduleNames.filter (`Mathlib).isPrefixOf
  unless ms.isEmpty do
    throwError "ChaitinCore imports Mathlib: {ms.toList.take 5}"
