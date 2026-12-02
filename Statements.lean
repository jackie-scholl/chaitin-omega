import Certificates.KernelPlain
import Certificates.KernelExamples
import Certificates.Examples
import Certificates.Paper
import Certificates.Run40
import Certificates.Run60
import Chaitin.U2.ParRun
import Chaitin.U2.BestSound
import Chaitin.U2.CountSound
import Chaitin.U2.Universal.Iff
import Chaitin.U2.Universal.Acceptable
import Chaitin.U2.Universal.Halting
import Chaitin.U2.Random.MartinLof
import Chaitin.U2.Random.Corollaries
import Chaitin.Computability.Measure

/-!
# The solution of `lake comparator`

The module that `comparator.json` names as `solution_module`: it imports the project's proofs of
the headline theorems that `Challenge.lean` states over Mathlib alone, and `lake comparator`
checks it against that challenge (see `docs/TRUST.md`). The statements
themselves, and their unfolded forms, are in `Challenge.lean`.

Below, `#print axioms` runs on each theorem of `comparator.json`, read from the file while this
module is built (the library `Statements` depends on `comparator.json`), and its output is
pinned: the standard three (`propext`, `Classical.choice`, `Quot.sound`), plus, for a computed
certificate, the axioms that its `native_decide` calls add. A theorem added to or removed from
`comparator.json`, or a change of its axioms, fails the build until the pin is updated.
-/

open Lean Elab Command

/--
info: 'Chaitin.U2.HaltsWith.unique' depends on axioms: [propext, Quot.sound]
---
info: 'Chaitin.U2.dom_Uf' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.mem_Uf' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.haltingProb_Uf' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.Ω_U2_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.Ω_U2_bounds_56' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Chaitin.U2.Ω_U2_bounds_56._native.native_decide.ax_1_1]
---
info: 'Chaitin.U2.Ω_U2_bounds_run_40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Chaitin.U2.Ω_U2_bounds_run_40._native.native_decide.ax_1_1,
 Chaitin.U2.Ω_U2_bounds_run_40._native.native_decide.ax_1_2]
---
info: 'Chaitin.U2.Ω_U2_bounds_run_60' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Chaitin.U2.Ω_U2_bounds_run_60._native.native_decide.ax_1_1,
 Chaitin.U2.Ω_U2_bounds_run_60._native.native_decide.ax_1_2]
---
info: 'Chaitin.U2.Ω_U2_bounds_plain_36' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.Ω_U2_pre_27' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.Ω_U2_pre_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Chaitin.U2.Ω_U2_bounds_56._native.native_decide.ax_1_1]
---
info: 'Chaitin.U2.Ω_U2_pre_40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Chaitin.U2.Ω_U2_bounds_44._native.native_decide.ax_1_1]
---
info: 'Chaitin.U2.Ω_U2_pre_49' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Chaitin.U2.Ω_U2_bounds_run_60._native.native_decide.ax_1_1,
 Chaitin.U2.Ω_U2_bounds_run_60._native.native_decide.ax_1_2]
---
info: 'Chaitin.U2.Ω_U2_bounds_jobs' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.u2RunValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.u2SliceValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.u2JobsFrom_tiles' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.u2RunSliced_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.Ω_U2_bounds_sliced' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.bitString_binPrefix_Ω_U2' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.bitString_binPrefix_Ω_U2_jobs' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.halts_table2_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.halts_table2_20' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.halts_table2_24' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.halts_table2_28' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.halts_counts_61' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Chaitin.U2.countU2_61._native.native_decide.ax_1_1]
---
info: 'Chaitin.U2.paper_partial_sums' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Chaitin.U2.countU2_61._native.native_decide.ax_1_1]
---
info: 'Chaitin.U2.paper_upper_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Chaitin.U2.Ω_U2_bounds_56._native.native_decide.ax_1_1]
---
info: 'Chaitin.U2.paper_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Chaitin.U2.Ω_U2_bounds_run_60._native.native_decide.ax_1_1,
 Chaitin.U2.Ω_U2_bounds_run_60._native.native_decide.ax_1_2]
---
info: 'Chaitin.U2.paper_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Chaitin.U2.Ω_U2_bounds_run_60._native.native_decide.ax_1_1,
 Chaitin.U2.Ω_U2_bounds_run_60._native.native_decide.ax_1_2]
---
info: 'Chaitin.U2.countU2_halts' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.countU2_exactBelow' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.countU2_maxEqs' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.aDead_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.halts_prefixFree' depends on axioms: [propext, Quot.sound]
---
info: 'Chaitin.U2.Ω_U2_le_half' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.AIT.IsOptimal.haltingProb_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.AIT.IsOptimal.exists_le_K_binPrefix_add' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.AIT.IsOptimal.mlRandom_iff_K' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.AIT.IsOptimal.haltingProb_mlRandom' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.Uf_isOptimal' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.Universal.turing_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.Universal.ait_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.Universal.turing_universal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.Universal.ait_universal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.Universal.acceptable' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.Universal.K_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.halts_re' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.halting_problem' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.not_computable_halting_time_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.exists_le_K_binPrefix_Ω_U2_add' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.mlRandom_binBit_Ω_U2' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.mlRandom_binBit_Ω_U2_cantor' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.mlRandom_iff_K' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.Ω_U2_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.binBit_Ω_U2_not_computable' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.Ω_U2_irrational' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.Ω_U2_ne_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.eq_binBit_Ω_U2_of_bitsValue' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.Random.MLRandom.finite_of_re' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.finite_of_re_binBit_Ω_U2' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.Random.coverMeasure_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.AIT.exists_kraftChaitin_machine' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.AIT.exists_kraftChaitin_machine_re' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.AIT.exists_kraftChaitin_machine_computable' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.AIT.IsOptimal.exists_partrec_halts_binPrefix' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.AIT.IsOptimal.exists_computableIn_halts' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.AIT.IsOptimal.exists_computable_tendsto_haltingProb' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.exists_partrec_halts_binPrefix_Ω_U2' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.exists_computableIn_halts_binBit_Ω_U2' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.exists_computable_tendsto_Ω_U2' depends on axioms: [propext, Classical.choice, Quot.sound]
---
info: 'Chaitin.U2.not_exists_computable_modulus_Ω_U2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#eval show CommandElabM Unit from do
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "no directory"
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "comparator.json")))
  let thms ← IO.ofExcept do (← (← cfg.getObjVal? "theorem_names").getArr?).mapM (·.getStr?)
  for t in thms do
    elabCommand (← `(#print axioms $(mkIdent t.toName)))
