import Chaitin.Computability.EncIn
import Chaitin.Computability.Machine
import Chaitin.Computability.Measure
import Chaitin.Computability.MartinLof
import Chaitin.Computability.RandomFacts
import Chaitin.Computability.Search
import Chaitin.Compile.PartrecTM2

/-!
# Tests for the machine-independent theory

* small values of the word codings;
* the axioms of the headline theorems.
-/

namespace Chaitin.Tests

open Chaitin.Random

/-! ## Word codings -/

example : bitsVal [true, false, true] = 5 := by decide
example : prefixNum [true, false] = 6 := by decide
example : numeral 4 5 = [false, true, false, true] := by decide
example : encIn 2 = [true, true, true, false, false] := by decide

/-! ## Axioms -/

/-- info: 'Chaitin.prefixFree_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms prefixFree_iff

/-- info: 'Chaitin.kraft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kraft

/-- info: 'Chaitin.K_le_of_computes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K_le_of_computes

/-- info: 'Chaitin.Random.IsOptimal.of_simulation'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsOptimal.of_simulation

/-- info: 'Chaitin.Random.IsOptimal.kraft_chaitin'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsOptimal.kraft_chaitin

/-- info: 'Chaitin.Random.IsOptimal.kraft_chaitin_re'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsOptimal.kraft_chaitin_re

/-- info: 'Chaitin.Random.exists_kraftChaitin_machine'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_kraftChaitin_machine

/-- info: 'Chaitin.Random.exists_kraftChaitin_machine_re'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_kraftChaitin_machine_re

/-- info: 'Chaitin.Random.exists_kraftChaitin_machine_computable'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_kraftChaitin_machine_computable

/-- info: 'Chaitin.Random.IsOptimal.kraft_chaitin_computable'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsOptimal.kraft_chaitin_computable

/-- info: 'Chaitin.Random.coverMeasure_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coverMeasure_le

/-- info: 'Chaitin.Random.IsOptimal.K_of_mlRandom'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsOptimal.K_of_mlRandom

/-- info: 'Chaitin.Random.IsOptimal.mlRandom_iff_K'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsOptimal.mlRandom_iff_K

/-- info: 'Chaitin.Random.IsOptimal.omega_pos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsOptimal.omega_pos

/-- info: 'Chaitin.Random.MLRandom.not_computable'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MLRandom.not_computable

/-- info: 'Chaitin.Random.IsOptimal.omega_irrational'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsOptimal.omega_irrational

/-- info: 'Chaitin.Random.IsOptimal.omega_ne_dyadic'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsOptimal.omega_ne_dyadic

/-- info: 'Chaitin.Random.IsOptimal.binFloor_lt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsOptimal.binFloor_lt

/-- info: 'Chaitin.Random.bitsValue_binBit'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bitsValue_binBit

/-- info: 'Chaitin.Random.IsOptimal.eq_binBit_of_bitsValue'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsOptimal.eq_binBit_of_bitsValue

/-- info: 'Chaitin.Random.IsOptimal.chaitin'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsOptimal.chaitin

/-- info: 'Chaitin.Random.IsOptimal.omega_mlRandom'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsOptimal.omega_mlRandom

/-- info: 'Chaitin.Random.MLTest.ofCantor'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MLTest.ofCantor

/-- info: 'Chaitin.Random.coverMeasure_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coverMeasure_eq

/-- info: 'Chaitin.Random.IsOptimal.mlRandom_of_K'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsOptimal.mlRandom_of_K

/-- info: 'Chaitin.Random.IsOptimal.omega_lt_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsOptimal.omega_lt_one

/-- info: 'Chaitin.Random.IsOptimal.omega_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsOptimal.omega_le_one

/-- info: 'Chaitin.exists_domSearch'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_domSearch

/-- info: 'Chaitin.turing_of_ait'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms turing_of_ait

/-- info: 'Chaitin.Compile.outVal_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Compile.outVal_eq

end Chaitin.Tests
