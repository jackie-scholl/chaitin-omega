import Chaitin.U2.Random.MartinLof
import Chaitin.U2.Random.Corollaries

/-!
# Tests for the randomness of Ω_U2

* `haltReg` on small words, against runs worked out by hand;
* the axioms of the headline theorems.
-/

namespace Chaitin.U2.Tests

/-! ## `haltReg` -/

/-- `%` halts at its first step, with `a = 0`. -/
example : haltReg 0 (u2!"%") = some 0 := by decide

/-- `&a,1%` sets `a` to `1` in step 1 and halts at step 2. -/
example : haltReg 1 (u2!"&a,1%") = some 1 := by decide
example : haltReg 0 (u2!"&a,1%") = none := by decide
example : haltReg 2 (u2!"&a,1%") = none := by decide

/-- `!a%` with data `1` reads `a = 1` and halts at step 2; without data it reads past the end. -/
example : haltReg 1 (u2!"!a%" ++ [true]) = some 1 := by decide
example : haltReg 1 (u2!"!a%") = none := by decide

/-- A word starting with `0` is not a program. -/
example : decode [false, true, false, true] = none := by decide

/-! ## Axioms -/

/-- info: 'Chaitin.U2.Uf_partrec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Uf_partrec

/-- info: 'Chaitin.U2.halts_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms halts_re

/-- info: 'Chaitin.U2.Ω_U2_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ω_U2_le_half

/-- info: 'Chaitin.U2.Ω_U2_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ω_U2_lt_one

/-- info: 'Chaitin.U2.Uf_isOptimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Uf_isOptimal

/-- info: 'Chaitin.U2.exists_le_K_binPrefix_Ω_U2_add'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_le_K_binPrefix_Ω_U2_add

/-- info: 'Chaitin.U2.kraft_chaitin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kraft_chaitin

/-- info: 'Chaitin.U2.mlRandom_of_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlRandom_of_K

/-- info: 'Chaitin.U2.mlRandom_binBit_Ω_U2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlRandom_binBit_Ω_U2

/-- info: 'Chaitin.U2.mlRandom_binBit_Ω_U2_cantor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlRandom_binBit_Ω_U2_cantor

/-- info: 'Chaitin.U2.Ω_U2_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ω_U2_pos

/-- info: 'Chaitin.U2.mlRandom_iff_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mlRandom_iff_K

/-- info: 'Chaitin.U2.binBit_Ω_U2_not_computable'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binBit_Ω_U2_not_computable

/-- info: 'Chaitin.U2.Ω_U2_irrational'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ω_U2_irrational

/-- info: 'Chaitin.U2.Ω_U2_ne_dyadic'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ω_U2_ne_dyadic

/-- info: 'Chaitin.U2.bitsVal_binPrefix_Ω_U2_lt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bitsVal_binPrefix_Ω_U2_lt

/-- info: 'Chaitin.U2.bitsValue_binBit_Ω_U2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bitsValue_binBit_Ω_U2

/-- info: 'Chaitin.U2.eq_binBit_Ω_U2_of_bitsValue'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_binBit_Ω_U2_of_bitsValue

end Chaitin.U2.Tests
