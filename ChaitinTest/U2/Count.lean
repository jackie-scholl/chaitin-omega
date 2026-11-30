import Chaitin.U2.CountCorrect

/-!
# Tests of the proved counter `countU2`

`countU2_halts` turns a run of `countU2` with no undecided run into the number of halting words
of each length, as `halts_table2_counts` does with `haltsAt`: here up to 40 bits, Table 2 of
Calude & Dinneen (2007) to 40 bits. `countU2_maxEqs` does the same for the most executions of
`=`.
-/

namespace Chaitin.U2.CountTests

/-- What the tests below read off `countU2 40 10000`, evaluated in one run. -/
theorem count_40 :
    (countU2 40 10000).unknown.all (· == 0) = true ∧
      (countU2 40 10000).halts.toList =
        [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0, 4, 0, 0, 0, 10,
          72, 0, 40, 20, 32, 0, 0, 212, 90, 609, 9, 473] ∧
      (countU2 40 10000).maxEqs = 4 ∧ (countU2 40 10000).maxEqsWord = "!a=a,b,a%0001" := by
  native_decide

/-- The number of halting words of each length up to 40 bits is Table 2's. -/
theorem halts_counts_40 :
    (List.range 41).map (fun L => {w : Word | w.length = L ∧ Halts w}.ncard) =
      [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0, 4, 0, 0, 0, 10,
        72, 0, 40, 20, 32, 0, 0, 212, 90, 609, 9, 473] := by
  rw [← countU2_halts count_40.1]
  exact count_40.2.1

/-- No halting word of up to 40 bits executes `=` more than 4 times. -/
theorem maxEqs_40 : ∀ w e, w.length ≤ 40 → HaltEqs w e → e ≤ 4 := by
  have h := (countU2_maxEqs (R := 40) (fuel := 10000) (L := 40) le_rfl fun k _ =>
    countU2_unknown_zero count_40.1 k).1
  rw [count_40.2.2.1] at h
  exact h

/-- `!a=a,b,a%` with data `0001` (40 bits) executes `=` 4 times. -/
theorem haltEqs_40 : HaltEqs (u2!"!a=a,b,a%" ++ [false, false, false, true]) 4 :=
  haltEqs_of_within (n := 100) (by decide)

/-- `!a=a,b,a%` with data `0…01` (75 bits) executes `=` 39 times. -/
theorem haltEqs_75 : HaltEqs (u2!"!a=a,b,a%" ++ (List.replicate 38 false ++ [true])) 39 :=
  haltEqs_of_within (n := 1000) (by native_decide)

/--
info: 'Chaitin.U2.CountTests.halts_counts_40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 count_40._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms halts_counts_40

end Chaitin.U2.CountTests
