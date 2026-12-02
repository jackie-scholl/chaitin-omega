module

public import Chaitin.U2.BestSound
public import Chaitin.U2.LowPotCheck

/-!
# The combined explorer with literal tables

`u2Bounds` builds its two tables itself: the potential's by `potRounds` rounds of value iteration
(`mkPotTable`) and the lower one by `slRounds` (`slTable`). The kernel shares nothing between
the rounds, so it cannot run them. Here the tables are given instead, packed into one number of
32 bits an entry (`unpackAt`): the kernel reads an entry of an array literal in time linear in its
index, and an entry of a number in a few big-number operations. A literal table needs only to be
checked once: the potential's to be a super-solution (`okPacked`, which is `PotTable.ok`), the
lower one a sub-solution (`slOk`, `Chaitin.U2.loSoundN_of_slOk`).

The kernel still cannot run `u2Bounds` with literal tables: the graphs of `dataBound` (`bBuild`)
and the search of `aDead` keep a `Std.HashMap` or `Std.HashSet`, which it cannot reduce.
`u2BoundsKernel N` keeps only the parts that the kernel can run (`kernelParts`): the dead check
without `aDead`, the text check and the potential packed in `N`, with no data charge and no
lower potential (`Ω_U2_bounds_kernel`). Its upper bounds are close to those of `u2Bounds`, and
its lower bounds those of the plain explorer.

`litTablesSource` writes `Chaitin/U2/LitTablesData.lean`, the tables of `mkPotTable potRounds`
and `slTable`.
-/

@[expose] public section

open scoped ENNReal

namespace Chaitin.U2

/-! ## Packed tables -/

/-- Entry `i` of a table packed into `N`, 32 bits an entry. -/
def unpackAt (N i : Nat) : Nat := N >>> (32 * i) % 2 ^ 32

/-- The table of `keyCount` entries packed into `N`. -/
def unpack (N : Nat) : Array Nat := ((List.range keyCount).map (unpackAt N)).toArray

/-- `PotTable.potT` of the table packed into `N`, without building it (`potT_unpack`). -/
def potPacked (N : Nat) (s : PState) : Nat :=
  match s.kidx with
  | some i => unpackAt N i
  | none => potD

/-- `PotTable.next` of the table packed into `N`. -/
def nextPacked (N : Nat) (s : PState) : Nat :=
  (List.finRange 16).foldr (init := 0) fun c acc =>
    (match feed s c with
      | none => 0
      | some s' => potPacked N s') + acc

/-- `PotTable.ok` of the table packed into `N` (`ok_unpack`). -/
def okPacked (N : Nat) : Bool := allKeys.all fun k => nextPacked N k ≤ 16 * potPacked N k

theorem potT_unpack (N : Nat) : (PotTable.mk (unpack N)).potT = potPacked N := by
  funext s
  unfold PotTable.potT potPacked
  cases h : s.kidx with
  | none => rfl
  | some i =>
    have hi := (PState.ofIdx_kidx h).1
    simp [unpack, Array.getD_eq_getD_getElem?, hi]

theorem ok_unpack (N : Nat) : (PotTable.mk (unpack N)).ok = okPacked N := by
  simp only [PotTable.ok, PotTable.next, potT_unpack, okPacked, nextPacked]
  rfl

theorem potPacked_sound {N : Nat} (hok : okPacked N = true) : Pot.UpperSound (potPacked N) := by
  intro p s ho
  rw [← potT_unpack]
  exact tailOf_le_potT _ (by rw [ok_unpack]; exact hok) ho

/-! ## The parts that the kernel can run -/

theorem Charger.full_sound : Charger.full.Sound :=
  ⟨fun _ _ => True, fun _ _ => trivial, fun _ _ _ _ => ⟨trivial, fun _ _ _ _ _ _ h => nomatch h⟩⟩

/-- The parts of the combined explorer that the kernel can run: the dead check without `aDead`,
the text check and the potential packed into `N`, with no data charge (`Charger.full`) and no
lower potential. -/
def kernelParts (N : Nat) : Parts Unit where
  dead := deadWith deadCap deadBudget false deadCap deadBudget
  chk := textCheck
  ch := Charger.full
  pot := potPacked N
  potL := fun _ => 0

/-- The kit of `kernelParts N`, for a super-solution packed into `N`. -/
def kernelKit (N : Nat) (hok : okPacked N = true) : Kit Unit where
  toParts := kernelParts N
  dead_ok := deadWith_sound
  chk_ok := textCheck_sound
  ch_ok := Charger.full_sound
  pot_ok := potPacked_sound hok
  potL_ok := fun _ _ _ => by simp [kernelParts]

/-- `(lo, hi)` from `kernelParts N`: `lo / 2^R ≤ Ω_U2 ≤ hi / 2^R` (`Ω_U2_bounds_kernel`). -/
def u2BoundsKernel (N fuel R E Ed : Nat) : Nat × Nat :=
  let t := u2TallyWith (kernelParts N) fuel R E Ed
  (t.lo potD, t.hi potD)

/-- **Bounds on `Ω_U2` from the parts of the combined explorer that the kernel can run**, for
any potential table packed into `N` that `okPacked` accepts. -/
theorem Ω_U2_bounds_kernel (N : Nat) (hok : okPacked N = true) (fuel R E Ed lo hi : Nat)
    (h : u2BoundsKernel N fuel R E Ed = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R := by
  simp only [u2BoundsKernel, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact Ω_U2_bounds_with (kernelKit N hok) fuel R E Ed

/-! ## Writing the literals -/

/-- `a` packed into one number, 32 bits an entry, the inverse of `unpack` for `keyCount` entries
below `2^32`. -/
def pack (a : Array Nat) : Nat := a.toList.foldr (fun x n => x + n <<< 32) 0

/-- `n` as a hexadecimal literal. -/
def hexLit (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- The text of `Chaitin/U2/LitTablesData.lean`: the tables of `mkPotTable potRounds` and
`slTable`, packed. -/
def litTablesSource : String :=
  "module\n\npublic import Chaitin.U2.Potential\n\n" ++
  "/-!\n# The tables of the combined explorer as literals\n\n" ++
  "Written by `Chaitin.U2.litTablesSource`: `mkPotTable potRounds` and `slTable`, packed into\n" ++
  "one number each, 32 bits an entry (`Chaitin.U2.unpackAt`). `ChaitinTest/U2/LitTables.lean`\n" ++
  "checks them.\n-/\n\n" ++
  "@[expose] public section\n\nnamespace Chaitin.U2\n\n" ++
  "/-- The table of `mkPotTable potRounds`, packed. -/\n" ++
  s!"def potTablePacked : Nat :=\n  {hexLit (pack (mkPotTable potRounds).T)}\n\n" ++
  "/-- The table `slTable`, packed. -/\n" ++
  s!"def slTablePacked : Nat :=\n  {hexLit (pack slTable)}\n\n" ++
  "end Chaitin.U2\n"

end Chaitin.U2
