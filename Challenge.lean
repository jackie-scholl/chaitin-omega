module

public import Mathlib.Computability.RecursiveIn
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Real.Irrational
public import Challenge.Binary
public import Challenge.Bits
public import Challenge.Core
public import Challenge.KraftChaitin
public import Challenge.Paper
public import Challenge.Theory

/-!
# The challenge: the headline statements over Mathlib alone

This file and the modules of `Challenge/` import Mathlib and nothing of the project. They define,
from scratch and under the project's names, everything the headline theorems state: the machine
U2 (`Challenge/Core.lean`, copied from `Chaitin/U2/Syntax.lean` and `Chaitin/U2/Machine.lean`),
the data of the paper (`Challenge/Paper.lean`, copied from `Chaitin/U2/Paper.lean`), the fixed
bits that `omega` prints (`Challenge/Bits.lean`, copied from `Chaitin/Computability/Bits.lean`),
words and their weights, binary digits, machines as partial functions, prefix complexity, optimal
machines, Martin-Löf tests and the fair-coin measure (`Challenge/Theory.lean`,
`Challenge/Binary.lean`, `Challenge/KraftChaitin.lean`), and here `Ω_U2` and U2 as a partial
function. Then they state each headline theorem with `sorry`, and the last section of this file
restates some of them with their definitions unfolded (`Ω_U2` as a sum over the halting words,
the bits of `Ω_U2` as floors), which Lean checks against the definitions here. The modules
follow the project's where it matters: a definition with a numeral of `ℝ≥0∞` or `ℝ` gets an
auxiliary proof named after the first such definition of its module, and the core imports no
Mathlib, whose instances would change its terms.

`lake comparator` (configured by `comparator.json`) checks that the project proves exactly
these statements: that each theorem of `comparator.json` has, in the project, the same statement
as here, that every definition that statement uses is the same declaration here and in the
project (the same name, type and body, recursively down to Mathlib and Lean's core), and that its
proof uses no axiom outside the list there. See `docs/TRUST.md`.

Three kinds of declarations here are not definitions to compare:
* the functions that the bounds and counts are computed with (`u2Bounds`, `u2JobsFrom`,
  `u2RunValue`, `u2Jobs`, `u2ChunkSum`, `u2SliceValue`, `u2RunSliced`, `u2Thresh`,
  `u2ChunkSplits`, `countU2`, `aDead`) are holes, `sorry` here, listed in `definition_names`: the
  comparator checks only their types. The theorems about them hold for the project's
  definitions, whatever these are; `Ω_U2_bounds_56`, `Ω_U2_bounds_run_40`, `Ω_U2_bounds_run_60`,
  the prefixes, `halts_counts_61`, `paper_partial_sums` and the bounds of §6 do not mention them.
* the theorem that a definition uses (`HaltsWith.unique`, inside `Uf`) is stated with `sorry`
  and listed in `theorem_names`, so only its statement is compared.
* the axioms that `native_decide` adds to `Ω_U2_bounds_56`, to `Ω_U2_bounds_44` (which
  `Ω_U2_pre_40` uses), to `Ω_U2_bounds_run_40`, to `Ω_U2_bounds_run_60` (which `Ω_U2_pre_49` and
  the bounds of §6 use) and to `countU2_61` (which `halts_counts_61` and `paper_partial_sums` use)
  are stated here and listed in
  `permitted_axioms`, so the project's axioms must state exactly these; `#u2_recheck`
  evaluates them again (`ChaitinTest/U2/Recheck.lean` does so for each of them).
-/

@[expose] public section

open scoped ENNReal

open InformationTheory (IsPrefixFree)

namespace Chaitin

/-- The number `∑ bₙ 2^{-(n+1)}` with binary digits `b`. -/
noncomputable def bitsValue (b : ℕ → Bool) : ℝ≥0∞ := ∑' n, if b n then 2⁻¹ ^ (n + 1) else 0

end Chaitin

namespace Chaitin.U2

/-! ## `Ω_U2` and U2 as a partial function -/

/-- Chaitin's halting probability of U2. -/
noncomputable def Ω_U2 : ℝ≥0∞ := tailOf Halts []

/-- `w` halts on U2, and at the `%` that halts it, register `a` holds `y`. -/
def HaltsWith (w : Word) (y : ℕ) : Prop :=
  ∃ P d, decode w = some (P, d) ∧
    ∃ n c, run P n (P.start d) = .next c ∧ U2.step P c = .halt ∧ c.get 0 = y

theorem HaltsWith.unique {w : Word} {y y' : ℕ} (h : HaltsWith w y) (h' : HaltsWith w y') :
    y = y' := sorry

/-- U2's halting behaviour. -/
def haltSpec : HaltSpec := ⟨HaltsWith, HaltsWith.unique⟩

/-- U2 as a partial function: defined exactly when `w` halts, with value register `a` at the
halt. -/
noncomputable def Uf : Word →. ℕ := haltSpec.fn

/-- The function a U2 text `t` computes: U2 on `t` followed by the data `encIn n`. -/
noncomputable def evalNat (t : Text) : ℕ →. ℕ := fun n => Uf (t.toBits ++ encIn n)

theorem dom_Uf {w : Word} : (Uf w).Dom ↔ Halts w := sorry

theorem mem_Uf {w : Word} {m : ℕ} : m ∈ Uf w ↔ HaltsWith w m := sorry

open Chaitin.AIT in
theorem haltingProb_Uf : haltingProb Uf = Ω_U2 := sorry

/-! ## Bounds on `Ω_U2` -/

/-- The bounds of the combined explorer, in units of `2^{-R}`: a hole. -/
def u2Bounds (fuel R E Ed : Nat) : Nat × Nat := sorry

/-- Whatever `u2Bounds` returns bounds `Ω_U2`. -/
theorem Ω_U2_bounds (fuel R E Ed lo hi : Nat) (h : u2Bounds fuel R E Ed = (lo, hi)) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R := sorry

/-- The statement of the axiom that `native_decide` adds to `Ω_U2_bounds_56`: the value of
`u2Bounds 1000 56 0 0`, with the raw literals that the elaboration of `Ω_U2_bounds 1000 56 0 0 _ _`
leaves in the pair. -/
axiom Ω_U2_bounds_56._native.native_decide.ax_1_1 :
  decide (u2Bounds 1000 56 0 0 = (nat_lit 4521910968409030, nat_lit 4521910968410052)) = true

/-- Every word of at most 56 bits: the deepest certificate of the default build. -/
theorem Ω_U2_bounds_56 :
    (4521910968409030 : ℝ≥0∞) / 2 ^ 56 ≤ Ω_U2 ∧ Ω_U2 ≤ 4521910968410052 / 2 ^ 56 := sorry

/-- A certificate checked by the kernel alone. -/
theorem Ω_U2_bounds_plain_36 :
    (4312430100 : ℝ≥0∞) / 2 ^ 36 ≤ Ω_U2 ∧ Ω_U2 ≤ 4312433510 / 2 ^ 36 := sorry

/-- The first 27 bits of `Ω_U2`, by a certificate checked by the kernel alone. -/
theorem Ω_U2_pre_27 : binPrefix Ω_U2 27 = numeral 27 0b000100000001000010100111011 := sorry

/-- The first 44 bits of `Ω_U2`. -/
theorem Ω_U2_pre_44 :
    binPrefix Ω_U2 44 = numeral 44 0b00010000000100001010011101110000111110100101 := sorry

/-- The statement of the axiom that `native_decide` adds to `Ω_U2_bounds_44`, which
`Ω_U2_pre_40` uses: the value of `u2Bounds 1000 44 0 0`, with raw literals as above. -/
axiom Ω_U2_bounds_44._native.native_decide.ax_1_1 :
  decide (u2Bounds 1000 44 0 0 = (nat_lit 1103982170021, nat_lit 1103982170030)) = true

/-- The statement of the axiom that `native_decide` adds to `Ω_U2_bounds_48`, which
`paper_lower_bound` uses: the value of `u2Bounds 1000 48 0 0`, with raw literals as above. -/
axiom Ω_U2_bounds_48._native.native_decide.ax_1_1 :
  decide (u2Bounds 1000 48 0 0 = (nat_lit 17663714720347, nat_lit 17663714720430)) = true

/-- The first 40 bits of `Ω_U2` are the 40 that Calude & Dinneen (2007, §6) claim. -/
theorem Ω_U2_pre_40 : binPrefix Ω_U2 40 = numeral 40 0b0001000000010000101001110111000011111010 :=
  sorry

/-- The weights of the jobs from `a` on: a hole. -/
def u2JobsFrom (fuel E Ed R : Nat) (splits : List (List Nat)) (a : Nat) : Weights := sorry

/-- All the jobs valued in parallel and summed, as `omega u2-run` values each slice: a hole. -/
def u2RunValue (fuel E Ed R : Nat) (splits : List (List Nat)) : Tally := sorry

/-- Whatever `u2JobsFrom` returns bounds `Ω_U2`. -/
theorem Ω_U2_bounds_jobs {fuel E Ed R : Nat} {splits : List (List Nat)} {t : Weights}
    {lo hi : Nat} (h : u2JobsFrom fuel E Ed R splits 0 = t) (hlo : t.lo potD = lo)
    (hhi : t.hi potD = hi) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R := sorry

/-- The parallel value has the weights of `u2JobsFrom … 0`. -/
theorem u2RunValue_eq (fuel E Ed R : Nat) (splits : List (List Nat)) :
    (u2RunValue fuel E Ed R splits).weights = u2JobsFrom fuel E Ed R splits 0 := sorry

/-- The jobs of the text tree, split at `splits`, to `r` bits: a hole. -/
def u2Jobs (splits : List (List Nat)) (r : Nat) : List Job := sorry

/-- The weights of the jobs `a` to `a + n - 1`: a hole. -/
def u2ChunkSum (fuel E Ed R : Nat) (splits : List (List Nat)) (a n : Nat) : Weights := sorry

/-- The jobs `a` to `a + n - 1` valued in parallel and summed, as the sliced `omega u2-run`
values each slice: a hole. -/
def u2SliceValue (fuel E Ed R : Nat) (splits : List (List Nat)) (a n : Nat) : Tally := sorry

/-- A slice's parallel value has the weights of its `u2ChunkSum`. -/
theorem u2SliceValue_eq (fuel E Ed R : Nat) (splits : List (List Nat)) (a n : Nat) :
    (u2SliceValue fuel E Ed R splits a n).weights = u2ChunkSum fuel E Ed R splits a n := sorry

/-- Slices that cut the jobs from `a` on add up to `u2JobsFrom … a`. -/
theorem u2JobsFrom_tiles {fuel E Ed R : Nat} {splits : List (List Nat)} :
    ∀ {cuts : List (Nat × Nat)} {a : Nat}, Tiles cuts a (u2Jobs splits R).length →
      u2JobsFrom fuel E Ed R splits a =
        (cuts.map fun c => u2ChunkSum fuel E Ed R splits c.1 c.2).sum := sorry

/-- The slices `cuts` of the jobs, each valued as `u2SliceValue` values it unless `cached` gives its
value, summed, or `none` when the slices do not cut the jobs (`Tiles`): what `omega u2-run`
computes. A hole. -/
def u2RunSliced (fuel E Ed R : Nat) (splits : List (List Nat)) (cuts : List (Nat × Nat))
    (cached : Nat → Nat → Option Tally) : Option Tally := sorry

/-- With every cached value right, the sliced run has the weights of `u2JobsFrom … 0`. -/
theorem u2RunSliced_eq {fuel E Ed R : Nat} {splits : List (List Nat)} {cuts : List (Nat × Nat)}
    {cached : Nat → Nat → Option Tally} {x : Tally}
    (hc : ∀ a n y, cached a n = some y → y.weights = u2ChunkSum fuel E Ed R splits a n)
    (h : u2RunSliced fuel E Ed R splits cuts cached = some x) :
    x.weights = u2JobsFrom fuel E Ed R splits 0 := sorry

/-- What the sliced run returns with no cached value bounds `Ω_U2`. -/
theorem Ω_U2_bounds_sliced {fuel E Ed R : Nat} {splits : List (List Nat)}
    {cuts : List (Nat × Nat)} {x : Tally} {lo hi : Nat}
    (h : u2RunSliced fuel E Ed R splits cuts (fun _ _ => none) = some x)
    (hlo : x.weights.lo potD = lo) (hhi : x.weights.hi potD = hi) :
    (lo : ℝ≥0∞) / 2 ^ R ≤ Ω_U2 ∧ Ω_U2 ≤ (hi : ℝ≥0∞) / 2 ^ R := sorry

/-- The threshold of the explorer at depth `R` for `t`: a hole. -/
def u2Thresh (R t : Nat) : Nat := sorry

/-- The frontier that `omega u2-run` splits the text tree at: a hole. -/
def u2ChunkSplits (fuel R t td share : Nat) : List (List Nat) := sorry

/-- The statement of the first axiom that `native_decide` adds to `Ω_U2_bounds_run_40`: the lower
bound of the call that `omega u2-run 40` prints, with a raw literal as above. -/
axiom Ω_U2_bounds_run_40._native.native_decide.ax_1_1 :
  decide ((u2JobsFrom 1000 (u2Thresh 40 40) (u2Thresh 40 0) 40 (u2ChunkSplits 1000 40 40 0 32)
    0).lo potD = nat_lit 68998885624) = true

/-- The statement of the second axiom that `native_decide` adds to `Ω_U2_bounds_run_40`: the upper
bound of the same call. -/
axiom Ω_U2_bounds_run_40._native.native_decide.ax_1_2 :
  decide ((u2JobsFrom 1000 (u2Thresh 40 40) (u2Thresh 40 0) 40 (u2ChunkSplits 1000 40 40 0 32)
    0).hi potD = nat_lit 68998885642) = true

/-- The bounds of the call that `omega u2-run 40` prints, which CI reruns. -/
theorem Ω_U2_bounds_run_40 :
    (68998885624 : ℝ≥0∞) / 2 ^ 40 ≤ Ω_U2 ∧ Ω_U2 ≤ 68998885642 / 2 ^ 40 := sorry

/-- The statement of the first axiom that `native_decide` adds to `Ω_U2_bounds_run_60`: the lower
bound of the call that `omega u2-run 60` prints, with a raw literal as above. -/
axiom Ω_U2_bounds_run_60._native.native_decide.ax_1_1 :
  decide ((u2JobsFrom 1000 (u2Thresh 60 60) (u2Thresh 60 0) 60 (u2ChunkSplits 1000 60 60 0 32)
    0).lo potD = nat_lit 72350575494543738) = true

/-- The statement of the second axiom that `native_decide` adds to `Ω_U2_bounds_run_60`: the upper
bound of the same call. -/
axiom Ω_U2_bounds_run_60._native.native_decide.ax_1_2 :
  decide ((u2JobsFrom 1000 (u2Thresh 60 60) (u2Thresh 60 0) 60 (u2ChunkSplits 1000 60 60 0 32)
    0).hi potD = nat_lit 72350575494545207) = true

/-- The bounds of the call that `omega u2-run 60` prints. -/
theorem Ω_U2_bounds_run_60 :
    (72350575494543738 : ℝ≥0∞) / 2 ^ 60 ≤ Ω_U2 ∧ Ω_U2 ≤ 72350575494545207 / 2 ^ 60 := sorry

/-- The first 49 bits of `Ω_U2`. -/
theorem Ω_U2_pre_49 :
    binPrefix Ω_U2 49 = numeral 49 0b0001000000010000101001110111000011111010010110111 := sorry

/-- The bits that `omega` prints as fixed by bounds are the first bits of `Ω_U2`. -/
theorem bitString_binPrefix_Ω_U2 {r lo hi : ℕ}
    (h : (lo : ℝ≥0∞) / 2 ^ r ≤ Ω_U2 ∧ Ω_U2 ≤ hi / 2 ^ r) :
    bitString (binPrefix Ω_U2 (sharedBits r lo hi)) = fixedBits r lo hi := sorry

/-- The bits that `omega u2-run` prints as fixed by the output of `u2JobsFrom` are the first bits
of `Ω_U2`. -/
theorem bitString_binPrefix_Ω_U2_jobs {fuel E Ed R : ℕ} {splits : List (List ℕ)} {t : Weights}
    (h : u2JobsFrom fuel E Ed R splits 0 = t) :
    bitString (binPrefix Ω_U2 (sharedBits R (t.lo potD) (t.hi potD))) =
      fixedBits R (t.lo potD) (t.hi potD) := sorry

/-! ## Halting counts -/

/-- The number of halting words of each length from 0 to 32 bits, as Table 2 gives them. -/
theorem halts_table2_counts :
    (List.range 33).map (fun L => {w : Word | w.length = L ∧ Halts w}.ncard) =
      [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0, 4, 0, 0, 0, 10,
        72, 0, 40, 20] := sorry

/-- The 8 halting words of 20 bits. -/
theorem halts_table2_20 :
    let L := [Text.toBits (Text.ofString "+a,a%"), Text.toBits (Text.ofString "+a,b%"),
      Text.toBits (Text.ofString "+a,0%"), Text.toBits (Text.ofString "+a,1%"),
      Text.toBits (Text.ofString "&a,a%"), Text.toBits (Text.ofString "&a,b%"),
      Text.toBits (Text.ofString "&a,0%"), Text.toBits (Text.ofString "&a,1%")]
    L.Nodup ∧ ∀ w, w.length = 20 ∧ Halts w ↔ w ∈ L := sorry

/-- The 4 halting words of 24 bits. -/
theorem halts_table2_24 :
    let L := [Text.toBits (Text.ofString "+a,10%"), Text.toBits (Text.ofString "+a,11%"),
      Text.toBits (Text.ofString "&a,10%"), Text.toBits (Text.ofString "&a,11%")]
    L.Nodup ∧ ∀ w, w.length = 24 ∧ Halts w ↔ w ∈ L := sorry

/-- The 10 halting words of 28 bits. -/
theorem halts_table2_28 :
    let L := [Text.toBits (Text.ofString "+a,100%"), Text.toBits (Text.ofString "+a,101%"),
      Text.toBits (Text.ofString "+a,110%"), Text.toBits (Text.ofString "+a,111%"),
      Text.toBits (Text.ofString "=a,1,a%"), Text.toBits (Text.ofString "=a,1,b%"),
      Text.toBits (Text.ofString "&a,100%"), Text.toBits (Text.ofString "&a,101%"),
      Text.toBits (Text.ofString "&a,110%"), Text.toBits (Text.ofString "&a,111%")]
    L.Nodup ∧ ∀ w, w.length = 28 ∧ Halts w ↔ w ∈ L := sorry

/-- The counter that `omega u2-table` runs: a hole. -/
def countU2 (maxLen fuel : Nat) : Counts := sorry

/-- The statement of the axiom that `native_decide` adds to `countU2_61`, which
`halts_counts_61` and `paper_partial_sums` use: `countU2` leaves no run undecided up to 61 bits
and finds Table 2's counts. -/
axiom countU2_61._native.native_decide.ax_1_1 :
  decide ((countU2 61 10000).unknown.all (· == 0) = true ∧
    (countU2 61 10000).halts.toList = u2Paper.toList.take 62) = true

/-- The number of halting words of each length up to 61 bits is the count of Table 2. -/
theorem halts_counts_61 {L : ℕ} (hL : L ≤ 61) :
    {w : Word | w.length = L ∧ Halts w}.ncard = u2Paper.getD L 0 := sorry

/-- Line `k` of §6, for every `k ≤ 61`, has `k` binary digits and is `Ω^k_U2`, the sum over the
halting words `w` of at most `k` bits of `2^{-|w|}`. -/
theorem paper_partial_sums {k : ℕ} (hk : k ≤ 61) :
    (paperLine k).length = k ∧ (paperLine k).all (fun c => c = '0' || c = '1') ∧
      binValue (paperLine k) =
        ∑ L ∈ Finset.range (k + 1), ({w : Word | w.length = L ∧ Halts w}.ncard : ℚ) / 2 ^ L :=
  sorry

/-- `Ω_U2` is at most the upper bound `Ω^85_U2(ub)` printed at the end of §6. -/
theorem paper_upper_bound : Ω_U2.toReal ≤ binValue paperUpper.toList := sorry

/-- `Ω_U2` is at least the lower bound `Ω^84_U2(lb)` printed at the end of §6. -/
theorem paper_lower_bound : binValue paperLower.toList ≤ Ω_U2.toReal := sorry

/-- The final interval of §6: `Ω^84_U2(lb) ≤ Ω_U2 ≤ Ω^85_U2(ub)`. -/
theorem paper_bounds :
    binValue paperLower.toList ≤ Ω_U2.toReal ∧ Ω_U2.toReal ≤ binValue paperUpper.toList := sorry

/-- `1` if the instruction at `c` is `=`. -/
def eqAt (P : Program) (c : Config) : Nat :=
  match P.body[c.pc]? with
  | some (.eq _ _ _) => 1
  | _ => 0

/-- The executions of `=` among the first `n` steps of the run from `c`. -/
def eqsRun (P : Program) : Nat → Config → Nat
  | 0, _ => 0
  | n + 1, c =>
    match step P c with
    | .next c' => eqAt P c + eqsRun P n c'
    | _ => 0

/-- `w` halts, and its run executes `=` exactly `e` times. -/
def HaltEqs (w : Word) (e : Nat) : Prop :=
  ∃ P d n, decode w = some (P, d) ∧ run P n (P.start d) = .halt ∧ eqsRun P n (P.start d) = e

/-- With no undecided run, the counts of `countU2` are the numbers of halting words. -/
theorem countU2_halts {R fuel : Nat} (h : (countU2 R fuel).unknown.all (· == 0) = true) :
    (countU2 R fuel).halts.toList =
      (List.range (R + 1)).map fun L => {w : Word | w.length = L ∧ Halts w}.ncard := sorry

/-- Every count below `exactBelow` is exact. -/
theorem countU2_exactBelow {R fuel L : Nat} (hL : L ≤ R) (h : L < (countU2 R fuel).exactBelow) :
    (countU2 R fuel).halts.getD L 0 = {w : Word | w.length = L ∧ Halts w}.ncard := sorry

/-- `maxEqs` is the most executions of `=` in a halting run of up to `L` bits. -/
theorem countU2_maxEqs {R fuel L : Nat} (hL : L ≤ R)
    (hu : ∀ k ≤ L, (countU2 R fuel).unknown.getD k 0 = 0) :
    (∀ w e, w.length ≤ L → HaltEqs w e → e ≤ (countU2 R fuel).maxEqs) ∧
      ((countU2 R fuel).maxEqs = 0 ∨
        ∃ w, w.length ≤ R ∧ HaltEqs w (countU2 R fuel).maxEqs) := sorry

/-- The dead check of the counter: a hole. -/
def aDead (P : Program) (budget pc : Nat) (regs : Array Nat) : Bool := sorry

/-- The dead check is sound. -/
theorem aDead_sound {P : Program} {budget pc : Nat} {regs : Array Nat}
    (h : aDead P budget pc regs = true) (input : List Bool) (m : Nat) :
    run P m ⟨pc, regs, input⟩ ≠ .halt := sorry

end Chaitin.U2

/-! ## Bit facts about random sequences -/

namespace Chaitin.Random

/-- Every c.e. set of correct facts `(i, x i)` about the bits of a Martin-Löf random `x` is
finite. -/
theorem MLRandom.finite_of_re {x : ℕ → Bool} (hx : MLRandom x) {W : Set (ℕ × Bool)}
    (hre : REPred fun p => p ∈ W) (hW : ∀ p ∈ W, x p.1 = p.2) : W.Finite := sorry

end Chaitin.Random

/-! ## Optimal machines -/

namespace Chaitin.AIT

open Chaitin.Random

/-- The halting probability of an optimal machine is below `1`. -/
theorem IsOptimal.haltingProb_lt_one {M : List Bool →. ℕ} (hM : IsOptimal M) :
    haltingProb M < 1 := sorry

/-- Chaitin's theorem for an optimal machine `M`: the first `n` bits of its halting probability
have prefix complexity at least `n − c`. -/
theorem IsOptimal.exists_le_K_binPrefix_add {M : List Bool →. ℕ} (hM : IsOptimal M) :
    ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K M (Encodable.encode (binPrefix (haltingProb M) n)) + c :=
  sorry

/-- The Levin–Schnorr theorem for an optimal machine `M`. -/
theorem IsOptimal.mlRandom_iff_K {M : List Bool →. ℕ} (hM : IsOptimal M) {x : ℕ → Bool} :
    MLRandom x ↔ ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K M (Encodable.encode (prefixOf x n)) + c := sorry

/-- The halting probability of an optimal machine is Martin-Löf random. -/
theorem IsOptimal.haltingProb_mlRandom {M : List Bool →. ℕ} (hM : IsOptimal M) :
    MLRandom (binBit (haltingProb M)) := sorry

/-- The first `n` bits of the halting probability of an optimal machine decide halting on every
word shorter than `n`. -/
theorem IsOptimal.exists_partrec_halts_binPrefix {M : List Bool →. ℕ} (hM : IsOptimal M) :
    ∃ f : List Bool → List Bool →. Bool, Partrec₂ f ∧
      ∀ n w, w.length < n → ∃ b ∈ f (binPrefix (haltingProb M) n) w, (b = true ↔ (M w).Dom) :=
  sorry

/-- Halting on an optimal machine is computable from the bits of its halting probability. -/
theorem IsOptimal.exists_computableIn_halts {M : List Bool →. ℕ} (hM : IsOptimal M) :
    ∃ g : List Bool → Bool, (∀ w, g w = true ↔ (M w).Dom) ∧
      ComputableIn {fun k => Part.some (binBit (haltingProb M) k).toNat} g := sorry

/-- The halting probability of an optimal machine is left-c.e. -/
theorem IsOptimal.exists_computable_tendsto_haltingProb {M : List Bool →. ℕ} (hM : IsOptimal M) :
    ∃ a : ℕ → ℕ, Computable a ∧ Monotone (fun s => (a s : ℝ≥0∞) / 2 ^ s) ∧
      Filter.Tendsto (fun s => (a s : ℝ≥0∞) / 2 ^ s) Filter.atTop (nhds (haltingProb M)) := sorry

end Chaitin.AIT

namespace Chaitin.U2

open Chaitin.AIT

/-- The domain of U2 is prefix-free. -/
theorem halts_prefixFree : IsPrefixFree {w | Halts w} := sorry

/-- U2 is an optimal machine. -/
theorem Uf_isOptimal : IsOptimal Uf := sorry

/-- The words of U2 start with `1`, so `Ω_U2` is at most `1/2`. -/
theorem Ω_U2_le_half : Ω_U2 ≤ 2⁻¹ := sorry

end Chaitin.U2

/-! ## Universality -/

namespace Chaitin.U2.Universal

open Chaitin.U2

/-- U2 is a universal Turing machine: every partial computable function is computed by a U2
text. -/
theorem turing_universal (g : ℕ →. ℕ) (hg : Partrec g) : ∃ t : Text, evalNat t = g := sorry

/-- U2 is universal for prefix-free machines: every partial computable function with a prefix-free
domain is U2 after a fixed text. -/
theorem ait_universal (C : Word →. ℕ) (hC : Partrec C) (hpf : IsPrefixFree {x | (C x).Dom}) :
    ∃ σ : Text, ∀ x : Word, Uf (σ.toBits ++ x) = C x := sorry

/-- U2 is a universal Turing machine: the functions computed by U2 texts are exactly the
partial computable functions. -/
theorem turing_universal_iff (g : ℕ →. ℕ) : Partrec g ↔ ∃ t : Text, evalNat t = g := sorry

/-- U2 is a universal prefix-free machine. -/
theorem ait_universal_iff (C : Word →. ℕ) :
    (Partrec C ∧ IsPrefixFree {x | (C x).Dom}) ↔ ∃ σ : Text, ∀ x, Uf (σ.toBits ++ x) = C x :=
  sorry

/-- U2's texts are an acceptable numbering. -/
theorem acceptable :
    (∃ comp : Nat.Partrec.Code → Text, Primrec comp ∧ ∀ c, evalNat (comp c) = c.eval) ∧
      ∃ dec : Text → Nat.Partrec.Code, Primrec dec ∧ ∀ t, (dec t).eval = evalNat t := sorry

open Chaitin.AIT in
/-- The invariance theorem. -/
theorem K_invariance (C : Word →. ℕ) (hC : Partrec C) (hpf : IsPrefixFree {x | (C x).Dom}) :
    ∃ σ : Text, ∀ y, K Uf y ≤ K C y + 4 * σ.length := sorry

end Chaitin.U2.Universal

/-! ## Halting on U2 -/

namespace Chaitin.U2

/-- The domain of U2 is computably enumerable. -/
theorem halts_re : REPred Halts := sorry

/-- Halting on U2 is undecidable. -/
theorem halting_problem : ¬ ComputablePred Halts := sorry

/-- No computable function bounds the halting times of the words of each length. -/
theorem not_computable_halting_time_bound :
    ¬ ∃ f : ℕ → ℕ, Computable f ∧
      ∀ w, Halts w → ∃ P d, decode w = some (P, d) ∧ run P (f w.length) (P.start d) = .halt :=
  sorry

end Chaitin.U2

/-! ## Randomness -/

namespace Chaitin.U2

open Chaitin.AIT Chaitin.Random

/-- Chaitin's theorem: the first `n` bits of `Ω_U2` have prefix complexity at least `n - c`. -/
theorem exists_le_K_binPrefix_Ω_U2_add :
    ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K Uf (Encodable.encode (binPrefix Ω_U2 n)) + c := sorry

/-- `Ω_U2` is Martin-Löf random. -/
theorem mlRandom_binBit_Ω_U2 : MLRandom (binBit Ω_U2) := sorry

/-- `Ω_U2` is Martin-Löf random, against the fair-coin measure. -/
theorem mlRandom_binBit_Ω_U2_cantor (V : ℕ → List Bool → Prop)
    (re : REPred fun p : ℕ × List Bool => V p.1 p.2)
    (small : ∀ k, cantor {x | ∃ n, V k (prefixOf x n)} ≤ 2⁻¹ ^ k) :
    binBit Ω_U2 ∉ ⋂ k, {x | ∃ n, V k (prefixOf x n)} := sorry

/-- The Levin–Schnorr theorem for U2. -/
theorem mlRandom_iff_K {x : ℕ → Bool} :
    MLRandom x ↔ ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K Uf (Encodable.encode (prefixOf x n)) + c := sorry

theorem Ω_U2_pos : 0 < Ω_U2 := sorry

theorem binBit_Ω_U2_not_computable : ¬ Computable (binBit Ω_U2) := sorry

theorem Ω_U2_irrational : Irrational Ω_U2.toReal := sorry

theorem Ω_U2_ne_dyadic (m k : ℕ) : Ω_U2 ≠ (m : ℝ≥0∞) / 2 ^ k := sorry

/-- `binBit Ω_U2` is the only bit sequence whose binary value is `Ω_U2`. -/
theorem eq_binBit_Ω_U2_of_bitsValue {b : ℕ → Bool} (h : bitsValue b = Ω_U2) : b = binBit Ω_U2 :=
  sorry

/-- Every c.e. set of correct facts `(i, binBit Ω_U2 i)` about the bits of `Ω_U2` is finite. -/
theorem finite_of_re_binBit_Ω_U2 {W : Set (ℕ × Bool)} (hre : REPred fun p => p ∈ W)
    (hW : ∀ p ∈ W, binBit Ω_U2 p.1 = p.2) : W.Finite := sorry

/-- The first `n` bits of `Ω_U2` decide halting on every word shorter than `n`. -/
theorem exists_partrec_halts_binPrefix_Ω_U2 :
    ∃ f : Word → Word →. Bool, Partrec₂ f ∧
      ∀ n w, w.length < n → ∃ b ∈ f (binPrefix Ω_U2 n) w, (b = true ↔ Halts w) := sorry

/-- Halting on U2 is computable from the bits of `Ω_U2`. -/
theorem exists_computableIn_halts_binBit_Ω_U2 :
    ∃ g : Word → Bool, (∀ w, g w = true ↔ Halts w) ∧
      ComputableIn {fun k => Part.some (binBit Ω_U2 k).toNat} g := sorry

/-- `Ω_U2` is left-c.e.: a computable increasing sequence of dyadic rationals converges to it. -/
theorem exists_computable_tendsto_Ω_U2 :
    ∃ a : ℕ → ℕ, Computable a ∧ Monotone (fun s => (a s : ℝ≥0∞) / 2 ^ s) ∧
      Filter.Tendsto (fun s => (a s : ℝ≥0∞) / 2 ^ s) Filter.atTop (nhds Ω_U2) := sorry

/-- No computable `m` puts computable lower bounds `a (m n) / 2^{m n}` of `Ω_U2` within `2^{-n}`
of it. -/
theorem not_exists_computable_modulus_Ω_U2 :
    ¬ ∃ a m : ℕ → ℕ, Computable a ∧ Computable m ∧ (∀ s, (a s : ℝ≥0∞) / 2 ^ s ≤ Ω_U2) ∧
      ∀ n, Ω_U2 ≤ (a (m n) : ℝ≥0∞) / 2 ^ m n + 2⁻¹ ^ n := sorry

end Chaitin.U2

/-! ## Some statements unfolded

Headline statements with the definitions they use unfolded, each checked against the
definitions above: by `rfl`, or derived from the statement above. -/

namespace Chaitin.U2

open Classical in
/-- `Ω_U2` is the sum of `2^{-|w|}` over the words `w` on which U2 halts. -/
example : Ω_U2 = ∑' w : List Bool, if Halts w then (2⁻¹ : ℝ≥0∞) ^ w.length else 0 := rfl

open Classical in
/-- `Ω_U2_bounds_56`. -/
example :
    (4521910968409030 : ℝ≥0∞) / 2 ^ 56 ≤
        ∑' w : List Bool, (if Halts w then (2⁻¹ : ℝ≥0∞) ^ w.length else 0) ∧
      ∑' w : List Bool, (if Halts w then (2⁻¹ : ℝ≥0∞) ^ w.length else 0) ≤
        (4521910968410052 : ℝ≥0∞) / 2 ^ 56 :=
  Ω_U2_bounds_56

/-- `Ω_U2_pre_44`: the first 44 bits of `Ω_U2`, bit `n` being `⌊2^{n+1} Ω_U2⌋ mod 2`. -/
example : (List.range 44).map (fun n => decide (⌊Ω_U2.toReal * 2 ^ (n + 1)⌋₊ % 2 = 1)) =
    [false, false, false, true, false, false, false, false, false, false, false, true, false,
      false, false, false, true, false, true, false, false, true, true, true, false, true, true,
      true, false, false, false, false, true, true, true, true, true, false, true, false, false,
      true, false, true] :=
  Ω_U2_pre_44.trans (by decide)

/-- `Universal.turing_universal_iff`: the functions computed by U2 texts, with the argument
encoded by `encIn` as data, are exactly the partial computable functions. -/
example (g : ℕ →. ℕ) :
    Partrec g ↔ ∃ t : Text, ∀ n : ℕ, Uf (t.toBits ++ encIn n) = g n := by
  rw [Universal.turing_universal_iff]
  exact ⟨fun ⟨t, h⟩ => ⟨t, congrFun h⟩, fun ⟨t, h⟩ => ⟨t, funext h⟩⟩

/-- `Universal.ait_universal_iff`, with Mathlib's `IsPrefixFree` unfolded. -/
example (C : List Bool →. ℕ) :
    (Partrec C ∧ ∀ u, (C u).Dom → ∀ v, (C v).Dom → u <+: v → u = v) ↔
      ∃ σ : Text, ∀ x : List Bool, Uf (σ.toBits ++ x) = C x :=
  Universal.ait_universal_iff C

/-- `mlRandom_binBit_Ω_U2`: the bits of `Ω_U2` pass every Martin-Löf test. -/
example : ∀ T : Random.MLTest, ∃ k, ∀ n, ¬ T.V k ((List.range n).map (binBit Ω_U2)) :=
  mlRandom_binBit_Ω_U2

end Chaitin.U2
