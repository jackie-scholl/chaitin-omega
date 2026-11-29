# Chaitin's Ω in Lean

Lean 4 + Mathlib proofs about the halting probability `Ω_U2` of the register machine U2 of
Calude & Dinneen, *Exact Approximations of Omega Numbers* (IJBC 17(6), 2007; CDMTCS report 293;
see [References](#references)), who got 40 bits of it from all programs of up to 84 bits, without a proof of non-halting.

* **Bounds on `Ω_U2` to precision 53.82**:
  `296347957225654340258/2^72 ≤ Ω_U2 ≤ 296347957225654637094/2^72`, from `omega u2-run 72`,
  the compiled run of a function whose output Lean proves to bound `Ω_U2`
  (`omega2_bounds_jobsBest`; see [How results are trusted](#how-results-are-trusted)), with the
  open text bounded from below as well as from above.
  Precision is `-log2(hi - lo)`, the width of the interval in bits; it moves with every
  improvement, while the count of fixed leading bits jumps. The interval fixes the first 53 bits
  (50 significant): `0.00010000000100001010011101110000111110100101101111001`. They agree with
  all 40 bits the paper claims.
* **A certificate checked by Lean, to precision 50.74**: `Chaitin.U2.Chunks.omega2_bounds_B72T72D0`
  (depth 72, checked by `native_decide` in 16 slices) gives
  `296347957225652117099/2^72 ≤ Ω_U2 ≤ 296347957225654637094/2^72`, and `omega2_pre_49` states
  the 49 bits it fixes. The previous certificate, `omega2_bounds_D72K4`, had precision 49.36.
* **U2 is universal**, both as a Turing machine (`U2_turing_universal`) and as a prefix-free
  machine (`U2_ait_universal`, with `K_invariance`), so `Ω_U2` is a Chaitin Ω.
* **`Ω_U2` is Martin-Löf random** (`Chaitin.U2.omega_mlRandom`; Martin-Löf 1966), with
  Chaitin's bound `K(Ω↾n) ≥ n − c` (`chaitin`; Chaitin 1975) on the way.

The approach follows the BB(5)/BB(6) proofs: executable deciders with soundness proofs, run
by `decide`/`native_decide` or as proved programs, with hand proofs for programs the deciders
can't settle (none so far: up to depth 76 every finished program is settled, and the gap is
the mass of unfinished program text). The theory that does not depend on the machine (Kraft's
inequality (Kraft 1949), prefix complexity (Chaitin 1975), Martin-Löf tests (Martin-Löf 1966),
the compilation of Mathlib's `PartrecToTM2` machine) is in `Chaitin/Computability/` and
`Chaitin/Compile/`.

The earlier machine `U` (Calude, Dinneen & Shu 2002) lives at the tag `archive/u-final`.

## How results are trusted

Lean proves, for every depth and setting, that the bounds functions (`u2BoundsBest`,
`u2JobsFromBest`, …) return a lower and an upper bound on `Ω_U2`. A result is either:

* a **certificate**, a Lean theorem `lo/2^r ≤ Ω_U2 ≤ hi/2^r` whose computation `native_decide`
  checks (`lake build Chaitin.U2.Chunks.<name>`), or
* a **proved-program run**, the compiled `omega` binary evaluating the same proved function and
  printing its result (`omega u2-run R`), with the theorem it relies on named in the output.

Both trust the Lean compiler and runtime, and nothing else outside the kernel: there is no
`implemented_by` or `extern`, and faster code is connected by proved `@[csimp]` lemmas. A run
adds only the parallel map in `u2RunCmd` (`Main.lean`), which evaluates the jobs of
`u2JobsFromBest` and sums them with the same `foldr`. A certificate costs the computation twice
(once to learn the numbers, once to check them), so new results are runs, and certificates are
made when a theorem is wanted.

**Terms.** *Depth `r`*: every program text of up to `r` bits is explored. *Precision*:
`-log2(hi - lo)` of the bounds. *Fixed bits*: the leading bits that `lo` and `hi` share. The tables
below give precision first and fixed bits second.

## Layout

| file | contents |
|---|---|
| `Chaitin/Computability/*.lean` | machine-independent pieces (namespace `Chaitin`; `Chaitin.Random` for randomness, `Chaitin.Universal` for compiling universal programs): `weight`, `PrefixFree`, Kraft's inequality over a finite alphabet, `tailOf` and `tailOf_nil_lt_one` (`Kraft`); the prefix complexity `K` and `K_le_of_prefix` (`Output`); a partial computable function run for a bounded time, `boundedEval` (`Evaln`); words as numbers (`val`, `num`) and the dovetailed domain search `exists_domSearch` (`Search`); the input reader `encIn`, `onEncIn` and `turing_of_ait` (`EncIn`); a machine as a partial function, `HaltSpec.fn`, partial computable when its output register is primitive recursive (`Machine`); primitive recursion helpers (`Primrec`); binary expansions, Martin-Löf tests and `UniversalMachine` (`Random`); `coverMeasure` is the fair-coin product measure of the open set a test level generates (`coverMeasure_eq` in `Measure`); and for every `UniversalMachine` Chaitin's bound (`ChaitinBound`), Kraft–Chaitin (`KraftChaitin`) and Martin-Löf randomness of its halting probability (`MartinLof`) |
| `Chaitin/Compile/*.lean` | machine-independent pieces of the compilers from Mathlib's machines (namespace `Chaitin.Universal`): stacks as base-128 numbers `enc` and the numbering of compiled blocks `Spec.blk` (`TM2`); the layout `specAt` of Mathlib's `PartrecToTM2` machine and the output encoding `outVal`, read back by `outDec` (`outDec_outVal`, `PartrecTM2`) |
| `Chaitin/U2/*.lean` | the machine U2 of Calude & Dinneen (2007): `Syntax`, `Machine`, the exact counter `Count` (`countU2`), `Tests`, facts about runs (`RunFacts`: `Reach`, `run_ne_halt_of_next`, `halt_config_unique`) and about the parser (`ParseFacts`: `feedText`, `foldlM_text`, `foldlM_data`), U2 as a partial function `Uf` (`Uf`: `HaltsWith`, `mem_Uf`), `Ω_U2`, its prefix-free domain and `omega2_le_half` (`Omega`), the check for unreachable `%` `Dead` (`deadFrom`), its soundness `DeadSound` (`deadFrom_sound`) and its compiled form `DeadFast` (`deadFrom_eq_fast`), the explorer `Explore` (`u2Tally`, `u2Bounds`, and `u2BoundsDead` with the check), its soundness `Bounds` (`omega2_bounds`, `omega2_bounds_dead`), the potential bound on open text `Potential` (`PotTable`, `exploreTP`, `u2BoundsPot`) and its soundness `PotentialSound` (`feed_key`, `tailOf_le_pot`, `omega2_bounds_pot`, and `omega2_bounds_potK` with a data margin), the split into jobs for chunked certificates `Jobs` (`u2Jobs`, `u2ChunkSum`, `u2JobsFrom_step`) and its soundness `JobsSound` (`sumT_frontier`, `omega2_bounds_jobs`), the binary expansion of Ω_U2 and its first bits from a certificate `Digits` (`Ω2bit`, `Ω2pre`, `Ω2pre_of_bounds`), the dead check on unfinished text `TextDead` (`textDead`, `exploreTPX`, `u2BoundsPotX`), its soundness `TextDeadSound` (`done_prefix_body`, `textDead_sound`, `omega2_bounds_potX`) and `TextDeadTests`, the bounds on the halting mass in data mode `DataBound` (`dataBound`, `exploreTPB`, `u2BoundsPotB`) and their soundness `DataBoundSound` (`tailOf_eq_hmass`, `dataBound_sound`, `omega2_bounds_potB`), the adaptive explorer `Adaptive` (`exploreTA`, `exploreDA`, `u2BoundsA`, `u2JobValA`) and its soundness `AdaptiveSound` (`omega2_bounds_adaptive`, `omega2_bounds_jobsA`, `u2BoundsA_zero`), the lower bound on open text `LowPot` (`slTable`, `qOf`, `potLo`, `exploreTPL`, `u2BoundsPotL`) and its soundness `LowPotSound` (`feed_map_key`, `hmass_straight`, `tailOf_ge_potLo`, `exploreTPL_sound`, `omega2_bounds_potL`), the combined explorer `Best` (`exploreTB`, `exploreTBC`, `exploreDBt`, `Charger`, `chargerTable`, `u2BoundsBest`, `u2JobValBest`, and `u2BoundsBest0`, `u2JobsFromBest0` without the lower bound) and its soundness `BestSound` (`haltMass_eq_hmass`, `chargeData_sound`, `chargerTable_sound`, `exploreTBC_eq`, `omega2_bounds_best`, `omega2_bounds_jobsBest`, `omega2_bounds_best0`, `omega2_bounds_jobsBest0`, `exploreTB_none`), and the certificates `Examples`, `AdaptiveExamples`, `LowPotTests` and `BestExamples` |
| `Chaitin/U2/Universal/*.lean` | universality of U2: the printer and `decode_render` (`Render`), code at a label `CodeAt` (`Run`), the jump and division macros (`Macros`), programs laid out by label (`Layout`), the compiler from TM2 machines to U2 (`TM2Code`) and its correctness (`TM2`: `stmt_sim`, `eval_sim`), compiled `PartrecToTM2` machines (`Partrec`), the read-on-demand loop, `U2_ait_universal`, `U2_ait_haltsWith` and `K_invariance` (`AIT`), `U2_turing_universal` and `U2_turing_haltsWith` (`Turing`), and `Tests` |
| `Chaitin/U2/Random/*.lean` | randomness of Ω_U2: `decode`, `step` and `run` are primitive recursive (`Primcodable` with `elim_primrec`, the copies of the semantics with eliminators `Copies`, `MachinePrimrec`, `ParserPrimrec`), `Uf_partrec` and `halts_re` (`Computable`), `U2_universal`, `chaitin` and `omega_mlRandom` (`MartinLof`), and `Tests` |
| `Chaitin/Deep/*` | U2 certificates in the non-default target `ChaitinDeep`, one module each: depths 56 to 68 with the check for unreachable `%` (`U2Omega56` to `U2Omega68`), and the kernel-checked ones at depth 44, without the check and with it (`U2Omega44`, `U2Omega44Dead`) |
| `Chaitin/U2/Chunks/B72T72D0.lean`, `Chaitin/U2/Chunks/B72T72D0/*` | the latest certificate, chunked, from the combined explorer at depth 72 without the lower bound on open text (`omega2_bounds_B72T72D0`, with `u2JobsFromBest0`), written by `omega u2-chunks-best 72 72 0` before that bound was added, in the non-default target `ChaitinChunks` |
| `Chaitin/U2/Chunks/B72T72D0Digits.lean` | the 49 bits that `omega2_bounds_B72T72D0` fixes (`omega2_pre_49`), written by hand, also in `ChaitinChunks` |
| `Chaitin/U2/Chunks/D72K4.lean`, `Chaitin/U2/Chunks/D72K4/*` | the previous certificate, chunked, at text depth 72 with data margin 4 (`omega2_bounds_D72K4`), written by `omega u2-chunks 72 4`, in the non-default target `ChaitinChunks` |
| `Chaitin/U2/Chunks/D72K4Digits.lean` | the 48 bits that `omega2_bounds_D72K4` fixes (`omega2_pre_48`), written by hand, also in `ChaitinChunks` and not in the default build |
| `Main.lean` | `lake exe omega`: halting counts per bit length, and bounds, for U2; helpers in `Chaitin/Cli.lean`; the untrusted profiler of `u2-profile` in `Chaitin/U2/ProfileCli.lean`, and the untrusted measurements of `u2-headroom` and `u2-hfrac` in `Chaitin/U2/HeadroomCli.lean`; `u2-run`, the proved bounds function run in parallel (`u2RunCmd`) |

## Building

The Lean libraries (see `lakefile.toml`):

* `Chaitin` (root `Chaitin.lean`): U2, `Chaitin/Computability` and `Chaitin/Compile`. `ChaitinCore` is U2's
  Mathlib-free computational core, compiled with `precompileModules`.
* `ChaitinTests`: U2's tests and certificates.
* `ChaitinDeep`: U2's slow certificates, not in the default build.
* `ChaitinChunks`: U2's chunked certificates written by `omega u2-chunks`, not in the default
  build: `lake build Chaitin.U2.Chunks.B72T72D0` and the hand-written `B72T72D0Digits` on top of
  it (`omega2_pre_49`); the earlier `D72K4` and `D72K4Digits` (`omega2_pre_48`).

```
lake build                    # U2, Computability and Compile, with their tests
lake exe omega u2-run 72         # the proved bounds function at depth 72, jobs in parallel
lake build Chaitin.U2.Chunks.B72T72D0Digits  # the certificate at depth 72 and its 49 bits
lake build ChaitinDeep        # U2 certificates at depths 44 and 56 to 68
lake exe omega u2-table 61    # halting counts of U2 per length, next to the paper's Table 2
lake exe omega u2-bounds 76   # bounds on Ω_U2
lake exe omega u2-bounds-b 60    # the same with data-mode bounds at the runs still reading
lake exe omega u2-bounds-x 60    # u2-bounds without and with the dead check on unfinished text
lake exe omega u2-bounds-l 60    # u2-bounds-b without and with the lower bound on open text
lake exe omega u2-headroom 48 16 # how much of the open text charge is real mass (untrusted)
lake exe omega u2-adaptive 64 60 64  # the adaptive explorer: depth ≤ 64, thresholds 2^-60, 2^-64
lake exe omega u2-best 68 68 0   # the combined explorer: every bound at once, depth ≤ 68
lake exe omega u2-estimate-best 76 76 0  # estimated cost and gap of u2-chunks-best 76 76 0
lake exe omega u2-estimate 80 4  # estimated cost and gap of a certificate, from samples
lake exe omega u2-profile 60 4   # where the gap and the time of u2-bounds 60 … 4 go
```

`omega table` and `omega bounds` are `u2-table` and `u2-bounds`.

## The machine U2 (Calude & Dinneen 2007)

`Chaitin.U2` is the machine U2 of Calude & Dinneen, *Exact Approximations of Omega Numbers*
(IJBC 17(6), 2007, 1937–1954; CDMTCS report 293; see [References](#references)): 16 symbols of 4 bits (`a`–`h + , = & ! % 0 1`), the
instructions `=R1,X,R3` (jump to the label held in `R3` if `R1 = X`), `&R1,X`, `+R1,X`, `!R1`
(read one raw bit) and `%`, and words of `4·|text| + |data|` bits. The
decisions on what the paper leaves open, each with its evidence from Table 2, are in the
docstring of `Chaitin/U2/Syntax.lean`: registers start at 0 and may be read before they are
written, new register names come in shortlex order (`a, …, h, aa, …`), `R3` is a register,
a jump to the label of `%` halts and a larger label is an illegal branch, constants have no
leading zeros, and the data must be read exactly.

`lake exe omega u2-table N` prints the halting counts per length next to Table 2 and the
partial sums `Ω^k_{U2}`. `countU2` never calls a run non-halting because of a step cutoff:
between reads a run ends at `%`, an illegal branch, a read, or an exact repeat, and a run still
going after the fuel must be proved dead by an abstract check (exact-or-lower-bound register
values plus exact differences between registers), or it is reported as undecided. The check is
not yet proved sound in Lean. `bruteU2`, which runs every parsed word with `run`, gives the
same counts up to 29 bits (in the tests).

Results:

* **Every count from 1 to 61 bits equals Table 2**, and every length is exact (no undecided
  run). So the paper's semantics are the ones above, and no alternative reading was needed.
  The readings the counts rule out: a constant as `R3` (28 bits would have 15, not 10),
  plain lexicographic register names, where `aa` comes right after `a` (24 bits would have 6,
  with `&a,aa%` and `+a,aa%`), and forbidding a read of a register before it is written
  (20 bits would lose `&a,b%` and `+a,b%`).
  Single-letter register names give the same counts up to 61 bits, since a ninth register
  needs at least 20 symbols.
* **The partial sums `Ω^k_{U2}` agree with all 61 lines printed in §6.**
* **No halting word of up to 75 bits executes `=` more than 39 times**, so the paper's cutoff
  of 1000 branches lost nothing in this range. The most is `!a=a,b,a%` with data `0…01`.
* **Every count up to 75 bits is exact.** From 62 bits the paper gives lower bounds. Ours are
  the paper's plus 9 at each of 62–67 bits, which fits the 9 prefixes of 61 bits (§6, `M'_61`)
  that it did not extend and that halt once per further length, and larger from 68 bits, where
  its unextended prefixes of 67 bits start to count:

  | bits | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 |
  |---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
  | exact | 153260 | 663552 | 263041 | 832881 | 441586 | 819176 | 1012067 | 1376864 | 5930765 | 2600862 | 11538156 | 7063669 | 15704835 | 9097745 |
  | Table 2 (lower bound) | 153251 | 663543 | 263032 | 832872 | 441577 | 819167 | 805542 | 1235011 | 5463760 | 2229745 | 10462631 | 6092344 | 12432992 | 4798158 |

  At 76 bits 4 runs are undecided, such as `+a,b+c,b+b,1=a,c,d%`: `a` and `c` both grow by
  the growing `b`, so they stay equal, which differences known only from exact values cannot
  show. A relational domain (linear equalities between registers) would settle them.

### Certified bounds on Ω_U2

`Ω_U2 = ∑_{w halts} 2^{-|w|}` (`Chaitin/U2/Omega.lean`), with `|w| = 4·|text| + |data|`. The
domain of U2 is prefix-free (`halts_prefixFree`), so `Ω_U2 ≤ 1/2` (`omega2_le_half`) and the generic `tailOf` facts
of `Chaitin/Computability/Kraft.lean` apply. The explorer walks the text symbol by symbol and the data bit by
bit, and runs each data prefix from the start for at most `fuel` steps. A run that halts, ends in
`fatal` (illegal branch, unread data) or repeats a configuration exactly settles its prefix, and
so does a text the parser rejects. Every other prefix adds its full weight to the upper bound:
text with fewer than 4 bits left, complete programs that still read after `r` bits, and runs
still going after `fuel` steps.

At a run that reads past its data or is still going, the explorer can also try a proved check
that `%` is unreachable from the current configuration for every future input (`deadFrom` in
`Chaitin/U2/Dead.lean`, sound by `deadFrom_sound`). It is an abstract interpretation: each
register is `exact n` or `≥ n`, capped at 64, `!R` gives both 0 and 1, and `=` refines both sides
on each branch. A worklist collects the abstract configurations reachable from the current one,
and the check verifies that the set contains it, is closed under the abstract step, and has
none at `%`. A prefix it proves dead adds nothing. `omega2_bounds fuel r lo hi h` turns
`u2Bounds fuel r = (lo, hi)` (without the check) into `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r`, and
`omega2_bounds_dead` does the same for `u2BoundsDead` (with it; `omega2_bounds_dead_with` for
any cap and search budget). The worklist is a tree map
keyed by a list of numbers, which the kernel can evaluate: `omega2_bounds_28_dead` (in
`Examples`) and `omega2_bounds_44_dead_kernel` (in `ChaitinDeep`) are checked by
`decide +kernel`. The potential's table is too slow for the kernel, so the certificates that use
the potential rely on `native_decide`. Compiled code (the `omega` commands and `native_decide`)
runs faster equivalents, connected by proved `@[csimp]` lemmas: `deadFromFast` does the same
search over a hash set and skips the second closure check, which always passes when the search
succeeds (`deadFrom_eq_fast` in `Chaitin/U2/DeadFast.lean`), and `exploreDRMemo` keeps, per
program, the verdicts of the check by configuration, since the runs on different data prefixes
often stop at the same one (`exploreDR_eq_memo` in `Explore`). The unproved abstract check of
`countU2` is not used.

Open text is bounded by a potential (`Chaitin/U2/Potential.lean`, sound by `tailOf_le_pot` in `Chaitin/U2/PotentialSound.lean`). A
halting word must finish its text, and the parser accepts few symbols in most states (after an
opcode only the `nregs + 1` allowed register names). The key of a parser state keeps the number
of registers (up to 8), the opcode, the slot and the register name in progress, and whether a
constant is `0`; `feed_key` proves that the key predicts what `feed` accepts. A table with one
entry per key (1413 keys), computed by value iteration and checked once to be a super-solution
(`T(k) · 16 ≥ ∑_c T(k after c)`, with full weight after `%`), bounds the mass below each open
text prefix; a table that fails the check falls back to full weight. The table's entry at the
empty text is `0.06276` (rounded up), itself an upper bound on Ω_U2. `omega2_bounds_pot` certifies `u2BoundsPot fuel r`, which uses both
the check and the potential. All of these bounds come from one soundness proof, `exploreTP_sound` in
`Chaitin/U2/Bounds.lean`, for any potential in units of `1 / D`; open text at full weight is the
case `D = 1`.

`lake exe omega u2-bounds r` prints these numbers, `u2-bounds-dead r` those with open text at
full weight, and `u2-bounds-plain r` those with neither the check nor the potential. Ω_U2 starts with 3 zeros (`%` has 4 bits), so the significant bits are the fixed bits
after them. The gap is in units of `2^{-r}`.

| depth | check | lower bound | upper bound | gap | open text | still reading | undecided | precision | fixed bits | significant | checked by |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 20 | none | `65800/2^20` | `65858/2^20` | 58 | 56 | 2 | 0 | 14.14 | 13 | 10 | kernel |
| 28 | none | `16845386/2^28` | `16845813/2^28` | 427 | 386 | 41 | 0 | 19.26 | 19 | 16 | kernel |
| 36 | none | `4312430100/2^36` | `4312433510/2^36` | 3410 | 3183 | 227 | 0 | 24.26 | 20 | 17 | kernel |
| 44 | none | `1103982166984/2^44` | `1103982199914/2^44` | 32930 | 28102 | 4820 | 8 | 28.99 | 28 | 25 | kernel, in `ChaitinDeep` |
| 28 | `deadFrom` | `16845386/2^28` | `16845813/2^28` | 427 | 386 | 41 | 0 | 19.26 | 19 | 16 | kernel |
| 44 | `deadFrom` | `1103982166984/2^44` | `1103982197781/2^44` | 30797 | 28102 | 2695 | 0 | 29.09 | 29 | 26 | kernel, in `ChaitinDeep` |
| 56 | `deadFrom` | `4521910968356973/2^56` | `4521910969422345/2^56` | 1065372 | 1033405 | 31967 | 0 | 35.98 | 31 | 28 | `native_decide`, in `ChaitinDeep` |
| 60 | `deadFrom` | `72350575494225995/2^60` | `72350575497274291/2^60` | 3048296 | 2764738 | 283554 | 4 | 38.46 | 37 | 34 | `native_decide`, in `ChaitinDeep` |
| 64 | `deadFrom` | `1157609207911756409/2^64` | `1157609207923700372/2^64` | 11943963 | 11199912 | 743983 | 68 | 40.49 | 39 | 36 | `native_decide`, in `ChaitinDeep` |
| 68 | `deadFrom` | `18521747326599182355/2^68` | `18521747326633518565/2^68` | 34336210 | 30497784 | 3837310 | 1116 | 42.97 | 42 | 39 | `native_decide`, in `ChaitinDeep` |
| 44 | both | `1103982166984/2^44` | `1103982170053/2^44` | 3069 | 374 | 2695 | 0 | 32.42 | 32 | 29 | `native_decide` |
| 48 | both | `17663714715079/2^48` | `17663714720694/2^48` | 5615 | 2444 | 3171 | 0 | 35.54 | 35 | 32 | `native_decide` |
| 52 | both | `282619435499950/2^52` | `282619435525988/2^52` | 26038 | 3777 | 22261 | 0 | 37.33 | 36 | 33 | `native_decide` |
| 56 | both | `4521910968356973/2^56` | `4521910968413526/2^56` | 56553 | 24586 | 31967 | 0 | 40.21 | 38 | 35 | `u2-bounds` only |
| 60 | both | `72350575494225995/2^60` | `72350575494550131/2^60` | 324136 | 40578 | 283554 | 4 | 41.69 | 41 | 38 | `u2-bounds` only |
| 64 | both | `1157609207911756409/2^64` | `1157609207912766857/2^64` | 1010448 | 266397 | 743983 | 68 | 44.05 | 43 | 40 | `u2-bounds` only |
| 68 | both | `18521747326599182355/2^68` | `18521747326603485534/2^68` | 4303179 | 464753 | 3837310 | 1116 | 45.96 | 44 | 41 | `u2-bounds` only |
| 72 | both | `296347957225638395532/2^72` | `296347957225655245405/2^72` | 16849873 | 3093783 | 13738050 | 18040 | 47.99 | 47 | 44 | `u2-bounds` only |
| 72, `k = 4` | both | `4741567315610379263291/2^76` | `4741567315610483822178/2^76` | 6534931 | 3093783 | 3423097 | 18052 | 49.36 | 48 | 45 | `native_decide`, chunked (16 slices), in `ChaitinChunks` |
| 76 | both | `4741567315610381705472/2^76` | `4741567315610473490621/2^76` | 91785149 | 5660872 | 85834611 | 289666 | 49.55 | 48 | 45 | `u2-bounds` only |

"both" is `deadFrom` and the potential; the open text with the potential is rounded up. The row
with `k = 4` walks data to 76 bits (see **Data margin** below); its counts are in units of
`2^{-72}`, rounded up. It is the certificate `omega2_bounds_D72K4`
(`Chaitin/U2/Chunks/D72K4.lean`, `lake build Chaitin.U2.Chunks.D72K4`), precision 49.36. The
combined explorer (see **The combined explorer** below) does better: 50.74 at depth 72 and 53.68
at depth 76, and with the lower bound on open text 53.82 at depth 72.

Without the check, the gap at depth 52 was 835185 (564152 still reading, 2366 undecided) and at
depth 56 9769303 (8697752 still reading, 38146 undecided), precision 32.33 and 32.78. The check
removes 96% of the still-reading mass at depth 52 and over 99% at depth 56, and every undecided
run up to depth 56. The potential cuts the open text by a factor of 75 at depth 44 and 66 at
depth 68, and leaves every lower bound unchanged.

`omega2_bounds_B72T72D0` fixes 49 bits (46 significant),
`0.0001000000010000101001110111000011111010010110111` (`omega2_pre_49`, in
`Chaitin/U2/Chunks/B72T72D0Digits.lean`, which like `B72T72D0` is not in the default build:
`lake build Chaitin.U2.Chunks.B72T72D0Digits`); `omega2_bounds_D72K4` fixes the first 48 of them
(`omega2_pre_48`, in `D72K4Digits`).
`Ω2pre_of_bounds` (`Chaitin/U2/Digits.lean`) turns bounds `lo/2^r ≤ Ω_U2 ≤ hi/2^r` with
`lo / 2^(r-k) = hi / 2^(r-k) = N` into `Ω2pre k = numeral k N`, the first `k` bits of Ω_U2
(`Ω2pre`, from `Chaitin/U2/Random/MartinLof.lean`); `hi / 2^(r-k) = N` gives
`hi < (N+1)·2^(r-k)`, so the top endpoint cannot carry into bit `k`. `Examples` applies it to
the kernel-checked `omega2_bounds_36` (`omega2_pre_20`, 20 bits) and to `omega2_bounds_52_k4`
(`omega2_pre_38`, 38 bits).
The paper claims 40 exact bits, `0001000000010000101001110111000011111010` (§6, from its upper
bound at 85 bits and lower bound at 84, without a proof of non-halting); our 49 bits agree with
all 40,
and our lower bound at depth 56 equals the paper's `Ω^56_{U2}` digit for digit. The open text at
depth 60, 2764738 at full weight, equals the paper's `N_60`. With the potential but without the
data-mode bounds below, most of what is left of the gap is complete programs still reading (89%
at depth 68, 94% at depth 76); that mass does not change with the cap (16 to 256) or the search
budget (2000 to 20000) at depth 60.

**Data margin.** Almost every complete program still reading at the cutoff halts within a few
more data bits. `exploreTP` takes a margin `k`: the text is cut at `r` bits as before, the data
of complete programs is walked to `r + k` bits, and everything is counted in units of
`2^{-(r+k)}` (`omega2_bounds_potK`, and `omega2_bounds_potK_with` for any cap and search budget
of `deadFrom`; `k = 0` is
`omega2_bounds_pot`). `lake exe omega u2-bounds r fuel cap budget k` prints these bounds;
`omega2_bounds_52_k4` in `Examples` is the certificate for `r = 52`, `k = 4`. The gap, in units
of `2^{-r}`, and the precision:

| text depth `r` | `k = 0` | `k = 4` | `k = 8` | `k = 12` | `k = 16` |
|---|---|---|---|---|---|
| 52 | 26038 (37.33) | 4426 (39.89) | 3901 (40.07) | – | 3791 (40.11) |
| 60 | 324136 (41.69) | 70311 (43.90) | 45301 (44.53) | 42493 (44.63) | 41306 (44.67) |
| 68 | 4303179 (45.96) | 1132718 (47.89) | 675210 (48.64) | – | – |
| 72 | 16849873 (47.99) | 6534931 (49.36) | – | – | – |

What is left is the open text (40578 at depth 60, 464753 at depth 68), which the margin does not
touch (gaps rounded to whole units). `k = 4` removes most of the still-reading mass. Larger
margins gain little more, at a cost that grows quickly with `k`. The data-mode bounds below
replace the margin.

**Resumed data runs.** `exploreDR` continues a run from the configuration at which it read past
its data, with Brent's cycle detection (Brent 1980) in the same state (`brentS`), instead of running it again
from the start for each longer data prefix. `exploreDR_eq` proves that it gives exactly the
tally of `exploreD`, so every certificate is unchanged.

**Dead unfinished text.** At a text prefix cut inside the program, the finished instructions
start the body of every program that completes it (`done_prefix_body`), and every run starts at
label 0 with every register 0. `textDead` (`Chaitin/U2/TextDead.lean`) runs the abstract
interpretation of `deadFrom` over the finished code from there, and fails wherever the run might
leave it: at a label past it, at `%`, and at a jump whose target could be past it (the final size
is unknown, so such a label might be `%`). If the closed set never leaves the finished code, no
completion halts, for any data, and the whole subtree has mass 0 (`textDead_sound`,
`tailOf_textDead`). Registers that later instructions add start at 0 and the finished code never
touches them, so the abstract start has the current register count; the proof pads it with
`exact 0` up to the program's. Most finished code is ruled out first by two concrete runs on
all-zero and all-one data (`textEscapes`), which lose nothing: when one of them leaves the
finished code, the abstract search fails too.

`exploreTPX` is `exploreTP` with a check `chk : TextCheck` (`PState → Bool`) at each text child:
a child it accepts adds nothing and is not walked. Any check with `TextCheck.Sound chk` (no word
through an accepted state halts) gives `omega2_bounds_potX_with`; `omega2_bounds_potX` uses
`textCheck`, which runs `textDead` (cap 8, budget 2000) only where an instruction was just
finished (`PState.atBoundary`). The verdict depends only on the finished code, so this loses
nothing against checking every state, and up to depth 60 caps of 8 and 64 prove the same. A
concrete run of the finished code adds nothing either: with exact values the abstract search
follows it, and raising the cap to 1000 changes nothing at depth 52. Caching by the finished code
helps only among siblings: the text determines the finished code, except that the four opcodes
after a state finish the same instruction, so one verdict could serve all four. `omega2_bounds_36_x` in
`TextDeadTests` is a small certificate. `lake exe omega u2-bounds-x r fuel cap budget k [tcap]
[tbudget]` compares the bounds without and with the check, in units of `2^{-(r+k)}`:

| `r`, `k` | open text | gap | text states walked | complete programs reached | precision |
|---|---|---|---|---|---|
| 52, 0 | 3777 → 3484 (−7.8%) | 26038 → 25745 | 414987 → 369911 (−11%) | 43617 → 39311 | 37.33 → 37.35 |
| 52, 4 | 60426 → 55741 (−7.8%) | 70809 → 66124 | same as `k = 0` | same | 39.89 → 39.99 |
| 56, 0 | 24586 → 21171 (−13.9%) | 56553 → 53138 | 1448392 → 1267893 (−12%) | 79457 → 73873 | 40.21 → 40.30 |
| 56, 4 | 393373 → 338736 (−13.9%) | 425306 → 370669 | same as `k = 0` | same | 41.30 → 41.50 |
| 60, 0 | 40578 → 36326 (−10.5%) | 324136 → 319884 | 4213130 → 3642233 (−14%) | 432252 → 376003 | 41.69 → 41.71 |
| 60, 4 | 649247 → 581201 (−10.5%) | 1124974 → 1056928 | same as `k = 0` | same | 43.90 → 43.99 |

The lower bounds and the still-reading mass do not change: the complete programs below dead text
were already settled by `deadFrom`.

**Data-mode bounds.** A complete program still reading at the cutoff need not count at full
weight. Let `h(pc, regs)` be the halting mass from a configuration over fair-coin input: the sum
of `2^{-|x|}` over the bit strings `x` with which the run from `⟨pc, regs, x⟩` halts (`hmass`,
in `Chaitin/U2/DataBoundSound.lean`). Below a data prefix `p` whose run is at `c` with all its
data read, the halting words weigh `2^{-|p|} · h(c.pc, c.regs)` (`tailOf_eq_hmass`).
`dataBound P prm pc regs` (`Chaitin/U2/DataBound.lean`) gives `(lo, hi)` with
`lo ≤ 2^32 · h ≤ hi` (`dataBound_sound`). Its nodes are the abstract configurations of
`deadFrom`, which are the concrete ones while no value reaches the cap and no `≥` value appears.
A read averages its two successors, `%` is worth 1, and the other instructions choose among the
successors of the abstract step, one of which is the concrete one. A worklist collects up to
`budget` nodes, and `DGraph.ok` checks the graph against the step. `lo` comes from in-place
Bellman updates from 0, rounding down and taking the minimum at a choice (0 where the step may
be an illegal branch). Each update keeps `lo ≤ 2^32 · h` because `h` satisfies the same equations,
so no fixed-point argument is needed. `hi` starts at 0 on the nodes that cannot reach `%` and at
`2^32` elsewhere, iterates down rounding up and taking the maximum, and is then checked to be a
super-solution. That gives `hi ≥ 2^32 · h` by induction on the number of steps. `deadFrom` is
the case `hi = 0`.

`exploreTPB` is `exploreTP` with these bounds at the runs still reading at `r + k` bits, and at
runs still going after `fuel` steps with all data read. `lo` goes into the lower bound and `hi`
into the upper one, in units of `2^{-(r+k)}/2^32`, with the lower bound rounded down and the upper
one rounded up. Each program gets one table, built at its first read past the data with at most
`dbLazy` bits left, and later configurations are looked up in it. The walk stops at a read past
the data whose interval is exact up to rounding. `omega2_bounds_potB` certifies
`u2BoundsPotB fuel r k`, and `omega2_bounds_potB_with` does so for any cap, budget and number of
rounds. `lake exe omega u2-bounds-b r [fuel] [cap] [budget] [k] [lazy] [loRounds] [hiRounds]`
prints the bounds. The certificates `omega2_bounds_28_b` and `omega2_bounds_44_b` in `Examples`
use `native_decide`. At depth 44 the gap drops from 3069 to 374, precision 32.42 to 35.45. The
gap, in units of `2^{-(r+k)}`, with the precision:

| text depth `r` | `k` | `u2-bounds` gap (precision) | `u2-bounds-b` gap (precision) | still reading left |
|---|---|---|---|---|
| 52 | 0 | 26038 (37.33) | 3778 (40.12) | 1 |
| 52 | 4 | 70809 (39.89) | 60427 (40.12) | 1 |
| 56 | 0 | 56553 (40.21) | 24587 (41.41) | 1 |
| 56 | 4 | 425306 (41.30) | 393374 (41.41) | 1 |
| 60 | 0 | 324136 (41.69) | 40583 (44.69) | 5 |
| 60 | 4 | 1124974 (43.90) | 649311 (44.69) | 65 |
| 64 | 0 | 1010448 (44.05) | 266465 (45.98) | 69 |
| 68 | 0 | 4303179 (45.96) | 466600 (49.17) | 1847 |

What is left is almost all open text: 40578 of the 40583 at depth 60. The bounds also settle the
runs still going after `fuel` steps (4 at depth 60). With them a data margin no longer helps,
since it only refines the still-reading mass. The results do not change for caps from 16 to
256, budgets from 200 to 5000, rounds from 50 to 400, or `lazy` from 0 to 64 at depth 60.

**Lower bound on open text.** With the data-mode bounds, the open text is nearly all of the
gap, and most of it is real halting mass, not slack in the potential. `lake exe omega
u2-headroom r extra` (untrusted) explores each open text leaf of `u2-bounds-b r` to `extra` more
depth and compares the charge with the interval on the mass below it: the mass is 94% of the
charge at depth 36, 92% at 44, 86% at 48, 88–90% at 52 and 78–83% at 56, spread evenly over the
parser keys. So a sharper potential could remove at most 6% to 22% of the open text, about a
third of a bit. `lake exe omega u2-hfrac L extra` gives the same picture for complete texts:
85% to 100% of the mass of the complete texts of each length up to 12 symbols halts.

The bound is therefore taken from below as well (`Chaitin/U2/LowPot.lean`, sound by
`tailOf_ge_potLo` in `Chaitin/U2/LowPotSound.lean`). Let `B` be the finished instructions of an
open text prefix and `Q = B%`. Complete the text with straight-line code `R`, instructions
without `=`, then `%`: a run of `B R %` that halts in `Q` reaches the start of `R` with its data
read, and then halts on every continuation of one bit per `!`, so `B R %` halts with at least
the mass of `Q` (`hmass_straight`, with the registers `R` adds padded by zeros). The
straight-line completions weigh `F(key)`, computed by value iteration from 0 rounding down
(`slTable`), with `0` inside `=`. Every iterate is a lower bound, because the mass satisfies the
equations each round rounds down, so neither a fixed point nor a check is needed; the induction
needs `feed` to accept the same symbols on a state as on its key (`feed_map_key`, for the
well-formed states that the parser reaches). `=` needs at least six symbols, so `F` at the empty
text equals the potential's `T` to five digits. The mass of `Q` (`qOf`) comes from its run on the
empty data: `1` if it halts, `0` if it fails or loops, `1` if no `=` follows its first read, and
otherwise the lower end of `dataBound` from that read (`dataLo`). The leaf gets
`potLo = qOf · F / potD`, added to the lower bound. `exploreTPL` is `exploreTPB` with it, and
`exploreTPLC` keeps `qOf` of the finished code down the tree (`exploreTPLC_eq`).
`omega2_bounds_potL` certifies `u2BoundsPotL fuel r k`, and `omega2_bounds_44_l` in `LowPotTests`
is a small certificate. `lake exe omega u2-bounds-l r [fuel] [k]` prints both bounds; the time ratio is that of the two
runs:

| depth `r` | precision `u2-bounds-b` → `u2-bounds-l` | gained | gap `u2-bounds-b`, `u2-bounds-l` | open text above, below | time ratio |
|---|---|---|---|---|---|
| 52 | 40.12 → 42.69 | 2.57 | 3778, 635 / 2^52 | 3777, 3143 | 1.6 |
| 56 | 41.41 → 43.53 | 2.12 | 24587, 5685 / 2^56 | 24586, 18901 | 1.6 |
| 60 | 44.69 → 47.04 | 2.35 | 40583, 7948 / 2^60 | 40578, 32634 | 2.0 |
| 64 | 45.98 → 47.96 | 1.98 | 266465, 67380 / 2^64 | 266397, 199084 | 1.8 |

One more depth adds about 0.8 of precision for 1.5 to 2 times the time, so the lower bound is
worth about 2.5 to 3 depths for the cost of one: `u2-bounds-l 60` is more precise than
`u2-bounds-b 64` in less time. The combined explorer uses it too (below). Almost all of the extra time is `dataLo` on the programs `Q`
with an `=` after their first read. What the lower bound misses is the text inside an
unfinished `=` (no lower bound there) and the completions through `=`.

**Chunked certificates.** `lake exe omega u2-chunks r k root [slices] [fuel]` writes the
certificate for text depth `r` and margin `k` as modules under `root/Chaitin/U2/Chunks/` (target
`ChaitinChunks`, not in the default build): `Jobs.lean` holds the frontier, the text prefixes
that are split into their children (first uniformly, then wherever a job's cost, timed with 8
fewer text bits, exceeds a quarter of a slice's share), and each slice module `C<i>` proves
`u2ChunkSum … a n = ⟨…⟩` by `native_decide` with the value the generator computed in parallel.
The top module chains the slices with `u2JobsFrom_step` and applies `omega2_bounds_jobs`; any
frontier gives the same sum (`sumT_frontier`). Running the generator again keeps the frontier,
the cuts and every slice already written.

**Estimates.** `lake exe omega u2-estimate r k [samples] [threads]` predicts what
`u2-chunks r k` would cost and give, without running it. It builds the same
frontier, runs every job with 8 fewer text bits (with 68 text bits above `r = 76`), sorts the jobs into 8 strata by that cost and
runs a seeded random sample of each stratum (default 256 jobs, under a time limit) at full depth. It
prints the estimated CPU and wall time with 95% intervals, the estimated gap and its split, a
lower bound on `lo` that is exact (the halting mass with fewer text bits, scaled) plus a sampled
increment, and the precision, about `r + k − log2 gap`. Runs still going when time is up
count at their elapsed time, and the output then marks the times as lower bounds. It is untrusted: timings and
sampling, not a proof. With `samples` at least the number of jobs it runs every job and reproduces
the tally of `u2-bounds` exactly.

**Profile.** `lake exe omega u2-profile r k [top] [fuel] [cap] [budget]` walks the tree of
`u2-bounds r fuel cap budget k` with an instrumented copy of the explorer
(`Chaitin/U2/ProfileCli.lean`), checks that its tally equals that of `u2-bounds`, and prints the
gap split; the `top` (default 30) complete programs by mass still reading or undecided, each with
whether the configurations `(pc, regs)` reachable from its start over all data form a finite set
(at most 10000), and the share of the gap held by such programs; the open text by parser key and
by its first 5 and 8 symbols; and the time of the potential table, `brentS` and `deadFrom`, their
call counts, the steps of `brentS`, the text and data nodes, and the slowest data walks. It is
untrusted, like `u2-estimate`.

**Adaptive exploration.** `exploreTA` (`Chaitin/U2/Adaptive.lean`) replaces the uniform depth
by thresholds on what a leaf leaves open, in units of `2^{-R}` for a maximum depth `R`. A text
prefix with `b` bits left and parser state `s` is split into its 16 symbols when `b ≥ 4` and its
potential `2^b · pot s` is at least `E`, and is otherwise a leaf charged that potential. A
complete program whose run reads past its data gets a *leaf charge* `(lo, hi)` at the
configuration `c` of the read, in units of `1 / potD` of its weight; it is split into its two data
bits when `b > 0`, `lo < hi` and `Ed ≤ 2^b · (hi - lo)`, and is otherwise charged `2^b · lo` below and
`2^b · hi` above. `deadFrom` and the resumed runs are as in `exploreDR`. Any charge with
`LeafCharge.Sound potD ch` (`lo ≤ potD · h ≤ hi` for the halting mass `h = haltMass P c` at every
reachable configuration that reads past its data) gives `omega2_bounds_adaptive_with`; the full
weight `(0, potD)` gives `omega2_bounds_adaptive` for `u2BoundsA fuel R E Ed`, and `chargeDead`
is the charge of a separate dead check. `omega2_bounds_jobsA` does the same for the adaptive job
values `u2JobValA` of any frontier of `Jobs.lean` (`u2ChunkSumA`, `u2JobsFromA_step`), and
`u2BoundsA_zero` proves that with `E = Ed = 0` the bounds are those of `u2BoundsPotK fuel R 0`.
`omega2_bounds_adaptive_48` in `AdaptiveExamples` is a certificate.

`lake exe omega u2-adaptive R t td [fuel]` stops text whose open mass is below `2^{-t}` and data
below `2^{-td}` (`E = 2^{R+32-t}`, `Ed = 2^{R+32-td}`). With the full-weight charge, `td` is a
uniform data depth. The potential is close to a fixed point, so a text prefix cut early is charged
about what its children would be; splitting text gains only where programs below it complete.
`t` therefore gives the bounds of text depth `t`, to one unit of `2^{-R}`, while visiting a
fraction of the text tree:

| uniform `u2-bounds r … k` | adaptive `u2-adaptive R t td` | precision | text nodes (uniform, adaptive) |
|---|---|---|---|
| `r = 60, k = 4`, gap 1124974 / 2^64 | `64 60 64`, gap 1124975 / 2^64 | 43.90 | 4213130, 2389338 |
| `r = 64, k = 4`, gap 5560580 / 2^68 | `68 64 68`, gap 5560581 / 2^68 | 45.59 | 15413042, 4864344 |
| `r = 68, k = 2`, gap 8515397 / 2^70 | `70 68 70`, gap 8515399 / 2^70 | 46.98 | 45910826, 25379228 |

(uniform text nodes counted at `k = 0`). At equal work the two reach the same precision: the
data nodes, which the text threshold does not touch, are most of the work (34600604 of them in the
last row). A text depth of `t` with `R` a few bits above it lets high-potential text go deeper
(`72 68 70` reaches precision 47.2). The combined explorer below gives the data threshold a
tighter charge.

**The combined explorer.** `exploreTB` (`Chaitin/U2/Best.lean`) is the adaptive text walk of
`exploreTA` with the dead check on unfinished text of `exploreTPX` (a text child on which the
check holds adds nothing and is not walked), and with a leaf charge that keeps a state per
program: a `Charger α` builds a state at the first configuration of a complete program whose run
has read all its data, and `charge P x c` gives the bounds at `c`, if it has them, and the state
for the data bits below `c`. `chargerTable` builds `dataBound`'s table there once per program, and
a new one below a configuration the table does not have. The charge also bounds the runs still
going after `fuel` steps with all data read, as in `exploreDB`, and a data node is split only
when its interval is wider than one unit. The potential is a parameter, and so is a lower
potential `potL`: an open text leaf with `b` bits left adds `2^b · potL s` to the lower charges
(`dlo`), next to `2^b · pot s` in the upper ones. The default is `potLo` (see **Lower bound on
open text** above); `exploreTBC` keeps `qOf` of the finished code down the tree, and
`exploreTBC_eq` proves it equal to `exploreTB` with `potLo`. The text threshold still looks at
`pot` alone.

The two halting masses agree with all data read (`haltMass_eq_hmass`: data appended to the
input or in place of it), so `dataBound` is a sound `LeafCharge` too (`chargeData_sound`). A
charger is sound when an invariant on its states holds for every state it builds, is kept by
every charge, and makes every bound it gives hold (`Charger.Sound`; `BTable.Sound` for
`chargerTable`). `omega2_bounds_best_with` gives bounds on `Ω_U2` for any sound text check, sound
charger, potential that bounds open text from above and lower potential that bounds it from
below (`hlo`, by `tailOf_ge_potLo` for `potLo`); `omega2_bounds_best` is the default instance
`u2BoundsBest fuel R E Ed` (`deadFrom`, `textCheck`, `chargerTable dbDefault`, `u2Pot`, `potLo`),
and `omega2_bounds_jobsBest` the same for its job values `u2JobValBest` of any frontier
(`u2ChunkSumBest`, `u2JobsFromBest_step`). Without the lower bound (`potL = 0`) they are
`u2BoundsBest0`, `u2JobsFromBest0`, `omega2_bounds_best0` and `omega2_bounds_jobsBest0`. With no
text check, no charge and `potL = 0` it is `exploreTA` with the full-weight charge
(`exploreTB_none`). `BestExamples` has certificates at depths 44 and 48, with and without the
lower bound.

`lake exe omega u2-best R t td [fuel]` takes the thresholds of `u2-adaptive`. The data bounds are
nearly exact, so a data node almost never needs splitting: `td` changes nothing between `0` and
`R` (at depth 64 the tally is the same for every `td` from 0 to 64). Text cut below depth `R`
loses about as much as text depth `R - 4` would (`68 66 0` gives the bounds of depth 64 at about
that work), so the best setting is a uniform text depth, `t = R`, with `td = 0`. Against
`u2-bounds-b R … 0`, the text check removes text without changing `lo`, and the lower bound on
open text then raises `lo` without changing `hi`. The precision columns are `u2-bounds-b R … 0`,
`u2-best R R 0` without the lower bound (`u2BoundsBest0`) and with it (`u2BoundsBest`), and the
time ratio is that of `u2-best R R 0` and of `u2-run R` with the lower bound to without:

| `R` | precision: `u2-bounds-b` → without → with | gap without, with | fixed bits (without, with) | time ratio (`u2-best`, `u2-run`) |
|---|---|---|---|---|
| 60 | 44.69 → 44.85 → 48.15 | 36330, 3695 / 2^60 | 44, 45 | 1.5, 1.8 |
| 64 | 45.98 → 46.24 → 49.51 | 222143, 23058 / 2^64 | 46, 49 | 1.5, 1.7 |
| 68 | 49.17 → 49.37 → 52.60 | 405623, 43371 / 2^68 | 48, 52 | 1.8, 2.1 |
| 72 | 50.43 → 50.74 → 53.82 | 2519995, 296836 / 2^72 | 49, 53 | 1.8, 2.0 |
| 76 | – → 53.68 → – | 5249166 / 2^76, – | 52, – | – |

The lower bound gains 3.1 to 3.3 of precision for 1.5 to 2.1 times the time, where one more
depth gains about 0.8 for 1.5 to 2 times: depth 72 with it is more precise than depth 76 without
it, at about a fifth of the time. Depth 72 without it is the certificate `omega2_bounds_B72T72D0`,
written by `u2-chunks-best 72 72 0` with 16 slices before the lower bound was added (so with
`u2JobsFromBest0`). Depth 76 without it is a proved-program run (`u2-run 76`, below); with it,
the estimate from the time ratio at depth 72 is past the time limit for a run, so it was not
run.

**Proved-program runs.** `lake exe omega u2-run R [t] [td] [fuel] [target]` evaluates
`u2JobsFromBest fuel E Ed R splits 0` in the compiled binary, with the jobs in parallel, and
prints its bounds and the call that `omega2_bounds_jobsBest` covers. `runSplits R target` refines
the text level by level until there are at least `target` jobs (default 300). Any splits are
sound, but a job does not apply the text check at its own root, so many jobs widen the gap a
little: at depth 60, 460 jobs give exactly the bounds of `u2-best 60 60 0`, 1352 a slightly wider
gap. At depth 72 it gives the headline bounds, precision 53.82; without the lower bound on open
text (`u2JobsFromBest0`) it reproduced `omega2_bounds_B72T72D0` exactly.

`lake exe omega u2-chunks-best R t td root [slices] [fuel]` writes the chunked certificate
`Chaitin.U2.Chunks.B<R>T<t>D<td>` as `u2-chunks` does (the same frontier, cuts and resumption),
with slices `u2ChunkSumBest … = ⟨…⟩` by `native_decide` and a top module that applies
`omega2_bounds_jobsBest`. `lake exe omega u2-estimate-best R t td [samples] [threads]` is
`u2-estimate` for it, counting the width of the data leaves as open text.

### U2 is universal

`Chaitin.U2.Universal` proves U2 universal, with only `propext`, `Classical.choice` and `Quot.sound`:

* `U2_turing_universal`: every partial computable `g : ℕ →. ℕ` has a U2 text `t` with
  `Uf (t.toBits ++ encIn n) = g n`, register `a` holding `outVal (g n)` at the `%`
  (`U2_turing_haltsWith`).
* `U2_ait_universal`: every partial computable `C` with a prefix-free domain has a U2 text `σ`
  with `Uf (σ.toBits ++ x) = C x` for all `x` (`U2_ait_haltsWith` with registers), so
  `K_invariance` gives `K Uf y ≤ K C y + 4·|σ|`.

The proof uses the machine-independent pieces of `Chaitin/Computability` and `Chaitin/Compile`: Mathlib's
`PartrecToTM2` machine (`Turing.PartrecToTM2` in `Mathlib.Computability.TuringMachine.ToPartrec`,
a `Turing.TM2` machine from `Mathlib.Computability.TuringMachine.StackTuringMachine`) is compiled to U2 (`Chaitin.U2.Universal.TM2C`, `stmt_sim`,
`eval_sim`, `diverges_sim`), and a read-on-demand loop over `!f` runs the compiled domain
search on the prefix read so far, reading one more bit until the search answers that the
prefix is in the domain, and then runs the compiled machine (`aitProg_spec`). Each TM2 stack
lives in a register as a base-128 numeral, top symbol lowest. A push is seven doublings `+R,R`
and an addition; a pop or a peek runs `divmod`, a loop that counts up to the value using only
equality tests, and then dispatches on the digit with a chain of `&t,L=D,s,t`. A jump loads its
target label into a scratch register first (`&t,L=t,t,t`). Code is placed at absolute labels
(`Layout`): a label counts instructions, so the length of a piece does not depend on the labels
it jumps to, and a program is laid out before its labels are known. A prologue `&a,0&b,0…`
names the registers in shortlex order, and `decode_render` proves that the parser reads the
printed program back.

### Ω_U2 is Martin-Löf random

`Chaitin.U2.omega_mlRandom : MLRandom Ω2bit`, where `Ω2bit` is the binary expansion of `Ω_U2`
read with floors. U2 is a `UniversalMachine` (`U2_universal`): `Uf_partrec`
(from `decode`, `step` and `run` being primitive recursive), `halts_prefixFree` and
`K_invariance`. Every `UniversalMachine` has halting probability below `1`
(`UniversalMachine.omega_lt_one`: if `Ω = 1`, the search behind Chaitin's bound, run on the
`(m + 1)`-bit words `1ᵐ0`, would output numbers of complexity at least `2^{m+1}`); for U2 this is
also `omega2_lt_one` directly, from `omega2_le_half` (no word starting with the bit `0` is a
program, so `Ω_U2 ≤ 1/2`). Tests are measured with `coverMeasure`, the weight of the minimal words of a
level; `coverMeasure_eq` proves it equals the measure, under Mathlib's product of fair coins
`Measure.infinitePi`, of the sequences with a prefix in that level. The general theorems then give `chaitin : ∃ c, ∀ n, n ≤ K Uf (encode (Ω2pre n)) + c`
(Chaitin 1975), `kraft_chaitin` (Chaitin 1975) and `mlRandom_of_K` (Schnorr's direction of the
Levin–Schnorr theorem: Levin 1973, Schnorr 1973, Chaitin 1975) for U2. All use only `propext`, `Classical.choice` and
`Quot.sound`.

## Next steps

* Ω_U2: with the data-mode bounds and the lower bound on open text (`u2-bounds-l`, and in the
  combined explorer), what is left is mostly the open text below an unfinished `=`, and
  completions through `=`: a lower bound that follows `=` with known register values would take
  more of it. The combined explorer's text threshold could also look at the width
  `pot − potL` instead of `pot`, to split where the gap is.
* Randomness: the converse direction of Levin–Schnorr, and Ω not dyadic as a corollary. The
  converse does not need the exact Kraft–Chaitin theorem: the test `V_k = {σ | K(encode σ) ≤ |σ| − k}` has measure
  at most `2^{-k}·Ω`, which needs only Kraft's inequality over shortest programs and a missing
  lemma `coverMeasure S ≤ ∑' w, if S w then weight w else 0`.

## References

* **Calude & Dinneen 2007.** C. S. Calude, M. J. Dinneen, *Exact Approximations of Omega
  Numbers*, International Journal of Bifurcation and Chaos 17(6) (2007), 1937–1954,
  [doi:10.1142/S0218127407018130](https://doi.org/10.1142/S0218127407018130). Earlier version:
  CDMTCS Research Report 293 (December 2006), <https://hdl.handle.net/2292/3800>
  ([PDF](https://researchspace.auckland.ac.nz/server/api/core/bitstreams/d346b274-85c6-4fdc-9f56-573ed3dee009/content)).
  The machine U2, Table 2 and the bits of `Ω_U2` compared against here.
* **Calude, Dinneen & Shu 2002.** C. S. Calude, M. J. Dinneen, C.-K. Shu, *Computing a Glimpse
  of Randomness*, Experimental Mathematics 11(3) (2002), 361–370,
  [doi:10.1080/10586458.2002.10504481](https://doi.org/10.1080/10586458.2002.10504481);
  [arXiv nlin/0112022](https://arxiv.org/abs/nlin/0112022). Also CDMTCS Research Report 167
  (December 2001), <https://hdl.handle.net/2292/3675>. The machine `U` (tag `archive/u-final`).
* **Shu 2003.** C.-K. Shu, *Computing exact approximations of a Chaitin omega number*, PhD
  thesis, University of Auckland, 2003, <https://hdl.handle.net/2292/38> (restricted access).
* **Chaitin 1975.** G. J. Chaitin, *A Theory of Program Size Formally Identical to Information
  Theory*, Journal of the ACM 22(3) (1975), 329–340,
  [doi:10.1145/321892.321894](https://doi.org/10.1145/321892.321894). Ω, prefix complexity,
  Chaitin's bound `K(Ω↾n) ≥ n − c`, and the Kraft–Chaitin theorem; it also states, credited to
  Schnorr, that random sequences are those with `K(x↾n) ≥ n − c`.
* **Martin-Löf 1966.** P. Martin-Löf, *The Definition of Random Sequences*, Information and
  Control 9(6) (1966), 602–619,
  [doi:10.1016/S0019-9958(66)80018-9](https://doi.org/10.1016/S0019-9958(66)80018-9).
  Martin-Löf tests and randomness.
* **Schnorr 1973.** C. P. Schnorr, *Process Complexity and Effective Random Tests*, Journal of
  Computer and System Sciences 7(4) (1973), 376–388,
  [doi:10.1016/S0022-0000(73)80030-3](https://doi.org/10.1016/S0022-0000(73)80030-3). The
  complexity characterization of Martin-Löf randomness, for process complexity.
* **Levin 1973.** L. A. Levin, *The concept of a random sequence*, Doklady Akademii Nauk SSSR
  212(3) (1973), 548–550, <https://www.mathnet.ru/eng/dan50462> (in Russian). The same
  characterization, found independently.
* **Kraft 1949.** L. G. Kraft, *A device for quantizing, grouping, and coding amplitude-modulated
  pulses*, M.S. thesis, Massachusetts Institute of Technology, Department of Electrical
  Engineering, 1949, <https://hdl.handle.net/1721.1/12390>. Kraft's inequality.
* **Brent 1980.** R. P. Brent, *An Improved Monte Carlo Factorization Algorithm*, BIT 20(2)
  (1980), 176–184, [doi:10.1007/BF01933190](https://doi.org/10.1007/BF01933190). The cycle
  detection in `brent` (`Chaitin/U2/Explore.lean`).
* **Mathlib.** The mathlib Community, *The Lean Mathematical Library*, Proceedings of the 9th ACM
  SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), 367–381,
  [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824);
  <https://github.com/leanprover-community/mathlib4> (here `v4.36.0`). The universality proofs
  build on `Turing.PartrecToTM2` (`Mathlib.Computability.TuringMachine.ToPartrec`) and
  `Turing.TM2` (`Mathlib.Computability.TuringMachine.StackTuringMachine`).
