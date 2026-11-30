# Chaitin's Ω in Lean

Lean 4 + Mathlib proofs about the halting probability `Ω_U2` of the register machine U2 of
Calude & Dinneen, *Exact Approximations of Omega Numbers* (IJBC 17(6), 2007; CDMTCS report 293;
see [References](#references)), who got 40 bits of it from all programs of up to 84 bits, without
a proof of non-halting.

* **Bounds on `Ω_U2` to precision 53.96**:
  `296347957225654340029/2^72 ≤ Ω_U2 ≤ 296347957225654609479/2^72`, from `omega u2-run 72`,
  the compiled run of a function whose output Lean proves to bound `Ω_U2`
  (`Ω_U2_bounds_jobs`; see [How results are trusted](#how-results-are-trusted)), with the
  open text bounded from below as well as from above.
  Precision is `-log2(hi - lo)`, the width of the interval in bits; it moves with every
  improvement, while the count of fixed leading bits jumps. The interval that `omega u2-run 72`
  prints fixes the first 53 bits (50 significant):
  `0.00010000000100001010011101110000111110100101101111001`. They agree with all 40 bits the
  paper claims.
* **Certificates** (Lean theorems) in the tree go to depth 56: `Ω_U2_bounds_56`, precision
  44.85, fixes 44 bits (41 significant), and `Ω_U2_pre_44` states them as a theorem about the
  first bits of `Ω_U2`; `Ω_U2_pre_40` states that the first 40 are the 40 the paper claims. The kernel-checked ones (no `native_decide`) go to depth 44 and fix
  29 bits (`Ω_U2_bounds_plain_44_dead`). The deeper chunked certificates `omega2_bounds_B72T72D0`
  (depth 72, precision 50.74, 49 fixed bits) and `omega2_bounds_D72K4` (49.36, 48 fixed bits)
  are at the tag `archive/explorers-v1` (named `omega2_…` there, as all `Ω_U2_…` theorems were).
* **U2 is universal**, both as a Turing machine (`Universal.turing_universal`) and as a
  prefix-free machine (`Universal.ait_universal`, with `Universal.K_invariance`), so `Ω_U2` is a
  Chaitin Ω.
* **`Ω_U2` is Martin-Löf random** (`Chaitin.U2.mlRandom_binBit_Ω_U2`; Martin-Löf 1966), with
  Chaitin's bound `K(Ω↾n) ≥ n − c` (`exists_le_K_binPrefix_Ω_U2_add`; Chaitin 1975) on the way, and so
  irrational (`Ω_U2_irrational`).

To audit the statements, read `Challenge.lean` and the modules in `Challenge/`, which import
Mathlib and nothing of the project: they define what the statements use from scratch and state
each headline theorem with `sorry`, and `lake comparator` checks that the project proves exactly
these statements (see [How results are trusted](#how-results-are-trusted)). The end of
`Challenge.lean` restates some of them with the definitions unfolded, and `Statements.lean`, the
module checked against it, pins the axioms of each theorem.

The approach follows the BB(5)/BB(6) proofs: executable deciders with soundness proofs, run by
`decide`/`native_decide` or as proved programs, with hand proofs for programs the deciders can't
settle. None has been needed: the explorer bounds every finished program it reaches, if need be
at full weight. The earlier machine
`U` (Calude, Dinneen & Shu 2002) lives at the tag `archive/u-final`.

## How results are trusted

Lean proves, for every depth and setting, that the bounds functions (`u2Bounds`,
`u2JobsFrom`, …) return a lower and an upper bound on `Ω_U2`. A result is either:

* a **certificate**, a Lean theorem `lo/2^r ≤ Ω_U2 ≤ hi/2^r` whose computation `native_decide`
  checks (or the kernel, for the plain certificates), or, for a chunked certificate (generated
  on demand by `omega u2-chunks-best`; the one in the tree is `ChaitinTest.Chunks.B32T32D0`),
  the `u2_slice%` command computes, or
* a **proved-program run**, the compiled `omega` binary evaluating the same proved function and
  printing its result (`omega u2-run R`), with the theorem it relies on named in the output.

Both trust the Lean compiler and runtime. In U2's computational core (`ChaitinCore`),
`ChaitinFileTest/Core.lean` checks that no declaration is `partial`, `opaque` or `unsafe` or has
`implemented_by` or `extern`, and that every core module calling the dead check imports the
proved `@[csimp]` lemmas that replace it with faster code.

A run computes, for each slice of jobs, `u2SliceValue` (`Chaitin/U2/ParRun.lean`, in the
library): its jobs heaviest first by their upper charge (`runOrder`), evaluated in parallel by
`parMap` and summed with `List.sum`; the order changes no sum (`Tally.sum_perm`), and
`u2SliceValue_eq` proves its weights equal to the slice's `u2ChunkSum`. The slices cut the jobs in
order (`Tiles`), so their sum is `u2JobsFrom … 0` (`u2JobsFrom_tiles`); `u2RunValue_eq` proves the
same of all the jobs at once. Each task values its own copy of its job (`freshJob`, equal to the
job by `freshJob_of_mem`), so that no value is shared between threads. The call a run prints
names `u2Thresh` and `u2ChunkSplits` of `Chaitin.U2`, so it elaborates as printed
(`ChaitinTest/U2/Cli.lean` proves the one of `u2-run 40`), and the output gives the Lean
version. `lake comparator` checks the statements of `u2RunValue_eq`, `u2SliceValue_eq` and
`u2JobsFrom_tiles`.

A slice of a chunked certificate is computed once, while its module is built, by
`u2_slice%`, which states the slice's value with an auxiliary axiom of exactly that statement,
as `native_decide` does, and trusts what `native_decide` trusts plus the conversion of the value
to a term; `u2_total%` adds the slices up in the kernel, adding no axiom. The module docstring
of `Chaitin/U2/SliceCmd.lean` gives the details. Both commands are in the library `ChaitinCert`,
outside `Chaitin`.

The theorems can be rechecked by the toolchain's independent kernel `nanoda_bin`:
`lake env leanexport <module> -- <theorem> > t.ndjson` exports a theorem with everything it
depends on, Mathlib included, and `nanoda_bin c.json` checks it, where `c.json` gives
`"export_file_path": "t.ndjson"`, `"nat_extension": true` and `"permitted_axioms"`:
`propext`, `Classical.choice`, `Quot.sound` and a certificate's own `native_decide` and
`u2_slice%` axioms, which it accepts without evaluating them. An axiom named like a `u2_slice%`
one could be written by hand, so `#u2_recheck <theorem>` (in `ChaitinCert`) evaluates again the
slice of each `…._native.u2_slice.ax_<k>` axiom the theorem depends on and fails unless the
axiom states exactly what `u2_slice%` would state. It also compiles and evaluates again the term
`e` of each `…._native.native_decide.ax_<k>` axiom, and fails unless the axiom states `e = true`
of a closed `e` that evaluates to `true`; it lists the other axioms, which it does not check
(`ChaitinTest/U2/Recheck.lean` runs it on `ChaitinTest.Chunks.B32T32D0`, `Ω_U2_bounds_28` and
`paper_partial_sums`).

**The statements, checked from outside the project.** A statement elaborated inside the
project could be changed by a notation, macro, elaborator or instance of the project.
`Challenge.lean` is not: it and `Challenge/` import Mathlib and nothing of the project
(`Challenge/Core.lean`, the machine, imports nothing at all, as `ChaitinCore` imports no
Mathlib). They copy the definitions the headline statements use, under the project's names: the
machine (`Chaitin/U2/Syntax.lean` and `Machine.lean`), `weight`, `tailOf`, `Halts`, `Ω_U2`,
`binBit`, `binPrefix`, `numeral`, `Uf`, `K`, `haltingProb`, `MLTest`, `coverMeasure`, `cantor`,
`encIn`, `Text.toBits`, …; then they state the headline theorems with `sorry`: the bounds
(`Ω_U2_bounds_56`, `Ω_U2_bounds_plain_20`, the soundness theorems `Ω_U2_bounds` and
`Ω_U2_bounds_jobs`, `u2RunValue_eq`, `u2SliceValue_eq`, `u2JobsFrom_tiles`), the prefixes
`Ω_U2_pre_44`, `Ω_U2_pre_40` and
`Ω_U2_pre_20`, Table 2 and the counts of `countU2`, Table 2 and the partial sums of §6 up to 61
bits (`halts_counts_61`, `paper_partial_sums`, against the paper's data copied from
`Chaitin/U2/Paper.lean`), `halts_prefixFree` and `Ω_U2_le_half`, universality
(`turing_universal_iff`, `ait_universal_iff`, `acceptable`, `K_invariance`, `Uf_isOptimal`),
randomness (`exists_le_K_binPrefix_Ω_U2_add`, `mlRandom_binBit_Ω_U2`,
`mlRandom_binBit_Ω_U2_cantor`, `mlRandom_iff_K`), irrationality, the machine-independent theorems
for any optimal machine (`IsOptimal.haltingProb_lt_one`, `IsOptimal.exists_le_K_binPrefix_add`,
`IsOptimal.mlRandom_iff_K`, `IsOptimal.haltingProb_mlRandom`) and Kraft–Chaitin
(`exists_kraftChaitin_machine`, `_re`, `_computable`); `comparator.json` lists them. Lean's comparator then checks the project against them:

```
lake comparator                           # on Linux, sandboxed by bubblewrap
lake comparator --inadvisably-no-sandbox  # elsewhere, trusting the project's build
lake build ComparatorTest                 # the same check, then the cases it must reject
```

It exports the two environments with `leanexport` and checks, without loading the project's
`.olean`s into its own process, that each theorem of `comparator.json` has in `Statements` (the
module that imports the project's proofs, `Statements.lean`) the statement it has in
`Challenge`, as a term; that every constant the statements use, recursively,
is the same declaration (name, universe parameters, type and value) in both, down to Mathlib and
Lean's core; that the proofs use only the axioms `propext`, `Classical.choice`, `Quot.sound` and
the `native_decide` axioms of `Ω_U2_bounds_56` and `countU2_61`, whose statements `Challenge.lean`
gives, `decide (u2Bounds 1000 56 0 0 = (…, …)) = true` and `decide (… countU2 61 10000 …) = true`;
and that the kernel accepts the project's
export. A forged axiom, of that name but another statement or of another name, is rejected;
`#u2_recheck` evaluates the permitted ones again. `lake build ComparatorTest`
(`ComparatorTest.lean`) runs the comparator on exports of `Challenge` and `Statements`, then on
the cases of `ComparatorCases/`: a bound off by one, an `Ω_U2` summed over other words, a forged
axiom and an axiom not permitted, each of which it must reject. `Statements.lean`, in the
default build, runs `#print axioms` on each theorem that `comparator.json` lists, read from the
file, and pins the output.

What this does not check: that the challenge's definitions mean what they should (they are
the project's, and must be read: the machine against Calude and Dinneen's description, the rest
against the textbook notions); the functions that the bounds and counts are computed with
(`u2Bounds`, `u2JobsFrom`, `u2RunValue`, `u2Jobs`, `u2ChunkSum`, `u2SliceValue`, `countU2`,
`aDead`), which are holes of the challenge,
checked by type only, so that the theorems about them hold whatever they compute, while
`Ω_U2_bounds_56` and the prefixes do not mention them; the theorem that `Uf` uses,
`HaltsWith.unique`, checked by statement only; the evaluations behind the `native_decide` axioms,
which only `#u2_recheck` redoes; Mathlib and Lean themselves; and, without the sandbox, that
building the project did not tamper with the exports. Theorems outside `comparator.json`, such as
the chunked certificates, are not covered.

**Terms.** *Depth `r`*: every program text of up to `r` bits is explored. *Precision*:
`-log2(hi - lo)` of the bounds. *Fixed bits*: the leading bits that `lo` and `hi` share;
Ω_U2 starts with 3 zeros (`%` has 4 bits), so the *significant* bits are the fixed bits after
them, 3 fewer. `ChaitinFileTest/Readme.lean` checks the certificate rows of the tables below
against the theorems.

## Building

The toolchain (Lean 4.36, from `lean-toolchain`) comes from elan; if `~/.elan/bin` is not on
`PATH`, run `export PATH=$HOME/.elan/bin:$PATH` first. Before the first build, fetch Mathlib's
compiled files with `lake exe cache get`, or `lake build` compiles all of Mathlib.

The Lean libraries and executable (see `lakefile.toml`); `lake build` builds the first five:

* `Chaitin` (root `Chaitin.lean`): U2, `Chaitin/Computability` and `Chaitin/Compile`. Its
  sub-library `ChaitinCore` is U2's Mathlib-free computational core, compiled to native code.
* `ChaitinCert`: the commands of the chunked certificates (`u2_slice%`, an `unsafe` elaborator,
  and `u2_total%`) and the generator of their text.
* `Certificates` (root `Certificates.lean`): the certificates in `Certificates/`.
* `Statements`: `Statements.lean`, the solution of `lake comparator`: the proofs of the theorems
  of `comparator.json`, with their axioms pinned; rebuilt whenever `comparator.json` changes.
* `omega`: the executable (`Main.lean`). `lake exe omega help` lists the commands with their
  arguments and defaults.
* `ChaitinTest`: the tests in `ChaitinTest/`, built by `lake test`, which also builds the next
  two.
* `ChaitinCoreTests`: `ChaitinFileTest/Core.lean`, the checks of the core, rerun whenever
  `lakefile.toml` changes.
* `ChaitinReadme`: `ChaitinFileTest/Readme.lean`, rerun whenever `README.md` changes.
* `Challenge`: `Challenge.lean` and `Challenge/`, the headline statements over Mathlib alone, for
  `lake comparator`; not in the default build, as its proofs are `sorry`.
* `ComparatorTest`: `ComparatorTest.lean`, which runs the comparator on the challenge and on the
  cases of the library `ComparatorCases` (`ComparatorCases/`), which it must reject; not in the
  default build: `lake build ComparatorTest`.
* `ChaitinDeep`: the slow kernel-checked certificates at depth 44 in `Certificates/Deep/`, not
  in the default build.
* `ChaitinChunks`: the chunked certificates that `omega u2-chunks-best` generates on demand in
  `Certificates/Chunks/` (ignored by git; the one in the tree is the test
  `ChaitinTest.Chunks.B32T32D0`), not in the default build:
  `lake build Certificates.Chunks.B<R>T<t>D<td>.Total`.

`lake lint` runs Batteries' environment linters (`runLinter`) on the library and the `omega`
commands.

Quick commands, at small depths:

```
lake exe cache get                  # Mathlib's compiled files, once
lake build                          # the libraries, the certificates and omega
lake test                           # the tests
lake lint                           # Batteries' linters
lake build ComparatorTest           # the statements against Challenge.lean, by lake comparator
lake exe omega u2-table 40          # halting counts of U2 per length, next to the paper's Table 2
lake exe omega u2-best 40           # the combined explorer: every bound at once, depth ≤ 40
lake exe omega u2-run 40            # the proved bounds function at depth 40, jobs in parallel
lake exe omega u2-headroom 40 16    # how much of the open text charge is real mass (untrusted)
lake exe omega u2-estimate-best 72  # estimated cost and gap at depth 72 (untrusted)
lake exe omega u2-compare 76 default nolow  # one optimization against the default, sampled
```

Deep commands; estimate them with `u2-estimate-best R t td` first:

```
lake exe omega u2-run 72                # the headline bounds
lake exe omega u2-best 68               # the combined explorer at depth 68
lake exe omega u2-chunks-best 72 72 0 . # a chunked certificate, then
                                        #   lake build Certificates.Chunks.B72T72D0.Total
lake exe omega u2-table 61              # the exact counts up to the paper's 61 bits
lake build ChaitinDeep                  # the kernel-checked certificates at depth 44
```

## Layout

`Chaitin.lean` imports the library; each module's docstring describes it. The library is in
`Chaitin/`, and the rest is outside it, as in Mathlib (`Mathlib/`, `MathlibTest/`, `Archive/`):

* `Chaitin/Computability/`: the theory that does not depend on the machine: Kraft's inequality,
  prefix complexity, optimal machines, Martin-Löf tests and randomness.
* `Chaitin/Compile/`: the machine-independent compiler pieces: TM2 stacks as numbers and the
  layout of Mathlib's `PartrecToTM2` machine.
* `Chaitin/U2/`: the machine U2, its halting counts, `Ω_U2`, the explorers that bound it with
  their soundness proofs, and the `omega` commands (`Cli`, `Compare`).
* `Chaitin/U2/Universal/`: universality of U2.
* `Chaitin/U2/Random/`: randomness of `Ω_U2`.
* `Chaitin/Cli.lean`: the argument parser, number formatting and a worker pool with a deadline.
* `Certificates/`: the certificates (`KernelExamples`, `Examples`, `BestExamples`), in
  `Certificates/Deep/` those of `ChaitinDeep`, and in `Certificates/Chunks/` the chunked ones that
  `omega u2-chunks-best` writes (`ChaitinChunks`).
* `Statements.lean`: the solution of `lake comparator`, with the axioms of its theorems pinned.
* `Challenge.lean`, `Challenge/`, `comparator.json`: the headline statements over Mathlib alone,
  and the configuration of `lake comparator`; `ComparatorTest.lean` and `ComparatorCases/`: its
  tests.
* `ChaitinTest/`: the tests, with their helpers in `ChaitinTest/Helpers.lean` and the small
  chunked certificate in `ChaitinTest/Chunks/`.
* `ChaitinFileTest/`: the tests that read `lakefile.toml` and `README.md`, each a library of its
  own.
* `Main.lean`: the `omega` executable.

## The machine U2

U2 (Calude & Dinneen 2007) has 16 symbols of 4 bits (`a`–`h + , = & ! % 0 1`), the
instructions `=R1,X,R3` (jump to the label held in `R3` if `R1 = X`), `&R1,X`, `+R1,X`, `!R1`
(read one raw bit) and `%`, and words of `4·|text| + |data|` bits. The paper leaves some points
open; the decisions taken here, each with its evidence from Table 2, are listed in the docstring
of `Chaitin/U2/Syntax.lean`. In short: registers start at 0 and may be read before they are
written, new register names come in shortlex order (`a, …, h, aa, …`), `R3` is a register, a
jump to the label of `%` halts and a larger label is an illegal branch, constants have no
leading zeros, and the data must be read exactly.

`lake exe omega u2-table N` prints the halting counts per length next to Table 2 and the
partial sums `Ω^k_{U2}`. It is a proved-program run of `countU2`: `countU2_halts`
(`Chaitin/U2/CountCorrect.lean`) proves that when it reports no undecided run, its count for each
length `L ≤ N` is `{w : Word | w.length = L ∧ Halts w}.ncard`, and `countU2_exactBelow` proves
the count of every length below the first one with an undecided run, which `u2-table` prints.
`countU2`
never calls a run non-halting because of a step cutoff: between reads a run ends at `%`, an
illegal branch, a read, or an exact repeat (Brent's cycle detection, `runSeg_ok`), and a run
still going after the fuel must be proved dead by the abstract check `aDead` (exact-or-lower-bound
register values plus exact differences between registers; `aDead_sound`, in
`Chaitin/U2/RelDeadSound.lean`), or it is reported as undecided. `bruteU2`, which runs every
parsed word with `run` (extending the data only where the run reaches its end), gives the same
counts up to 44 bits (in the tests). The counts are also theorems about `Halts`: up to 61 bits
by `countU2_halts` (`halts_counts_61` in `Certificates/Paper.lean`), and up to 32 bits also by
`haltsAt fuel L` (`Chaitin/U2/HaltsAt.lean`), which lists the halting words of exactly `L` bits
and is proved exact (`haltsAt_iff`), so the kernel checks that the number of halting words of
each length up to 32 is Table 2's (`halts_table2_counts` in `Examples`), and that the halting
words of 20, 24 and 28 bits are exactly the ones listed (`halts_table2_20`, `_24`, `_28`).

* **Every count from 1 to 61 bits equals Table 2**, and every length is exact (no undecided
  run): `omega u2-table 61`, by `countU2_halts`, and as a theorem about `Halts`
  (`halts_counts_61` in `Certificates/Paper.lean`, against Table 2 as `u2Paper` in
  `Chaitin/U2/Paper.lean`).
* **The partial sums `Ω^k_{U2}` agree with every line printed in §6** (`k` = 0 to 61): each
  line, read as a binary fraction of `k` digits, equals the sum of `2^{-|w|}` over the halting
  words of at most `k` bits (`paper_partial_sums` in `Certificates/Paper.lean`, by
  `countU2_halts`, on the same `native_decide` evaluation of `countU2 61 10000`).
* **No halting word of up to 75 bits executes `=` more than 39 times**, so the paper's cutoff
  of 1000 branches lost nothing in this range: `omega u2-table 75`, by `countU2_maxEqs`, which
  proves that `maxEqs` is the most executions of `=` (`eqsRun`) in a halting run (`HaltEqs`).
  The most is `!a=a,b,a%` with data `0…01`, which executes `=` 39 times (`haltEqs_75` in
  `ChaitinTest/U2/Count.lean`).
* **Every count up to 75 bits is exact** (`omega u2-table 75`, by `countU2_halts`). From 62
  bits the paper gives lower bounds. Ours are the paper's plus 9 at each of 62–67 bits, and
  larger from 68 bits:

  | bits | exact | Table 2 (lower bound) |
  |---|---|---|
  | 62 | 153260 | 153251 |
  | 63 | 663552 | 663543 |
  | 64 | 263041 | 263032 |
  | 65 | 832881 | 832872 |
  | 66 | 441586 | 441577 |
  | 67 | 819176 | 819167 |
  | 68 | 1012067 | 805542 |
  | 69 | 1376864 | 1235011 |
  | 70 | 5930765 | 5463760 |
  | 71 | 2600862 | 2229745 |
  | 72 | 11538156 | 10462631 |
  | 73 | 7063669 | 6092344 |
  | 74 | 15704835 | 12432992 |
  | 75 | 9097745 | 4798158 |

## Results

### Certified bounds on Ω_U2

`Ω_U2 = ∑_{w halts} 2^{-|w|}` (`Chaitin/U2/Omega.lean`). The domain of U2 is prefix-free
(`halts_prefixFree`), so `Ω_U2 ≤ 1/2` (`Ω_U2_le_half`) and the generic `tailOf` facts of
`Chaitin/Computability/Kraft.lean` apply.

**The plain explorer** (`Chaitin/U2/Explore.lean`, sound by `Ω_U2_bounds_plain` in
`Chaitin/U2/Bounds.lean`) walks the text symbol by symbol and the data bit by bit, and runs each
data prefix from the start for at most `fuel` steps. A run that halts, ends in `fatal` (illegal
branch, unread data) or repeats a configuration exactly settles its prefix, and so does a text
the parser rejects. Every other prefix adds its full weight to the upper bound: text with fewer
than 4 bits left, complete programs that still read after `r` bits, and runs still going after
`fuel` steps. With `u2BoundsPlainDead` (sound by `Ω_U2_bounds_plain_dead`), a run that reads
past its data or is still going may also be proved dead: `deadFrom` (`Chaitin/U2/Dead.lean`,
sound by `deadFrom_sound`) is an abstract interpretation (each register `exact n` or `≥ n`,
capped at 64) that finds a closed set of abstract configurations without `%`; the combined
explorer below tries again at cap 8 where that fails, which closes some reading loops whose
search runs out of budget at 64, and where that fails too runs `countU2`'s relational check
`aDead`, which also keeps exact differences between registers (`u2Dead`, sound by
`u2Dead_sound` from `deadFrom_sound` and `aDead_sound`). The kernel can
evaluate both, so their certificates are checked by `decide +kernel`; the potential's table
below is too slow for the kernel, so the certificates that use it rely on `native_decide`.
Compiled code runs a hash-set version of the dead check, connected by the `@[csimp]` lemmas
`closedFrom_eq_fast` and `deadFrom_eq_fast` (`Chaitin/U2/DeadFast.lean`). Both versions are the
worklist search of `Chaitin/U2/ClosedSearch.lean`, generic over the type of abstract configurations.

The plain certificates are `Ω_U2_bounds_plain_20`, `_28`, `_36` and
`Ω_U2_bounds_plain_28_dead` in `KernelExamples`, and `Ω_U2_bounds_plain_44` and
`Ω_U2_bounds_plain_44_dead` in `ChaitinDeep`, all checked by the kernel; the ones at depths 56
to 68 were checked by `native_decide` and are at the tag `archive/deep-56-68`. The check
"dead" is `deadFrom`; the gap is in units of `2^{-r}`. The rows at depths 56 to 68 are the
theorems of `Chaitin/Deep/U2Omega56.lean` to `U2Omega68.lean` at `archive/deep-56-68`:

| depth | check | lower bound | upper bound | gap | precision | fixed bits |
|---|---|---|---|---|---|---|
| 20 | none | `65800/2^20` | `65858/2^20` | 58 | 14.14 | 13 |
| 28 | none | `16845386/2^28` | `16845813/2^28` | 427 | 19.26 | 19 |
| 36 | none | `4312430100/2^36` | `4312433510/2^36` | 3410 | 24.26 | 20 |
| 44 | none | `1103982166984/2^44` | `1103982199914/2^44` | 32930 | 28.99 | 28 |
| 28 | dead | `16845386/2^28` | `16845813/2^28` | 427 | 19.26 | 19 |
| 44 | dead | `1103982166984/2^44` | `1103982197781/2^44` | 30797 | 29.09 | 29 |
| 56 | dead | `4521910968356973/2^56` | `4521910969422345/2^56` | 1065372 | 35.98 | 31 |
| 60 | dead | `72350575494225995/2^60` | `72350575497274291/2^60` | 3048296 | 38.46 | 37 |
| 64 | dead | `1157609207911756409/2^64` | `1157609207923700372/2^64` | 11943963 | 40.49 | 39 |
| 68 | dead | `18521747326599182355/2^68` | `18521747326633518565/2^68` | 34336210 | 42.97 | 42 |

**The combined explorer** (`exploreText` in `Chaitin/U2/Best.lean`, sound by `Ω_U2_bounds` in
`Chaitin/U2/BestSound.lean`) adds four bounds to the plain one. Each module's docstring explains
its bound:

* *A potential on open text* (`Chaitin/U2/Potential.lean`, `tailOf_le_pot`): a table with one
  entry per parser key, checked to be a super-solution, bounds the mass below each open text
  prefix from above. A `#guard` in `Potential.lean` checks that there are 1413 keys.
* *A dead check on unfinished text* (`Chaitin/U2/TextDead.lean`, `textDead_sound`): if the
  finished instructions of a text prefix, run abstractly from the start, never leave the
  finished code, no completion halts. `textCheck` runs it (cap 8, budget 2000) only where an
  instruction was just finished, after two concrete runs on all-zero and all-one data
  (`textEscapes`): if either leaves the finished code, the abstract search would fail too. The
  check removes text without changing the lower bound: the complete programs below dead text are
  already settled by `deadFrom`.
* *Data-mode bounds* (`Chaitin/U2/DataBound.lean`, `dataBound_sound`): a complete program still
  reading at the cutoff is charged an interval on its halting mass over fair-coin input, from a
  graph of abstract configurations with Bellman iterations from below and a checked
  super-solution from above, built once per program (`chargerTable`). `deadFrom` is the case
  `hi = 0`. Runs resume where they read past their data (`exploreData`, with Brent's cycle
  detection in `brentS`; Brent 1980) instead of restarting.
* *A lower bound on open text* (`Chaitin/U2/LowPot.lean`, `tailOf_ge_potLo`): completing a text
  with straight-line code (no `=`) and `%` halts with at least the mass of the program that ends
  the text right there (`hmass_straight`), so the open text is charged from below too (`potLo`).
  What it misses is the text inside an unfinished `=` and the completions through `=`.

The children of a text node that finish the same instruction share one text check, one `qOf`
and the data table of `%` (`exploreTextS`), which gives the same tally as computing them per
child (`exploreTextS_eq`).

`Ω_U2_bounds_with` gives bounds for any `Kit`: explorer `Parts` (a dead check, text check, leaf
charger, upper and lower potential, and which open text to expand) with their soundness; `Ω_U2_bounds` is the default `u2Bounds fuel R E Ed`, and `Ω_U2_bounds_jobs` the
same for its job values `u2JobVal` over any frontier of the text tree. The thresholds stop text
whose charges differ by less than `2^{-t}` (the width `pot − potL`, `Expand.width`) and data
whose charges differ by less than `2^{-td}` (`E = u2Thresh R t`,
`Ed = u2Thresh R td`; `omega u2-best R [t] [td] [fuel]`). The defaults are `t = R` and
`td = 0`.

With both thresholds `0` the combined explorer walks every word of at most `R` bits with every
bound. Its certificates, in `Examples` (and `Ω_U2_bounds_36` in `BestExamples`, which also
has `Ω_U2_bounds_44_thresh` and `Ω_U2_bounds_48_jobs`), checked by `native_decide`:

| depth | certificate | lower bound | upper bound | gap | precision | fixed bits |
|---|---|---|---|---|---|---|
| 28 | `Ω_U2_bounds_28` | `16845430/2^28` | `16845432/2^28` | 2 | 27.00 | 24 |
| 36 | `Ω_U2_bounds_36` | `4312430349/2^36` | `4312430353/2^36` | 4 | 34.00 | 31 |
| 44 | `Ω_U2_bounds_44` | `1103982169995/2^44` | `1103982170030/2^44` | 35 | 38.87 | 38 |
| 48 | `Ω_U2_bounds_48` | `17663714720222/2^48` | `17663714720434/2^48` | 212 | 40.27 | 38 |
| 52 | `Ω_U2_bounds_52` | `282619435525325/2^52` | `282619435525667/2^52` | 342 | 43.58 | 42 |
| 56 | `Ω_U2_bounds_56` | `4521910968407822/2^56` | `4521910968410092/2^56` | 2270 | 44.85 | 44 |

**Fixed bits.** `binPrefix_Ω_U2_of_bounds` (`Chaitin/U2/Digits.lean`) turns bounds whose first `k` bits
agree into a theorem about `binPrefix Ω_U2 k`, the first `k` bits of Ω_U2. `Examples` applies it to the
kernel-checked `Ω_U2_bounds_plain_36`, giving `Ω_U2_pre_20`, `00010000000100001010`, and to
`Ω_U2_bounds_56`, giving `Ω_U2_pre_44`, `00010000000100001010011101110000111110100101`. The paper
claims 40 exact bits, `0001000000010000101001110111000011111010` (§6, from its upper bound at
85 bits and lower bound at 84, without a proof of non-halting); `Ω_U2_pre_40` proves that
the first 40 bits of `Ω_U2` are exactly these, and the 53 bits fixed by the interval that
`omega u2-run 72` prints begin with them too. The lower bound of the plain certificate at depth 56
(at the tag `archive/deep-56-68`) equals the paper's `Ω^56_{U2}` digit for digit.

**What the lower bound on open text is worth.** The precision columns are those of the explorer
with the data-mode bounds but neither the text check nor the lower bound (`u2-bounds-b R … 0`,
at the tag `archive/explorers-v1`), of `u2-best R R 0` without the lower bound (`potL = 0`, also
at that tag) and with it (`u2Bounds`, run as `omega u2-run R`; the same table is in the README
at that tag; the "with" column is `omega u2-run R` with the current code):

| `R` | precision: data-mode only → without → with | gap without, with | fixed bits |
|---|---|---|---|
| 60 | 44.69 → 44.85 → 48.10 | 36330, 3828 / 2^60 | 44, 45 |
| 64 | 45.98 → 46.24 → 49.50 | 222143, 23097 / 2^64 | 46, 49 |
| 68 | 49.17 → 49.37 → 52.59 | 405623, 43472 / 2^68 | 48, 52 |
| 72 | 50.43 → 50.74 → 53.96 | 2519995, 269450 / 2^72 | 49, 53 |

The "without" column is from older code than the "with" column, so their difference is not the
lower bound's effect alone. Depth 72 without it was the chunked certificate
`omega2_bounds_B72T72D0` (at the tag `archive/explorers-v1`).

### Proved-program runs, chunked certificates and diagnostics

**Proved-program runs.** `omega u2-run R [t] [td] [fuel] [slices] [--cache DIR]` evaluates
`u2JobsFrom fuel E Ed R splits 0` in the compiled binary, with the jobs in parallel, and prints
its bounds and the call that `Ω_U2_bounds_jobs` covers. It uses the frontier and the slices of
`u2-chunks-best R t td` with `slices` (`u2ChunkSplits`, `Chaitin/U2/Run.lean`). Any frontier
gives the same bounds: a child on which the text check holds gives no job (`frontier`), as the
explorer drops it; `ChaitinTest/U2/Cli.lean` checks that at depth 40 the jobs give exactly the
bounds of `u2-best 40`. At depth 72 it gives the headline bounds, precision 53.96.

The run keeps each finished slice's tally in a cache, `DIR` (default `.lake/omega-cache`;
`--cache none` turns it off), one file per slice under a key line with the fuel, the thresholds,
the depth, a hash of the frontier and the slice's range, in a subdirectory per build of `omega`
(the Lean version and a hash of the executable, which links in all the code, so a code change
starts an empty cache). An interrupted run resumes: a rerun computes only the missing slices. A
value read from the cache is untrusted, so a run that used one says how many, and that its bounds
are those of the theorem only if the cached values are right; a run that computed every slice
prints the theorem's call as above. `ChaitinTest/U2/Cli.lean` checks that runs with a full and
with a partial cache give the same tally.

**Chunked certificates.** `omega u2-chunks-best R t td root [slices] [fuel] [module]` writes the
certificate `<module>.B<R>T<t>D<td>` (`module` is `Certificates.Chunks` by default) as modules
under `root`, without computing anything: a jobs module with the settings and the frontier, one
slice module per range of jobs whose `u2_slice%` computes its value when it is built, and a root module `<module>.B<R>T<t>D<td>.Total`
whose `u2_total%` adds them up into bounds by `Ω_U2_bounds_jobs` (`Chaitin/U2/ChunkGen.lean`,
`Chaitin/U2/SliceCmd.lean`, `Chaitin/U2/TotalCmd.lean`, the library `ChaitinCert`). The
jobs are cut into `slices` slices of similar predicted cost (with `slices = 0`, the default, it
picks the number). A `#guard_msgs` check on `#print axioms` requires exactly the standard axioms,
the `native_decide` axiom of the number of jobs and one `u2_slice%` axiom per slice. `lake build`
builds the slices in parallel and keeps each finished one in its `.olean`, so an interrupted
build computes only the missing slices, and running the generator again with the same arguments
rewrites no unchanged file. `ChaitinTest.Chunks.B32T32D0` (written by
`omega u2-chunks-best 32 32 0 . 3 1000 ChaitinTest.Chunks` from the repository root) is built by
`lake test`, and `ChaitinTest/U2/Cli.lean` checks that its files are what `ChunkGen`'s templates write and that its bounds are those
of `omega u2-run 32`. With `slices = 0`, `u2-chunks-best` and `u2-run` keep the slice count they
pick in the cache, so both cut the jobs the same way; when the cache holds every slice of the
certificate, `u2-chunks-best` prints the bounds that its build will give (untrusted).

The two give the same numbers by different routes: a chunked certificate is a theorem in the Lean
environment, which other proofs can import and build on (a prefix theorem, say); a run is the
compiled binary evaluating the same proved function, a result that names its theorem but adds
nothing to the environment.

**Diagnostic commands.** These are untrusted: they sample or instrument the explorer, prove
nothing, and their output is not a result.

* `omega u2-estimate-best R [t] [td] [samples] [threads] [fuel]` estimates what
  `u2-chunks-best R t td` would cost and give, from a stratified random sample of its jobs.
* `omega u2-compare R A B [samples] [seed] [budget] [full] [threads]` compares two
  configurations of the job value on paired samples, to judge an optimization at a depth too
  deep to run (`Chaitin/U2/Compare.lean`; a new variant is one line in its `variants`).
* `omega u2-headroom r extra [top]` and `omega u2-hfrac L extra` measure how much of the charge
  on open text, and of the mass of complete texts, is real halting mass.
* `omega u2-study R …` counts the events of the job value on the jobs of `runSplits R target`
  and splits the gap and the work by kind (`Chaitin/U2/Study.lean`).
* `omega u2-gap R [t] [td] [top] [file] [--slices k] [--cache DIR]` lists the leaves of the jobs
  of `u2-run R t td` (the same frontier, from the same plan) whose charges differ, the ones that
  make up the gap: the widest, by kind, by bits left, by text prefix and by program, and with
  `file` all of them as TSV; it checks that their tally is the run's and that their widths add up
  to the gap (`Chaitin/U2/Gap.lean`).
* `omega u2-study-time R [cfg] [every] [seed] [target]` times the jobs of `runSplits R target`
  under `u2JobVal` (`cfg = jobval`, the default) or a `u2-compare` configuration, and their
  schedules on 16 threads.
* `omega u2-study-data R [top] [target]` lists the complete programs of the jobs of
  `runSplits R target` by the width of their data charges, with the totals by text length.

### U2 is universal

`Chaitin.U2.Universal` proves U2 universal, with only `propext`, `Classical.choice` and
`Quot.sound`:

* `turing_universal`: every partial computable `g : ℕ →. ℕ` has a U2 text `t` with
  `evalNat t = g`, that is `Uf (t.toBits ++ encIn n) = g n`, register `a` holding `g n` at the
  `%` (`turing_haltsWith`).
* `ait_universal`: every partial computable `C` with a prefix-free domain has a U2 text `σ`
  with `Uf (σ.toBits ++ x) = C x` for all `x` (`ait_haltsWith` with registers), so
  `K_invariance` gives `K Uf y ≤ K C y + 4·|σ|`.
* With the converses (U2 is partial computable and its domain is prefix-free), both are
  characterizations, like Mathlib's `Nat.Partrec.Code.exists_code`:
  `turing_universal_iff : Partrec g ↔ ∃ t, evalNat t = g` and
  `ait_universal_iff : (Partrec C ∧ IsPrefixFree {x | (C x).Dom}) ↔
  ∃ σ, ∀ x, Uf (σ.toBits ++ x) = C x`.
* `acceptable`: U2 texts are an acceptable numbering (Rogers), with primitive recursive
  translations both ways to Mathlib's `Nat.Partrec.Code`. The compiler is
  `c ↦ σ ++ numText (encode c)` for one fixed text `σ`, a universal prefix-free machine that
  reads the code number written after it (`exists_primrec_compiler`); the way back is Mathlib's
  `curry` (`exists_primrec_decompiler`).

`Uf w` is register `a` at the halt, with no decoding: the compiled program turns the
machine's base-128 output into the number itself (`aitOut`) before its `%`.

Mathlib's `PartrecToTM2` machine (`Turing.PartrecToTM2` in
`Mathlib.Computability.TuringMachine.ToPartrec`, a `Turing.TM2` machine) is compiled to U2
(`Chaitin.U2.Universal.TM2ToU2`, `stmt_sim`, `eval_sim`, `diverges_sim`; the compiler is
computable, and the tests compile and run small codes), and a read-on-demand loop over `!f`
runs the compiled domain search on the prefix read so far, reading one more bit until the search
answers that the prefix is in the domain, and then runs the compiled machine (`aitProg_spec`). Each TM2 stack lives in a register as a base-128 numeral, top symbol lowest. A
push is seven doublings `+R,R` and an addition; a pop or a peek runs `divmod`, a loop that counts
up to the value using only equality tests, and then dispatches on the digit with a chain of
`&t,L=D,s,t`. A jump loads its target label into a scratch register first (`&t,L=t,t,t`). Code
is placed at absolute labels (`Layout`): a label counts instructions, so the length of a piece
does not depend on the labels it jumps to, and a program is laid out before its labels are
known. A prologue `&a,0&b,0…` names the registers in shortlex order, and `decode_render` proves
that the parser reads the printed program back.

### Ω_U2 is Martin-Löf random

`Chaitin.U2.mlRandom_binBit_Ω_U2 : MLRandom (binBit Ω_U2)`, where `binBit Ω_U2` is the binary expansion of `Ω_U2`
read with floors. The machine-independent theory of prefix complexity is in `Chaitin.AIT`:
`K V y` is notation for `prefixComplexity V y` (scoped to `Chaitin.AIT`), `haltingProb M` is the
halting probability of `M`, and `IsOptimal M` says that `M` is an optimal prefix-free machine;
randomness (`MLTest`, `MLRandom`, `coverMeasure`) is in `Chaitin.Random`. U2 is an optimal
machine (`Uf_isOptimal`): `Uf_partrec` (from `decode`, `step` and `run` being primitive
recursive), `halts_prefixFree` and `K_invariance`, and `haltingProb Uf = Ω_U2`
(`haltingProb_Uf`). Every optimal machine has halting probability below `1`
(`IsOptimal.haltingProb_lt_one`: if `Ω = 1`, the search behind Chaitin's bound, run on the
`(m + 1)`-bit words `1ᵐ0`, would output numbers of complexity at least `2^{m+1}`); for U2 this is
also `Ω_U2_lt_one` directly, from `Ω_U2_le_half`. Tests are measured with `coverMeasure`, the
weight of the minimal words of a level; `coverMeasure_eq` proves it equals the measure, under
Mathlib's product of fair coins `Measure.infinitePi`, of the sequences with a prefix in that
level. The general theorems (Chaitin's bound `IsOptimal.exists_le_K_binPrefix_add`, …) then give
`exists_le_K_binPrefix_Ω_U2_add : ∃ c, ∀ n, n ≤ K Uf (encode (binPrefix Ω_U2 n)) + c` (Chaitin 1975), `kraft_chaitin` (Chaitin 1975) and `mlRandom_iff_K` (the Levin–Schnorr
theorem: Levin 1973, Schnorr 1973, Chaitin 1975) for U2. The Kraft–Chaitin machine itself is
public: `exists_kraftChaitin_machine` gives, for primitive recursive requests `(d, y)` of total
weight at most `1`, a partial computable prefix-free machine with a program of length `d + 1`
for each `y` (also for a c.e. set of requests, `_re`, and computable ones, `_computable`).

Schnorr's direction (`mlRandom_of_K`) builds requests from a test that covers `x`. Levin's
direction (`IsOptimal.K_of_mlRandom`) uses the test whose level `k` holds the words with a
program `k` bits shorter: each has weight at most `2^{-k}` times that of its program, so the
level has weight at most `2^{-k}·Ω`, and a level's measure is at most its weight
(`coverMeasure_le`). The corollaries (`Chaitin/Computability/RandomFacts.lean`, for U2
`Chaitin/U2/Random/Corollaries.lean`): `Ω_U2` is positive (`Ω_U2_pos`), a random sequence is
not computable (`MLRandom.not_computable`, so `binBit_Ω_U2_not_computable`), and `Ω_U2` is irrational
(`Ω_U2_irrational`: the bits of a rational are computable), so not dyadic
(`Ω_U2_ne_dyadic`), and `binBit Ω_U2` is its only binary expansion (`bitsValue_binBit_Ω_U2`,
`eq_binBit_Ω_U2_of_bitsValue`). All use only `propext`, `Classical.choice` and `Quot.sound`.

## Next steps

* Ω_U2: the lower bound on open text misses the text inside an unfinished `=` and the
  completions through `=`; one that follows `=` with known register values would charge more of
  it.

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
  detection in `brentS` (`Chaitin/U2/Explore.lean`).
* **Mathlib.** The mathlib Community, *The Lean Mathematical Library*, Proceedings of the 9th ACM
  SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), 367–381,
  [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824);
  <https://github.com/leanprover-community/mathlib4> (here `v4.36.0`). The universality proofs
  build on `Turing.PartrecToTM2` (`Mathlib.Computability.TuringMachine.ToPartrec`) and
  `Turing.TM2` (`Mathlib.Computability.TuringMachine.StackTuringMachine`).
