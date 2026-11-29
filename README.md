# Chaitin's Ω in Lean

Lean 4 + Mathlib proofs about the halting probability `Ω_U2` of the register machine U2 of
Calude & Dinneen, *Exact Approximations of Omega Numbers* (IJBC 17(6), 2007; CDMTCS report 293;
see [References](#references)), who got 40 bits of it from all programs of up to 84 bits, without
a proof of non-halting.

* **Bounds on `Ω_U2` to precision 53.82**:
  `296347957225654340258/2^72 ≤ Ω_U2 ≤ 296347957225654637094/2^72`, from `omega u2-run 72`,
  the compiled run of a function whose output Lean proves to bound `Ω_U2`
  (`omega2_bounds_jobs`; see [How results are trusted](#how-results-are-trusted)), with the
  open text bounded from below as well as from above.
  Precision is `-log2(hi - lo)`, the width of the interval in bits; it moves with every
  improvement, while the count of fixed leading bits jumps. The interval fixes the first 53 bits
  (50 significant): `0.00010000000100001010011101110000111110100101101111001`. They agree with
  all 40 bits the paper claims.
* **Certificates** (Lean theorems) in the tree go to depth 56: `omega2_bounds_56`, precision
  44.85, fixes 44 bits (41 significant), and `omega2_pre_38` states 38 of them as a theorem about
  the first bits of `Ω_U2`. The kernel-checked ones (no `native_decide`) go to depth 44 and fix
  29 bits (`omega2_bounds_plain_44_dead`). The deeper chunked certificates `omega2_bounds_B72T72D0`
  (depth 72, precision 50.74, 49 fixed bits) and `omega2_bounds_D72K4` (49.36, 48 fixed bits)
  are at the tag `archive/explorers-v1`.
* **U2 is universal**, both as a Turing machine (`U2_turing_universal`) and as a prefix-free
  machine (`U2_ait_universal`, with `U2_K_invariance`), so `Ω_U2` is a Chaitin Ω.
* **`Ω_U2` is Martin-Löf random** (`Chaitin.U2.omega_mlRandom`; Martin-Löf 1966), with
  Chaitin's bound `K(Ω↾n) ≥ n − c` (`exists_le_K_Ω2pre_add`; Chaitin 1975) on the way, and so
  irrational (`omega2_irrational`).

To audit the statements, read `Statements.lean`: it restates each headline theorem with
the definitions unfolded, prints the definitions it uses and pins the axioms of each theorem.

The approach follows the BB(5)/BB(6) proofs: executable deciders with soundness proofs, run by
`decide`/`native_decide` or as proved programs, with hand proofs for programs the deciders can't
settle. None has been needed: the explorer bounds every finished program it reaches, if need be
at full weight, and most of the gap is the mass of unfinished program text. The earlier machine
`U` (Calude, Dinneen & Shu 2002) lives at the tag `archive/u-final`.

## How results are trusted

Lean proves, for every depth and setting, that the bounds functions (`u2Bounds`,
`u2JobsFrom`, …) return a lower and an upper bound on `Ω_U2`. A result is either:

* a **certificate**, a Lean theorem `lo/2^r ≤ Ω_U2 ≤ hi/2^r` whose computation `native_decide`
  checks (or the kernel, for the plain certificates), or, for a chunked certificate
  (`lake build Certificates.Chunks.<name>.Total`), the `u2_slice%` command computes, or
* a **proved-program run**, the compiled `omega` binary evaluating the same proved function and
  printing its result (`omega u2-run R`), with the theorem it relies on named in the output.

Both trust the Lean compiler and runtime, and nothing else outside the kernel: there is no
`implemented_by` or `extern`, and faster code is connected by proved `@[csimp]` lemmas
(`ChaitinFileTest/Core.lean` checks both for the core).

A run computes `u2RunValue` (`Chaitin/U2/ParRun.lean`, in the library): the jobs of `u2JobsFrom`, evaluated in
parallel by `parMap` and summed with the same `List.sum`; `u2RunValue_eq` proves its weights
equal to `u2JobsFrom … 0`. Each task values its own copy of its job (`freshJob`, equal to the
job by `freshJob_of_mem`), so that no value is shared between threads. The call a run prints
names `u2Thresh` and `runSplits` of `Chaitin.U2.Best`, so it elaborates as printed
(`ChaitinTest/U2/Cli.lean` proves the one of `u2-run 40`), and the output gives the Lean
version. `Statements.lean` restates `u2RunValue_eq`.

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
axiom states exactly what `u2_slice%` would state; it lists the other axioms, which it does not
check (`ChaitinTest/U2/Recheck.lean` runs it on `ChaitinTest.Chunks.B32T32D0`).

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
* `Statements`: `Statements.lean`, the headline statements.
* `omega`: the executable (`Main.lean`). `lake exe omega help` lists the commands with their
  arguments and defaults.
* `ChaitinTest`: the tests in `ChaitinTest/`, built by `lake test`, which also builds the next
  two.
* `ChaitinCoreTests`: `ChaitinFileTest/Core.lean`, the checks of the core, rerun whenever
  `lakefile.toml` changes.
* `ChaitinReadme`: `ChaitinFileTest/Readme.lean`, rerun whenever `README.md` changes.
* `ChaitinDeep`: the slow kernel-checked certificates at depth 44 in `Certificates/Deep/`, not
  in the default build.
* `ChaitinChunks`: chunked certificates written by `omega u2-chunks-best` in
  `Certificates/Chunks/` (none at present), not in the default build:
  `lake build Certificates.Chunks.B<R>T<t>D<td>.Total`.

`lake lint` runs Batteries' environment linters (`runLinter`) on the library and the `omega`
commands.

Quick commands, at small depths:

```
lake exe cache get                  # Mathlib's compiled files, once
lake build                          # the libraries, the certificates and omega
lake test                           # the tests
lake lint                           # Batteries' linters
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
* `Statements.lean`: the headline statements, for an auditor.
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
partial sums `Ω^k_{U2}`. `countU2` never calls a run non-halting because of a step cutoff:
between reads a run ends at `%`, an illegal branch, a read, or an exact repeat, and a run still
going after the fuel must be proved dead by an abstract check (exact-or-lower-bound register
values plus exact differences between registers), or it is reported as undecided. That check is
not proved sound in Lean, and the certified bounds do not use it. `bruteU2`, which runs every
parsed word with `run` (extending the data only where the run reaches its end), gives the same
counts up to 44 bits (in the tests). Up to 32 bits the counts are also theorems about `Halts`:
`haltsAt fuel L` (`Chaitin/U2/HaltsAt.lean`) lists the halting words of exactly `L` bits and
is proved exact (`haltsAt_iff`), so the kernel checks that the number of halting words of each
length up to 32 is Table 2's (`halts_table2_counts` in `Examples`), and that the halting words
of 20, 24 and 28 bits are exactly the ones listed (`halts_table2_20`, `_24`, `_28`).

* **Every count from 1 to 61 bits equals Table 2**, and every length is exact (no undecided
  run), so no alternative reading of the semantics was needed. The readings the counts rule
  out: a constant as `R3` (28 bits would have 15, not 10), plain lexicographic register names,
  where `aa` comes right after `a` (24 bits would have 6, with `&a,aa%` and `+a,aa%`), and
  forbidding a read of a register before it is written (20 bits would lose `&a,b%` and
  `+a,b%`). Single-letter register names give the same counts below 80 bits: each instruction
  has at least two symbols per register it names, so a ninth register, whose name has two
  letters, needs at least 20 symbols of text.
* **The partial sums `Ω^k_{U2}` agree with all 61 lines printed in §6.**
* **No halting word of up to 75 bits executes `=` more than 39 times**, so the paper's cutoff
  of 1000 branches lost nothing in this range. The most is `!a=a,b,a%` with data `0…01`.
* **Every count up to 75 bits is exact**, as far as `countU2`'s abstract check is right. From
  62 bits the paper gives lower bounds. Ours are the paper's plus 9 at each of 62–67 bits, which
  fits the 9 prefixes of 61 bits (§6, `M'_61`) that it did not extend and that halt once per
  further length, and larger from 68 bits, where its unextended prefixes of 67 bits start to
  count:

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

  At 76 bits 4 runs are undecided, such as `+a,b+c,b+b,1=a,c,d%`: `a` and `c` both grow by
  the growing `b`, so they stay equal, which differences known only from exact values cannot
  show. A relational domain (linear equalities between registers) would settle them. The
  explorer's checks (`deadFrom`, `dataBound`) do not track differences at all, so it charges
  such a program its full weight as a data leaf: the program widens the gap but leaves no proof
  to do by hand.

## Results

### Certified bounds on Ω_U2

`Ω_U2 = ∑_{w halts} 2^{-|w|}` (`Chaitin/U2/Omega.lean`). The domain of U2 is prefix-free
(`halts_prefixFree`), so `Ω_U2 ≤ 1/2` (`omega2_le_half`) and the generic `tailOf` facts of
`Chaitin/Computability/Kraft.lean` apply.

**The plain explorer** (`Chaitin/U2/Explore.lean`, sound by `omega2_bounds_plain` in
`Chaitin/U2/Bounds.lean`) walks the text symbol by symbol and the data bit by bit, and runs each
data prefix from the start for at most `fuel` steps. A run that halts, ends in `fatal` (illegal
branch, unread data) or repeats a configuration exactly settles its prefix, and so does a text
the parser rejects. Every other prefix adds its full weight to the upper bound: text with fewer
than 4 bits left, complete programs that still read after `r` bits, and runs still going after
`fuel` steps. With `u2BoundsPlainDead` (sound by `omega2_bounds_plain_dead`), a run that reads
past its data or is still going may also be proved dead: `deadFrom` (`Chaitin/U2/Dead.lean`,
sound by `deadFrom_sound`) is an abstract interpretation (each register `exact n` or `≥ n`,
capped at 64) that finds a closed set of abstract configurations without `%`. The kernel can
evaluate both, so their certificates are checked by `decide +kernel`; the potential's table
below is too slow for the kernel, so the certificates that use it rely on `native_decide`.
Compiled code runs a hash-set version of the dead check, connected by the `@[csimp]` lemmas
`closedFrom_eq_fast` and `deadFrom_eq_fast` (`Chaitin/U2/DeadFast.lean`). Both versions are the
worklist search of `Chaitin/U2/Search.lean`, generic over the type of abstract configurations.

The plain certificates are `omega2_bounds_plain_20`, `_28`, `_36` and
`omega2_bounds_plain_28_dead` in `KernelExamples`, and `omega2_bounds_plain_44` and
`omega2_bounds_plain_44_dead` in `ChaitinDeep`, all checked by the kernel; the ones at depths 56
to 68 were checked by `native_decide` and are at the tag `archive/deep-56-68`. The check
"dead" is `deadFrom`; the gap is in units of `2^{-r}`:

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

Where the gap of the plain bounds comes from, in units of `2^{-r}`:

| depth | check | open text | still reading | undecided |
|---|---|---|---|---|
| 20 | none | 56 | 2 | 0 |
| 28 | none | 386 | 41 | 0 |
| 36 | none | 3183 | 227 | 0 |
| 44 | none | 28102 | 4820 | 8 |
| 28 | dead | 386 | 41 | 0 |
| 44 | dead | 28102 | 2695 | 0 |
| 56 | dead | 1033405 | 31967 | 0 |
| 60 | dead | 2764738 | 283554 | 4 |
| 64 | dead | 11199912 | 743983 | 68 |
| 68 | dead | 30497784 | 3837310 | 1116 |

**The combined explorer** (`exploreText` in `Chaitin/U2/Best.lean`, sound by `omega2_bounds` in
`Chaitin/U2/BestSound.lean`) adds four bounds to the plain one. Each module's docstring explains
its bound:

* *A potential on open text* (`Chaitin/U2/Potential.lean`, `tailOf_le_pot`): a table with one
  entry per parser key (1413 keys), checked to be a super-solution, bounds the mass below each
  open text prefix from above. Its entry at the empty text is `0.06276` (rounded up), itself an
  upper bound on Ω_U2.
* *A dead check on unfinished text* (`Chaitin/U2/TextDead.lean`, `textDead_sound`): if the
  finished instructions of a text prefix, run abstractly from the start, never leave the
  finished code, no completion halts. `textCheck` runs it (cap 8, budget 2000) only where an
  instruction was just finished, which loses nothing; up to depth 60 caps of 8 and 64 prove the
  same, and raising the cap to 1000 changes nothing at depth 52. Two concrete runs on all-zero
  and all-one data (`textEscapes`) rule out most finished code first and lose nothing, and a
  concrete run adds nothing to the abstract search, which follows it on exact values. Caching
  verdicts by the finished code could help only among siblings (the four opcodes after a state
  finish the same instruction). The check removes text without changing the lower bound: the
  complete programs below dead text are already settled by `deadFrom`.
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

`omega2_bounds_with` gives bounds for any `Kit`: explorer `Parts` (a dead check, text check, leaf
charger, upper and lower potential) with their soundness; `omega2_bounds` is the default `u2Bounds fuel R E Ed`, and `omega2_bounds_jobs` the
same for its job values `u2JobVal` over any frontier of the text tree. The thresholds stop text
whose open mass is below `2^{-t}` and data below `2^{-td}` (`E = u2Thresh R t`,
`Ed = u2Thresh R td`; `omega u2-best R [t] [td] [fuel]`). The data bounds are nearly exact, so
`td` changes nothing between `0` and `R` (at depth 64 the tally is the same for every `td` from
0 to 64), and the potential is close to a fixed point, so text cut below depth `R` loses about as
much as text depth `R - 4` would (`68 66 0` gives the bounds of depth 64 at about that work). The
best setting is therefore a uniform text depth, `t = R`, with `td = 0`.

With both thresholds `0` the combined explorer walks every word of at most `R` bits with every
bound. Its certificates, in `Examples` (and `omega2_bounds_36` in `BestExamples`, which also
has `omega2_bounds_44_thresh` and `omega2_bounds_48_jobs`), checked by `native_decide`:

| depth | certificate | lower bound | upper bound | gap | precision | fixed bits |
|---|---|---|---|---|---|---|
| 28 | `omega2_bounds_28` | `16845430/2^28` | `16845432/2^28` | 2 | 27.00 | 24 |
| 36 | `omega2_bounds_36` | `4312430349/2^36` | `4312430353/2^36` | 4 | 34.00 | 31 |
| 44 | `omega2_bounds_44` | `1103982169995/2^44` | `1103982170030/2^44` | 35 | 38.87 | 38 |
| 48 | `omega2_bounds_48` | `17663714720222/2^48` | `17663714720434/2^48` | 212 | 40.27 | 38 |
| 52 | `omega2_bounds_52` | `282619435525325/2^52` | `282619435525667/2^52` | 342 | 43.58 | 42 |
| 56 | `omega2_bounds_56` | `4521910968407822/2^56` | `4521910968410092/2^56` | 2270 | 44.85 | 44 |

**Fixed bits.** `Ω2pre_of_bounds` (`Chaitin/U2/Digits.lean`) turns bounds whose first `k` bits
agree into a theorem about `Ω2pre k`, the first `k` bits of Ω_U2. `Examples` applies it to the
kernel-checked `omega2_bounds_plain_36`, giving `omega2_pre_20`, `00010000000100001010`, and to
`omega2_bounds_56`, giving `omega2_pre_38`, `00010000000100001010011101110000111110`. The paper
claims 40 exact bits, `0001000000010000101001110111000011111010` (§6, from its upper bound at
85 bits and lower bound at 84, without a proof of non-halting); the 44 bits of
`omega2_bounds_56` and the 53 bits of the `u2-run 72` bounds agree with all 40. Our lower bound
at depth 56 equals the paper's `Ω^56_{U2}` digit for digit, and the open text at depth 60,
2764738 at full weight, equals the paper's `N_60`.

**What the lower bound on open text is worth.** With the data-mode bounds, the open text is
nearly all of the gap, and most of it is real halting mass, not slack in the potential:
`omega u2-headroom r extra` (untrusted) finds the mass to be 94% of the charge at depth 36, 92% at
44, 86% at 48, 88–90% at 52 and 78–83% at 56, spread evenly over the parser keys, so a sharper
potential could remove at most 6% to 22% of the open text, about a third of a bit.
`omega u2-hfrac L extra` gives the same picture for complete texts: 85% to 100% of the mass of the
complete texts of each length up to 12 symbols halts. Hence the bound from below. The precision
columns are those of the explorer with the data-mode bounds but neither the text check nor the
lower bound (`u2-bounds-b R … 0`, at the tag `archive/explorers-v1`), of `u2-best R R 0` without
the lower bound (`potL = 0`, also at that tag) and with it (`u2Bounds`); the time ratio is that of
`u2-best R R 0` and of `u2-run R` with the lower bound to without:

| `R` | precision: data-mode only → without → with | gap without, with | fixed bits | time ratio |
|---|---|---|---|---|
| 60 | 44.69 → 44.85 → 48.15 | 36330, 3695 / 2^60 | 44, 45 | 1.5, 1.8 |
| 64 | 45.98 → 46.24 → 49.51 | 222143, 23058 / 2^64 | 46, 49 | 1.5, 1.7 |
| 68 | 49.17 → 49.37 → 52.60 | 405623, 43371 / 2^68 | 48, 52 | 1.8, 2.1 |
| 72 | 50.43 → 50.74 → 53.82 | 2519995, 296836 / 2^72 | 49, 53 | 1.8, 2.0 |
| 76 | – → 53.68 → – | 5249166 / 2^76, – | 52, – | – |

The lower bound gains 3.1 to 3.3 of precision for 1.5 to 2.1 times the time, where one more depth
gains about 0.8 for 1.5 to 2 times: depth 72 with it is more precise than depth 76 without it, at
about a fifth of the time. Depth 72 without it was the chunked certificate
`omega2_bounds_B72T72D0` (at the tag `archive/explorers-v1`), and depth 76 without it is a
proved-program run (`u2-run 76`); depth 76 with it is estimated too deep to run.

### Proved-program runs, chunked certificates and estimates

**Proved-program runs.** `omega u2-run R [t] [td] [fuel] [target]` evaluates
`u2JobsFrom fuel E Ed R splits 0` in the compiled binary, with the jobs in parallel, and prints
its bounds and the call that `omega2_bounds_jobs` covers. `runSplits R target` refines the text
level by level until there are at least `target` jobs (default 4096). A child on which the text
check holds gives no job (`frontier`), as the explorer drops it, so any splits give exactly the
bounds of `u2-best R t td`: at depths 60 and 64, 432 and 11060 jobs give the bounds of
`u2-best`, and `ChaitinTest/U2/Cli.lean` checks it at depth 40. At depth 72 it gives the headline bounds,
precision 53.82; without the lower bound on open text it reproduced `omega2_bounds_B72T72D0`
exactly.

**Chunked certificates.** `omega u2-chunks-best R t td root [slices] [fuel] [module]` writes the
certificate `<module>.B<R>T<t>D<td>` (`module` is `Certificates.Chunks` by default) as modules
under `root`, without computing anything: a jobs module with the settings and the frontier, one
slice module per range of jobs whose `u2_slice%` computes its value when it is built, and a root module `<module>.B<R>T<t>D<td>.Total`
whose `u2_total%` adds them up into bounds by `omega2_bounds_jobs` (`Chaitin/U2/ChunkGen.lean`,
`Chaitin/U2/SliceCmd.lean`, `Chaitin/U2/TotalCmd.lean`, the library `ChaitinCert`). The
jobs are cut into `slices` slices of similar predicted cost (with `slices = 0`, the default, it
picks the number). A `#guard_msgs` check on `#print axioms` requires exactly the standard axioms,
the `native_decide` axiom of the number of jobs and one `u2_slice%` axiom per slice. `lake build`
builds the slices in parallel and keeps each finished one in its `.olean`, so an interrupted
build computes only the missing slices, and running the generator again with the same arguments
rewrites no unchanged file. `ChaitinTest.Chunks.B32T32D0` (written by
`omega u2-chunks-best 32 32 0 . 3 1000 ChaitinTest.Chunks` from the repository root) is built by
`lake test`, and `ChaitinTest/U2/Cli.lean` checks that its files are what the templates write now and that its bounds are those
of `omega u2-run 32`.

**Estimates.** `omega u2-estimate-best R [t] [td] [samples] [threads] [fuel]` predicts what
`u2-chunks-best R t td` would cost and give, without running it: it times every job of a finer
frontier with 8 fewer text bits, sorts the jobs into 8 strata by that time and runs a seeded
random sample of each stratum at full depth. It prints the estimated CPU and wall time with 95%
intervals, the estimated gap and its split, a lower bound on `lo`, the precision and the number
of slices for `u2-chunks-best`. It stops within the project's command time limit and is
untrusted: sampling, not a proof.

**Comparing configurations.** `omega u2-compare R A B [samples] [seed] [budget] [full]
[threads]` tests an optimization at a depth too deep to run in full, on paired samples under two
configurations of the job value (`Chaitin/U2/Compare.lean` describes it; a new variant is one
line in its `variants`). Untrusted: sampling, not a proof. At depths 56 to 60 (`full = 1`, four
seeds each for `nolow`, `notext` and `nodata`) the intervals of the gaps, the gap ratio and `lo`
covered the exact totals in 168 of 180 cases, and the precision difference was within 0.1 of the
exact one; at depth 60 the CPU-time ratio on all threads matched the one-thread ratio within its
interval. Against `default`, `nolow` (no lower bound on open text) loses 2.5 precision at depth
76 and 2.4 at depth 80 for less time, and `notext` (no text check) 1.3 and 1.1 for more time: both
optimizations pay off by far more than a depth step.

### U2 is universal

`Chaitin.U2.Universal` proves U2 universal, with only `propext`, `Classical.choice` and
`Quot.sound`:

* `U2_turing_universal`: every partial computable `g : ℕ →. ℕ` has a U2 text `t` with
  `evalNat t = g`, that is `Uf (t.toBits ++ encIn n) = g n`, register `a` holding `g n` at the
  `%` (`U2_turing_haltsWith`).
* `U2_ait_universal`: every partial computable `C` with a prefix-free domain has a U2 text `σ`
  with `Uf (σ.toBits ++ x) = C x` for all `x` (`U2_ait_haltsWith` with registers), so
  `U2_K_invariance` gives `K Uf y ≤ K C y + 4·|σ|`.
* With the converses (U2 is partial computable and its domain is prefix-free), both are
  characterizations, like Mathlib's `Nat.Partrec.Code.exists_code`:
  `U2_turing_universal_iff : Partrec g ↔ ∃ t, evalNat t = g` and
  `U2_ait_universal_iff : (Partrec C ∧ PrefixFree fun x => (C x).Dom) ↔
  ∃ σ, ∀ x, Uf (σ.toBits ++ x) = C x`.
* `U2_acceptable`: U2 texts are an acceptable numbering (Rogers), with primitive recursive
  translations both ways to Mathlib's `Nat.Partrec.Code`. The compiler is
  `c ↦ σ ++ numText (encode c)` for one fixed text `σ`, a universal prefix-free machine that
  reads the code number written after it (`U2_compile`); the way back is Mathlib's `curry`
  (`U2_decompile`).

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

`Chaitin.U2.omega_mlRandom : MLRandom Ω2bit`, where `Ω2bit` is the binary expansion of `Ω_U2`
read with floors. The machine-independent theory of prefix complexity is in `Chaitin.AIT`:
`K V y` is notation for `prefixComplexity V y` (scoped to `Chaitin.AIT`), `haltingProb M` is the
halting probability of `M`, and `IsOptimal M` says that `M` is an optimal prefix-free machine;
randomness (`MLTest`, `MLRandom`, `coverMeasure`) is in `Chaitin.Random`. U2 is an optimal
machine (`Uf_isOptimal`): `Uf_partrec` (from `decode`, `step` and `run` being primitive
recursive), `halts_prefixFree` and `U2_K_invariance`, and `haltingProb Uf = Ω_U2`
(`haltingProb_Uf`). Every optimal machine has halting probability below `1`
(`IsOptimal.haltingProb_lt_one`: if `Ω = 1`, the search behind Chaitin's bound, run on the
`(m + 1)`-bit words `1ᵐ0`, would output numbers of complexity at least `2^{m+1}`); for U2 this is
also `omega2_lt_one` directly, from `omega2_le_half`. Tests are measured with `coverMeasure`, the
weight of the minimal words of a level; `coverMeasure_eq` proves it equals the measure, under
Mathlib's product of fair coins `Measure.infinitePi`, of the sequences with a prefix in that
level. The general theorems (Chaitin's bound `IsOptimal.exists_le_K_binPre_add`, …) then give
`exists_le_K_Ω2pre_add : ∃ c, ∀ n, n ≤ K Uf (encode (Ω2pre n)) + c` (Chaitin 1975), `kraft_chaitin` (Chaitin 1975) and `mlRandom_iff_K` (the Levin–Schnorr
theorem: Levin 1973, Schnorr 1973, Chaitin 1975) for U2. The Kraft–Chaitin machine itself is
public: `exists_kraftChaitin_machine` gives, for primitive recursive requests `(d, y)` of total
weight at most `1`, a partial computable prefix-free machine with a program of length `d + 1`
for each `y` (also for a c.e. set of requests, `_re`, and computable ones, `_computable`).

Schnorr's direction (`mlRandom_of_K`) builds requests from a test that covers `x`. Levin's
direction (`IsOptimal.K_of_mlRandom`) uses the test whose level `k` holds the words with a
program `k` bits shorter: each has weight at most `2^{-k}` times that of its program, so the
level has weight at most `2^{-k}·Ω`, and a level's measure is at most its weight
(`coverMeasure_le`). The corollaries (`Chaitin/Computability/RandomFacts.lean`, for U2
`Chaitin/U2/Random/Corollaries.lean`): `Ω_U2` is positive (`omega2_pos`), a random sequence is
not computable (`MLRandom.not_computable`, so `Ω2bit_not_computable`), and `Ω_U2` is irrational
(`omega2_irrational`: the bits of a rational are computable), so not dyadic
(`omega2_ne_dyadic`), and `Ω2bit` is its only binary expansion (`bitsValue_Ω2bit`,
`eq_Ω2bit_of_bitsValue`). All use only `propext`, `Classical.choice` and `Quot.sound`.

## Next steps

* Ω_U2: what is left of the gap is mostly the open text below an unfinished `=`, and
  completions through `=`: a lower bound that follows `=` with known register values would take
  more of it. The combined explorer's text threshold could also look at the width
  `pot − potL` instead of `pot`, to split where the gap is.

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
