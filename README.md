# Chaitin's Ω in Lean

Lean 4 + Mathlib proofs about the halting probability `Ω_U2` of the register machine U2 of
Calude & Dinneen, *Exact Approximations of Omega Numbers* (IJBC 17(6), 2007; CDMTCS report 293;
see [References](#references)), who got 40 bits of it from all programs of up to 84 bits, without a proof of non-halting.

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
  machine (`U2_ait_universal`, with `K_invariance`), so `Ω_U2` is a Chaitin Ω.
* **`Ω_U2` is Martin-Löf random** (`Chaitin.U2.omega_mlRandom`; Martin-Löf 1966), with
  Chaitin's bound `K(Ω↾n) ≥ n − c` (`chaitin`; Chaitin 1975) on the way.

The approach follows the BB(5)/BB(6) proofs: executable deciders with soundness proofs, run
by `decide`/`native_decide` or as proved programs, with hand proofs for programs the deciders
can't settle (none so far: no finished program has needed one, since the explorer bounds every
one it reaches, if need be at full weight, and most of the gap is the mass of unfinished program
text). The theory that does not depend on the machine (Kraft's
inequality (Kraft 1949), prefix complexity (Chaitin 1975), Martin-Löf tests (Martin-Löf 1966),
the compilation of Mathlib's `PartrecToTM2` machine) is in `Chaitin/Computability/` and
`Chaitin/Compile/`.

The earlier machine `U` (Calude, Dinneen & Shu 2002) lives at the tag `archive/u-final`.

## How results are trusted

`Chaitin/Statements.lean` restates each headline theorem with the definitions unfolded, for an
auditor, with the definitions it uses and the axioms of each theorem pinned.

Lean proves, for every depth and setting, that the bounds functions (`u2Bounds`,
`u2JobsFrom`, …) return a lower and an upper bound on `Ω_U2`. A result is either:

* a **certificate**, a Lean theorem `lo/2^r ≤ Ω_U2 ≤ hi/2^r` whose computation `native_decide`
  checks, or for a chunked certificate (`lake build Chaitin.U2.Chunks.<name>`) `u2_slice%`
  computes, or
* a **proved-program run**, the compiled `omega` binary evaluating the same proved function and
  printing its result (`omega u2-run R`), with the theorem it relies on named in the output.

Both trust the Lean compiler and runtime, and nothing else outside the kernel: there is no
`implemented_by` or `extern`, and faster code is connected by proved `@[csimp]` lemmas
(`Chaitin/U2/CoreTests.lean` checks both for the core). A run
computes `u2RunValue` (`Chaitin/U2/Cli.lean`): the jobs of `u2JobsFrom`, evaluated in
parallel by `parMap` (tasks on the default thread pool) and summed with the same `List.sum`, and
`u2RunValue_eq` proves its weights equal to `u2JobsFrom … 0`. Each task values its own copy of its job,
with the parser state rebuilt from the job's path (`freshJob`, equal to the job by
`freshJob_of_mem`): values reachable from several tasks are marked as shared between threads,
which makes every reference count change on them atomic, and the programs of sibling jobs share
the instructions of their common prefix. The untrusted runners (`u2-estimate-best`,
`u2-compare`, `u2-chunks-best`) copy their jobs the same way. The call it prints names `u2Thresh` and
`runSplits` of `Chaitin.U2.Best`, so it elaborates as printed (`Chaitin/U2/CliTests.lean` proves
the one of `u2-run 40`), and the output gives the Lean version.

A slice of a chunked certificate is computed once, while its module is built:
`u2_slice% chunk : u2ChunkSum … a n` (`Chaitin/U2/SliceCmd.lean`) compiles the term, evaluates it
with `evalConst` as `native_decide` evaluates its `Bool`, and states `chunk : u2ChunkSum … a n =
⟨…⟩` with the value it got (the weights of the slice's jobs, `Weights`, without the node counts), proved by an auxiliary axiom of exactly that statement
(`chunk._native.u2_slice.ax_1`), which `#print axioms` lists as it lists `native_decide`'s. It
trusts what `native_decide` trusts, plus the conversion of the value to a term (`ToExpr Weights`:
`Weights.mk` of five `Nat` literals); it takes no numbers from its user. `u2_total%` adds the
slices up and proves the total and the bounds in the kernel, adding no axiom.

The theorems can be rechecked by the toolchain's independent kernel `nanoda_bin`:
`lake env leanexport <module> -- <theorem> > t.ndjson` exports a theorem with everything it
depends on, Mathlib included, and `nanoda_bin c.json` checks it, where `c.json` gives
`"export_file_path": "t.ndjson"`, `"nat_extension": true` and `"permitted_axioms"`:
`propext`, `Classical.choice`, `Quot.sound` and a certificate's own `native_decide` and
`u2_slice%` axioms, which it accepts without evaluating them.

**Terms.** *Depth `r`*: every program text of up to `r` bits is explored. *Precision*:
`-log2(hi - lo)` of the bounds. *Fixed bits*: the leading bits that `lo` and `hi` share. The tables
below give precision first and fixed bits second.

## Layout

One line per module; the module docstrings have the details.

`Chaitin/Computability/`, the theory that does not depend on the machine (namespace `Chaitin`;
`Chaitin.Random` for randomness):

* `Kraft`: `weight`, `PrefixFree`, Kraft's inequality, `tailOf`.
* `Words`: words as numbers (`val`, `num`, `pre`), `numeral`, `prefixOf`.
* `Binary`: binary expansions (`binA`, `binBit`, `binPre`).
* `Complexity`: the prefix complexity `K` (`K_le_of_prefix`, `K_le_of_computes`).
* `Evaln`: bounded runs of a partial computable function (`boundedEval`, `rfindB`).
* `Search`: the dovetailed domain search (`exists_domSearch`).
* `EncIn`: self-delimiting numbers (`encIn`, `onEncIn`, `turing_of_ait`).
* `Machine`: a machine as a partial function (`HaltSpec.fn`).
* `Primrec`: primitive recursion helpers and the `primrec` tactic (`fun_prop` rules).
* `Random`: Martin-Löf tests and optimal machines (`IsOptimal`, `IsOptimal.of_simulation`).
* `Measure`: `coverMeasure` is the fair-coin measure (`coverMeasure_eq`, `MLTest.ofCantor`).
* `ChaitinBound`: Chaitin's bound `K(Ω↾n) ≥ n − c` for every optimal machine (`IsOptimal`).
* `KraftChaitin`: `kraft_chaitin`, `kraft_chaitin_re`.
* `MartinLof`: the halting probability of an optimal machine is Martin-Löf random.
* `Tests`.

`Chaitin/Compile/`, the compiler pieces that do not depend on the machine (namespace
`Chaitin.Compile`):

* `TM2`: TM2 stacks as base-128 numbers (`enc`) and the numbering of compiled blocks
  (`Spec.blk`).
* `PartrecTM2`: the layout `specAt` of Mathlib's `PartrecToTM2` machine and the output encoding
  `outVal` (`outDec_outVal`).

`Chaitin/U2/`, the machine U2 (namespace `Chaitin.U2`):

* `Syntax`, `Machine`: the parser (`feed`, `parse`, `decode`) and the semantics (`step`, `run`),
  with the decisions on what the paper leaves open.
* `Count`: the exact halting counts `countU2` (unproved dead check).
* `RunFacts`, `ParseFacts`, `FeedFacts`: facts about runs (`Reach`, `halt_config_unique`), the
  parser (`feedText`, `foldlM_toBits`, `foldlM_text`, `foldlM_data`, `parse_append_code`) and `feed` (`feed_ops`, `feed_map_key`,
  `feed_key`).
* `Render`: printing U2 programs, read back by `decode` (`decode_render`).
* `Uf`: U2 as a partial function (`HaltsWith`, `mem_Uf`).
* `Omega`: `Ω_U2`, `halts_prefixFree`, `omega2_le_half`.
* `HaltMass`: the halting mass of a configuration (`hmass`, `tailOf_eq_hmass`).
* `Dead`, `DeadSound`, `DeadFast`: the check for unreachable `%` (`deadFrom`), its soundness
  (`deadFrom_sound`) and its compiled form (`deadFrom_eq_fast`).
* `Tally`: the tally of both explorers (`Tally`, in units of `2^{-R} / D`; the plain explorer
  uses `D = 1`), its leaves (`Tally.ofHalt`, `Tally.ofText`, …), sums and bounds (`Tally.lo`,
  `Tally.hi`, `Tally.loS_add`), and the weights that the certificates state (`Weights`).
* `Explore`, `Bounds`: the walk of the program text shared by the explorers and the jobs
  (`walkText`, `walkText_bounds`), what a tally bounds (`Tally.Bounds`,
  `omega2_bounds_of_tally`), the plain explorer, the kernel-checked reference (`exploreT`, `u2TallyPlain`, `u2BoundsPlain`,
  `u2BoundsPlainDead`), and its soundness (`exploreT_sound`, `omega2_bounds_plain`,
  `omega2_bounds_plain_dead`).
* `Potential`, `PotentialSound`: the potential bound on open text (`PotTable`, `tailOf_le_pot`).
* `TextDead`, `TextDeadSound`, `TextDeadTests`: the dead check on unfinished text (`textDead`,
  `textCheck`, `textDead_sound`, `textCheck_sound`).
* `DataBound`, `DataBoundSound`: bounds on the halting mass in data mode (`dataBound`, `BTable`,
  `dataBound_sound`).
* `LowPot`, `StraightLine`, `LowPotSound`, `LowPotTests`: the lower bound on open text (`potLo`,
  `qOf`, `slTable`), the halting of straight-line code (`hmass_straight`) and the bound's
  soundness (`tailOf_ge_potLo`).
* `Jobs`: the text tree split into jobs (`frontier`, `u2Jobs`), and the certificates' `u2Pot`
  and `u2Dead`.
* `Best`, `BestSound`: the combined explorer, the production one (`exploreText`,
  `exploreTextQ`, `exploreData`, `Charger`, `u2Tally`, `u2Bounds`, `u2JobVal`, `u2JobsFrom`,
  `runSplits`), and its soundness (`omega2_bounds`, `frontier_bounds`, `omega2_bounds_jobs`).
* `Digits`: the first bits of Ω_U2 from bounds (`Ω2bit`, `Ω2pre`, `Ω2pre_of_bounds`).
* `KernelExamples`, `Examples`, `BestExamples`: certificates.
* `Tests`, `CoreTests`: tests by hand derivation and frozen values; `CoreTests` checks that the
  core (`ChaitinCore`) does not import Mathlib.
* `Cli`, `ChunkGen`, `HeadroomCli`, `Compare`, `CliTests`: the `omega` commands and the value of
  a proved-program run (`u2RunValue`, `freshJob`, `u2RunValue_eq`), the certificate text of
  `u2-chunks-best`, the untrusted measurements of `u2-headroom` and `u2-hfrac`, the
  configurations and estimates of `u2-compare`, and their tests, with the small certificate
  `ChunksTest/B32T32D0`.
* `SliceCmd`, `SliceCmdTests`: the commands of the chunked certificates, `u2_slice%` (a slice's
  value, computed once) and `u2_total%` (their sum and the bounds), and their tests.

`Chaitin/U2/Universal/`, universality of U2 (namespace `Chaitin.U2.Universal`):

* `Run`: code at a label (`CodeAt`).
* `Macros`: the jump and division macros.
* `Layout`: programs laid out by label.
* `TM2Code`, `TM2`: the compiler from TM2 machines to U2 and its correctness (`stmt_sim`,
  `eval_sim`).
* `Partrec`: compiled `PartrecToTM2` machines.
* `AIT`: `U2_ait_universal`, `U2_ait_haltsWith`, `K_invariance`.
* `Turing`: `U2_turing_universal`, `U2_turing_haltsWith`.
* `Tests`.

`Chaitin/U2/Random/`, randomness of Ω_U2:

* `Primcodable`: the `Primcodable` structure on U2's types.
* `Copies`: hand copies of the semantics written with eliminators (`execS`, `stepS`, `feedS`,
  …), each with its `*_eq` lemma.
* `MachinePrimrec`, `ParserPrimrec`: `step`, `run` and `decode` are primitive recursive.
* `Computable`: `Uf_partrec`, `halts_re`.
* `MartinLof`: `U2_universal`, `chaitin`, `omega_mlRandom`.
* `Tests`.

`Chaitin/Deep/`, certificates outside the default build (target `ChaitinDeep`): `U2Omega44` and
`U2Omega44Dead`, the kernel-checked plain bounds at depth 44 without and with the check for
unreachable `%`. The ones at depths 56 to 68 are at the tag `archive/deep-56-68`.

`Main.lean` runs the commands of `Chaitin/U2/Cli.lean`, from its table `commands`, and
`u2-compare` (`Chaitin/U2/Compare.lean`);
`Chaitin/Cli.lean` has the argument parser, `parMap` and a worker pool with a deadline.

## Building

The Lean libraries (see `lakefile.toml`):

* `Chaitin` (root `Chaitin.lean`): U2, `Chaitin/Computability` and `Chaitin/Compile`. `ChaitinCore` is U2's
  Mathlib-free computational core, compiled with `precompileModules`; `Chaitin/U2/CoreTests.lean`
  fails if it imports Mathlib.
* `ChaitinTests`: U2's tests and certificates, the tests of `omega` and of `u2_slice%`, the
  small chunked certificate `Chaitin.U2.ChunksTest.B32T32D0`, and `Chaitin/Statements.lean`.
* `omega`: the executable (`Main.lean`).
* `ChaitinDeep`: U2's slow certificates, not in the default build.
* `ChaitinChunks`: U2's chunked certificates written by `omega u2-chunks-best` (none at
  present), not in the default build: `lake build Chaitin.U2.Chunks.B<R>T<t>D<td>`.

`lake build` builds the first three, with `omega`. `lake exe omega help` lists the commands with
their arguments and defaults; a malformed or missing argument is an error. `omega table` is
`u2-table`, and `omega bounds` and `omega u2-bounds` are `u2-best`.

The toolchain (Lean 4.36, from `lean-toolchain`) comes from elan; if `~/.elan/bin` is not on
`PATH`, run `export PATH=$HOME/.elan/bin:$PATH` first. Before the first build, fetch Mathlib's
compiled files with `lake exe cache get`, or `lake build` compiles all of Mathlib.

Quick commands, at small depths:

```
lake exe cache get                  # Mathlib's compiled files, once
lake build                          # the libraries, their tests and omega
lake exe omega u2-table 40          # halting counts of U2 per length, next to the paper's Table 2
lake exe omega u2-best 40           # the combined explorer: every bound at once, depth ≤ 40
lake exe omega u2-run 40            # the proved bounds function at depth 40, jobs in parallel
lake exe omega u2-headroom 40 16    # how much of the open text charge is real mass (untrusted)
lake exe omega u2-estimate-best 72  # estimated cost and gap at depth 72; stops within 3 minutes
lake exe omega u2-compare 76 default nolow  # one optimization against the default on a sample at depth 76
```

Deep commands: estimate them with `u2-estimate-best R t td` first.

```
lake exe omega u2-run 72                # the headline bounds
lake exe omega u2-best 68               # the combined explorer at depth 68
lake exe omega u2-chunks-best 72 72 0 . # a chunked certificate, then lake build Chaitin.U2.Chunks.B72T72D0
lake exe omega u2-table 61              # the exact counts up to the paper's 61 bits
lake build ChaitinDeep                  # the kernel-checked U2 certificates at depth 44
```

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
not yet proved sound in Lean. `bruteU2`, which runs every parsed word with `run` (extending
the data only where the run reaches its end), gives the same counts up to 44 bits (in the tests).

Results:

* **Every count from 1 to 61 bits equals Table 2**, and every length is exact (no undecided
  run). So the paper's semantics are the ones above, and no alternative reading was needed.
  The readings the counts rule out: a constant as `R3` (28 bits would have 15, not 10),
  plain lexicographic register names, where `aa` comes right after `a` (24 bits would have 6,
  with `&a,aa%` and `+a,aa%`), and forbidding a read of a register before it is written
  (20 bits would lose `&a,b%` and `+a,b%`).
  Single-letter register names give the same counts below 80 bits, whatever the counts there:
  each instruction has at least two symbols per register it names, so a ninth register, whose
  name has two letters, needs at least 20 symbols of text.
* **The partial sums `Ω^k_{U2}` agree with all 61 lines printed in §6.**
* **No halting word of up to 75 bits executes `=` more than 39 times**, so the paper's cutoff
  of 1000 branches lost nothing in this range. The most is `!a=a,b,a%` with data `0…01`.
* **Every count up to 75 bits is exact**, as far as `countU2`'s abstract check is right: the
  counts rest on the runs it proves dead, and that check is not proved sound in Lean (the
  certified bounds below do not use it). From 62 bits the paper gives lower bounds. Ours are
  the paper's plus 9 at each of 62–67 bits, which fits the 9 prefixes of 61 bits (§6, `M'_61`)
  that it did not extend and that halt once per further length, and larger from 68 bits, where
  its unextended prefixes of 67 bits start to count:

  | bits | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 |
  |---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
  | exact | 153260 | 663552 | 263041 | 832881 | 441586 | 819176 | 1012067 | 1376864 | 5930765 | 2600862 | 11538156 | 7063669 | 15704835 | 9097745 |
  | Table 2 (lower bound) | 153251 | 663543 | 263032 | 832872 | 441577 | 819167 | 805542 | 1235011 | 5463760 | 2229745 | 10462631 | 6092344 | 12432992 | 4798158 |

  At 76 bits 4 runs are undecided, such as `+a,b+c,b+b,1=a,c,d%`: `a` and `c` both grow by
  the growing `b`, so they stay equal, which differences known only from exact values cannot
  show. A relational domain (linear equalities between registers) would settle them. The
  explorer's checks (`deadFrom`, `dataBound`) do not track differences at all, so it charges
  such a program its full weight as a data leaf: the program widens the gap but leaves no proof
  to do by hand.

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
none at `%`. A prefix it proves dead adds nothing. `omega2_bounds_plain fuel r lo hi h` turns
`u2BoundsPlain fuel r = (lo, hi)` (without the check) into `lo / 2^r ≤ Ω_U2 ≤ hi / 2^r`, and
`omega2_bounds_plain_dead` does the same for `u2BoundsPlainDead` (with it;
`omega2_bounds_plain_dead_with` for any cap and search budget). The worklist is a tree map
keyed by a list of numbers, which the kernel can evaluate: `omega2_bounds_plain_28_dead` (in
`KernelExamples`) and `omega2_bounds_plain_44_dead` (in `ChaitinDeep`) are checked by
`decide +kernel`. The potential's table is too slow for the kernel, so the certificates that use
the potential rely on `native_decide`. Compiled code (the `omega` commands and `native_decide`)
runs faster equivalents, connected by proved `@[csimp]` lemmas: `closedFromFast`, the closure
search of both `deadFrom` and the dead check on unfinished text, does the same search over a hash
set and skips the second closure check, which always passes when the search succeeds
(`closedFrom_eq_fast` and `deadFrom_eq_fast` in `Chaitin/U2/DeadFast.lean`). The unproved
abstract check of `countU2` is not used.

Open text is bounded by a potential (`Chaitin/U2/Potential.lean`, sound by `tailOf_le_pot` in `Chaitin/U2/PotentialSound.lean`). A
halting word must finish its text, and the parser accepts few symbols in most states (after an
opcode only the `nregs + 1` allowed register names). The key of a parser state keeps the number
of registers (up to 8), the opcode, the slot and the register name in progress, and whether a
constant is `0`; `feed_key` proves that, on every state a parse reaches, the key predicts what
`feed` accepts. A table with one
entry per key (1413 keys), computed by value iteration and checked once to be a super-solution
(`T(k) · 16 ≥ ∑_c T(k after c)`, with full weight after `%`), bounds the mass below each open
text prefix; a table that fails the check falls back to full weight. The table's entry at the
empty text is `0.06276` (rounded up), itself an upper bound on Ω_U2. The combined explorer
(below) charges open text with it (`u2Pot`, `u2Pot_sound`).

The plain explorer and the one with the check (`u2BoundsPlain`, `u2BoundsPlainDead`) give these
certificates, with open text at full weight (`omega2_bounds_plain_20`, `_28`, `_36` and
`omega2_bounds_plain_28_dead` in `KernelExamples`, `omega2_bounds_plain_44` and
`omega2_bounds_plain_44_dead` in `ChaitinDeep`). Ω_U2 starts with 3 zeros (`%` has 4 bits), so the
significant bits are the fixed bits after them. The gap is in units of `2^{-r}`.

| depth | check | lower bound | upper bound | gap | open text | still reading | undecided | precision | fixed bits | significant | checked by |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 20 | none | `65800/2^20` | `65858/2^20` | 58 | 56 | 2 | 0 | 14.14 | 13 | 10 | kernel |
| 28 | none | `16845386/2^28` | `16845813/2^28` | 427 | 386 | 41 | 0 | 19.26 | 19 | 16 | kernel |
| 36 | none | `4312430100/2^36` | `4312433510/2^36` | 3410 | 3183 | 227 | 0 | 24.26 | 20 | 17 | kernel |
| 44 | none | `1103982166984/2^44` | `1103982199914/2^44` | 32930 | 28102 | 4820 | 8 | 28.99 | 28 | 25 | kernel, in `ChaitinDeep` |
| 28 | `deadFrom` | `16845386/2^28` | `16845813/2^28` | 427 | 386 | 41 | 0 | 19.26 | 19 | 16 | kernel |
| 44 | `deadFrom` | `1103982166984/2^44` | `1103982197781/2^44` | 30797 | 28102 | 2695 | 0 | 29.09 | 29 | 26 | kernel, in `ChaitinDeep` |
| 56 | `deadFrom` | `4521910968356973/2^56` | `4521910969422345/2^56` | 1065372 | 1033405 | 31967 | 0 | 35.98 | 31 | 28 | `native_decide`, at the tag `archive/deep-56-68` |
| 60 | `deadFrom` | `72350575494225995/2^60` | `72350575497274291/2^60` | 3048296 | 2764738 | 283554 | 4 | 38.46 | 37 | 34 | `native_decide`, at the tag `archive/deep-56-68` |
| 64 | `deadFrom` | `1157609207911756409/2^64` | `1157609207923700372/2^64` | 11943963 | 11199912 | 743983 | 68 | 40.49 | 39 | 36 | `native_decide`, at the tag `archive/deep-56-68` |
| 68 | `deadFrom` | `18521747326599182355/2^68` | `18521747326633518565/2^68` | 34336210 | 30497784 | 3837310 | 1116 | 42.97 | 42 | 39 | `native_decide`, at the tag `archive/deep-56-68` |

The combined explorer with both thresholds `0` walks every word of at most `R` bits with every
bound (see **The combined explorer** below). Its certificates in `Examples` and `BestExamples`,
checked by `native_decide`:

| depth | certificate | lower bound | upper bound | gap | precision | fixed bits | significant |
|---|---|---|---|---|---|---|---|
| 28 | `omega2_bounds_28` | `16845430/2^28` | `16845432/2^28` | 2 | 27.00 | 24 | 21 |
| 36 | `omega2_bounds_36` | `4312430349/2^36` | `4312430353/2^36` | 4 | 34.00 | 31 | 28 |
| 44 | `omega2_bounds_44` | `1103982169995/2^44` | `1103982170030/2^44` | 35 | 38.87 | 38 | 35 |
| 48 | `omega2_bounds_48` | `17663714720222/2^48` | `17663714720434/2^48` | 212 | 40.27 | 38 | 35 |
| 52 | `omega2_bounds_52` | `282619435525325/2^52` | `282619435525667/2^52` | 342 | 43.58 | 42 | 39 |
| 56 | `omega2_bounds_56` | `4521910968407822/2^56` | `4521910968410092/2^56` | 2270 | 44.85 | 44 | 41 |

`Ω2pre_of_bounds` (`Chaitin/U2/Digits.lean`) turns bounds `lo/2^r ≤ Ω_U2 ≤ hi/2^r` with
`lo / 2^(r-k) = hi / 2^(r-k) = N` into `Ω2pre k = numeral k N`, the first `k` bits of Ω_U2
(`Ω2pre`, also in `Digits`); `hi / 2^(r-k) = N` gives
`hi < (N+1)·2^(r-k)`, so the top endpoint cannot carry into bit `k`. `Examples` applies it to
the kernel-checked `omega2_bounds_plain_36` (`omega2_pre_20`, 20 bits) and to `omega2_bounds_56`
(`omega2_pre_38`, 38 bits).
The paper claims 40 exact bits, `0001000000010000101001110111000011111010` (§6, from its upper
bound at 85 bits and lower bound at 84, without a proof of non-halting); the 44 bits of
`omega2_bounds_56` and the 53 bits of the `u2-run 72` bounds agree with all 40,
and our lower bound at depth 56 equals the paper's `Ω^56_{U2}` digit for digit. The open text at
depth 60, 2764738 at full weight, equals the paper's `N_60`.

**Resumed data runs.** `exploreData` (`Chaitin/U2/Best.lean`) continues a run from the
configuration at which it read past its data, with Brent's cycle detection (Brent 1980) in the
same state (`brentS`), instead of running it again from the start for each longer data prefix.
`RunAt` (`Chaitin/U2/Bounds.lean`) says that the resumed state is the run on the longer data.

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

The combined explorer takes a check `chk : TextCheck` (`PState → Bool`) at each text child: a
child it accepts adds nothing and is not walked. Any check with `TextCheck.Sound chk` (no word
through an accepted state halts) is sound; the default `textCheck` (`textCheck_sound`) runs
`textDead` (cap 8, budget 2000) only where an instruction was just finished
(`PState.atBoundary`). The verdict depends only on the finished code, so this loses nothing
against checking every state, and up to depth 60 caps of 8 and 64 prove the same. A concrete run
of the finished code adds nothing either: with exact values the abstract search follows it, and
raising the cap to 1000 changes nothing at depth 52. Caching by the finished code helps only
among siblings: the text determines the finished code, except that the four opcodes after a state
finish the same instruction, so one verdict could serve all four. The check removes text without
changing the lower bound: the complete programs below dead text are already settled by
`deadFrom`.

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
the case `hi = 0`. The combined explorer charges its data leaves with these bounds, one table per
program (`chargerTable`); they also settle the runs still going after `fuel` steps with all data
read.

**Lower bound on open text.** With the data-mode bounds, the open text is nearly all of the
gap, and most of it is real halting mass, not slack in the potential. `lake exe omega
u2-headroom r extra` (untrusted) explores each open text leaf of the walk to depth `r` to
`extra` more depth and compares the charge with the interval on the mass below it: the mass is
94% of the charge at depth 36, 92% at 44, 86% at 48, 88–90% at 52 and 78–83% at 56, spread evenly
over the parser keys. So a sharper potential could remove at most 6% to 22% of the open text,
about a third of a bit. `lake exe omega u2-hfrac L extra` gives the same picture for complete
texts: 85% to 100% of the mass of the complete texts of each length up to 12 symbols halts.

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
`potLo = qOf · F / potD`, added to the lower bound by the combined explorer. Almost all of the
extra time is `dataLo` on the programs `Q` with an `=` after their first read. What the lower
bound misses is the text inside an unfinished `=` (no lower bound there) and the completions
through `=`.

**The combined explorer.** `exploreText` (`Chaitin/U2/Best.lean`) walks the text with thresholds
on what a leaf leaves open, in units of `2^{-R}` for a maximum depth `R`. A text prefix with `b`
bits left and parser state `s` is split into its 16 symbols when `b ≥ 4` and its potential
`2^b · pot s` is at least `E`, and is otherwise a leaf charged `2^b · pot s` above and
`2^b · potL s` below. A text child on which the text check holds adds nothing and is not walked.
Below each complete program, `exploreData` walks the data with `deadFrom` and resumed runs,
and a leaf charge that keeps a state per program: a `Charger α` builds a state at
the first configuration of a complete program whose run has read all its data, and
`charge P x c` gives the bounds at `c`, if it has them, and the state for the data bits below
`c`. `chargerTable` builds `dataBound`'s table there once per program, and a new one below a
configuration the table does not have. A data node is split into its two bits when its interval
is wider than one unit and its width `2^b · (hi - lo)` is at least `Ed`. The default lower
potential is `potLo` (see **Lower bound on open text** above); `exploreTextQ` keeps `qOf` of the
finished code down the tree; both are `exploreTextWith`, and `exploreTextQ_sound` proves the
cached one sound with `potLo`. The
text threshold looks at `pot` alone.

A charger is sound when an invariant on its states holds for every state it builds, is kept by
every charge, and makes every bound it gives on `potD` times the halting mass `hmass P c` hold at
every reachable configuration with all its data read (`Charger.Sound`; `BTable.Sound` for
`chargerTable`). `omega2_bounds_with` gives
bounds on `Ω_U2` for any sound text check, sound charger, potential that bounds open text from
above and lower potential that bounds it from below (`PotUpper`, `PotLower`; `tailOf_ge_potLo`
for `potLo`);
`omega2_bounds` is the default instance `u2Bounds fuel R E Ed` (`deadFrom`,
`textCheck`, `chargerTable dbDefault`, `u2Pot`, `potLo`), and `omega2_bounds_jobs` the same
for its job values `u2JobVal` of any frontier (`u2ChunkSum`, `u2JobsFrom_step`).
`BestExamples` has certificates at depths 36, 44 and 48.

`lake exe omega u2-best R [t] [td] [fuel]` (also `u2-bounds`, `bounds`; `t` is `R` and `td` is
`0` by default) stops text whose open mass is below `2^{-t}` and data below `2^{-td}`
(`E = u2Thresh R t = 2^{R+32-t}`, `Ed = u2Thresh R td`); with `td = 0` no data bits are walked,
and every complete program is charged by `dataBound`. The data bounds
are nearly exact, so a data node almost never needs splitting: `td` changes nothing between `0`
and `R` (at depth 64 the tally is the same for every `td` from 0 to 64). The potential is close to
a fixed point, so a text prefix cut early is charged about what its children would be. Text cut
below depth `R` loses about as much as text depth `R - 4` would (`68 66 0` gives the bounds of
depth 64 at about that work), so the best setting is a uniform text depth, `t = R`, with
`td = 0`. The text check removes text without changing `lo`, and the lower bound on open text
then raises `lo` without changing `hi`. The precision columns are those of the explorer with the
data-mode bounds but neither the text check nor the lower bound (`u2-bounds-b R … 0`, at tag
`archive/explorers-v1`), of `u2-best R R 0` without the lower bound (`potL = 0`, also at that tag) and with it
(`u2Bounds`), and the time ratio is that of `u2-best R R 0` and of `u2-run R` with the lower
bound to without:

| `R` | precision: data-mode bounds only → without → with | gap without, with | fixed bits (without, with) | time ratio (`u2-best`, `u2-run`) |
|---|---|---|---|---|
| 60 | 44.69 → 44.85 → 48.15 | 36330, 3695 / 2^60 | 44, 45 | 1.5, 1.8 |
| 64 | 45.98 → 46.24 → 49.51 | 222143, 23058 / 2^64 | 46, 49 | 1.5, 1.7 |
| 68 | 49.17 → 49.37 → 52.60 | 405623, 43371 / 2^68 | 48, 52 | 1.8, 2.1 |
| 72 | 50.43 → 50.74 → 53.82 | 2519995, 296836 / 2^72 | 49, 53 | 1.8, 2.0 |
| 76 | – → 53.68 → – | 5249166 / 2^76, – | 52, – | – |

The lower bound gains 3.1 to 3.3 of precision for 1.5 to 2.1 times the time, where one more
depth gains about 0.8 for 1.5 to 2 times: depth 72 with it is more precise than depth 76 without
it, at about a fifth of the time. Depth 72 without it was the chunked certificate
`omega2_bounds_B72T72D0` (at the tag `archive/explorers-v1`). Depth 76 without it is a proved-program run (`u2-run 76`, below); with it,
the estimate from the time ratio at depth 72 is past the time limit for a run, so it was not
run.

**Proved-program runs.** `lake exe omega u2-run R [t] [td] [fuel] [target]` evaluates
`u2JobsFrom fuel E Ed R splits 0` in the compiled binary, with the jobs in parallel, and
prints its bounds and the call that `omega2_bounds_jobs` covers (`t` is `R` and `td` is `0`
by default). `runSplits R target` refines
the text level by level until there are at least `target` jobs (default 4096, faster than 300 and 1024 at depths 68 and 72). A child on which
the text check holds gives no job (`frontier chk`), as the explorer drops it, so any splits give
exactly the bounds of `u2-best R t td`: at depths 60 and 64, 432 and 11060 jobs give the bounds of
`u2-best`, and `CliTests` checks it at depth 40. At depth 72 it gives the headline bounds,
precision 53.82; without the lower bound on open text it reproduced `omega2_bounds_B72T72D0`
exactly.

**Chunked certificates.** `lake exe omega u2-chunks-best R t td root [slices] [fuel] [module]`
writes the certificate `<module>.B<R>T<t>D<td>` (`module` is `Chaitin.U2.Chunks` by default, the
target `ChaitinChunks`, not in the default build) as modules under the package root `root`:
`Jobs.lean` holds the settings, the cuts, the thresholds `E` and `Ed` and the frontier, the text
prefixes that are split into their children (first uniformly, then wherever a job's cost, the
nodes its value visits with 8 fewer text bits, exceeds a quarter of a slice's share, so the same
arguments give the same files), and each slice module `C<i>` is one line,
`u2_slice% chunk : u2ChunkSum … a n`, which computes the slice's value once when the module is
built (see [How results are trusted](#how-results-are-trusted)). The generator computes no
value. The jobs are cut into `slices` slices of similar cost, or with `slices = 0` (the default)
into enough slices that each one's predicted time on one core is about a minute; the prediction
(untrusted) is the time of the jobs with 8 fewer text bits times the growth of their cost from 16
to 8 fewer bits. The top module's `u2_total%` reads the slices' statements, adds their values,
proves the total with `u2JobsFrom_step` and `u2JobsFrom_of_length` and the bounds with
`omega2_bounds_jobs` (any frontier gives sound bounds, `frontier_bounds`), and prints the
bounds; a `#guard_msgs` check on `#print axioms` then requires exactly the standard axioms, the
`native_decide` axiom of the number of jobs and one `u2_slice%` axiom per slice. `lake build`
builds the slices in parallel and keeps each finished one in its `.olean`, so a build that is
interrupted, or that follows a run of the generator adding slices, computes only the slices that
are missing. Running the generator again with the same arguments keeps the frontier and the cuts
and rewrites no unchanged file. `Chaitin.U2.ChunksTest.B32T32D0` (written by
`omega u2-chunks-best 32 32 0 . 3 1000 Chaitin.U2.ChunksTest`) is built by `lake build`, and
`CliTests` checks that its files are what the templates (`Chaitin/U2/ChunkGen.lean`) write now
and that its bounds are those of `omega u2-run 32`.

**Estimates.** `lake exe omega u2-estimate-best R [t] [td] [samples] [threads] [fuel]` predicts
what `u2-chunks-best R t td` would cost and give, without running it. It builds a frontier the
way `u2-chunks-best` does, finer (so that the sample has more jobs) and with each job's cost
timed, runs every job with 8 fewer text bits (with 68 text bits above `R = 76`), sorts the jobs
into 8 strata by that time and runs a seeded random sample of each stratum (default 256 jobs, under a
time limit) at full depth. It prints the estimated CPU and wall time with 95% intervals, the
estimated gap and its split (the width of the data leaves counts as open text), a lower bound on
`lo` that is exact (the halting mass with fewer text bits, scaled) plus a sampled increment, and
the precision, about `R − log2 gap`, and the number of slices of about a minute of one core for
`u2-chunks-best`. Runs still going when time is up count at their elapsed
time, and the output then marks the times as lower bounds. Every phase stops starting runs at
its deadline and the command stops within 3 minutes, with exit status 1 when sampled runs were
still going. It is untrusted: timings and
sampling, not a proof.

**Comparing configurations.** `lake exe omega u2-compare R A B [samples] [seed] [budget] [full]
[threads]` tests an optimization at a depth too deep to run in full. It runs one seeded random
sample of the jobs at depth `R` under two configurations of the job value and estimates, with 95%
intervals, the total gap under each, the precision difference `B − A`, the CPU-time ratio `B / A`
and the difference of `lo`. Both configurations run on the same jobs, so the differences and
ratios come from paired values per job, which cancels most of the sampling noise. The frontier is
refined as for `u2-estimate-best`, with each job measured under both configurations with fewer
text bits (by nodes visited, so that it does not depend on the load); the jobs are stratified by
their shares of those nodes and of the two gaps, so that the few jobs that carry much of either
form small strata that the sample takes whole. Sampling stops when `budget` seconds (default 120,
at most 140) have passed, and the output says when that cut the sample short. With `full = 1`
(depth at most 62) it then runs every job under both and checks the intervals against the exact
totals. A configuration is a comma-separated list of names (`default`, the certificates' job
value; `nolow`, no lower bound on open text; `notext`, no text check; `nodata`, no `dataBound`,
so a read past the data counts its full weight; `nodead`, no dead check) and knobs `key=value`
(`t`, `td`, `fuel`, `dcap` and `dbudget` of the dead check, `tcap` and `tbudget` of the text
check, `dbcap`, `dbbudget`, `dblo` and `dbhi` of `dataBound`), applied in order to the default,
e.g. `notext,tcap=4`. A new variant is one line in `variants` in `Chaitin/U2/Compare.lean`. The
times are per run on `threads` threads (default all): with every core busy each run is slower,
by a factor that depends on the machine and its load, so the CPU times are above those of one
thread, but at depth 60 the ratio on all threads matched the one-thread ratio (`threads = 1`)
within its interval. Untrusted: sampling, not a proof.
At depths 56 to 60 (`full = 1`, four seeds each for `nolow`, `notext` and `nodata`) the
intervals of the gaps, the gap ratio and `lo` covered the exact totals in 168 of 180 cases, and
the precision difference was within 0.1 of the exact one. Against `default`, `nolow` loses 2.5
precision at depth 76 and 2.4 at depth 80 for less time, and `notext` 1.3 and 1.1
for more time: both optimizations pay off by far more than a depth step.

**Earlier explorers.** Before the combined explorer took all of their features as parameters,
each bound had its own explorer, removed since and kept at the tag `archive/explorers-v1`: the
potential on open text with a data margin `k` (the data of complete programs walked `k` bits past
the text), the text check, the data-mode bounds, the adaptive thresholds with the full-weight
leaf charge, and the lower bound on open text. Their results, as made by those explorers:

* The potential with `deadFrom` (`u2-bounds r` at that tag; `u2-bounds` now runs `u2-best`), in units of `2^{-r}`: gap 3069 at depth 44
  (precision 32.42, 32 fixed bits), 5615 at 48 (35.54), 26038 at 52 (37.33), 56553 at 56
  (40.21), 324136 at 60 (41.69), 1010448 at 64 (44.05), 4303179 at 68 (45.96), 16849873 at 72
  (47.99) and 91785149 / 2^76 at 76 (49.55); certified by `native_decide` at 44, 48 and 52.
  Against `deadFrom` alone the potential cut the open text by a factor of 75 at depth 44 and 66
  at depth 68, and left every lower bound unchanged. Without `deadFrom`, the gap at depth 52 was
  835185 (precision 32.33) and at depth 56 9769303 (32.78): the check removed 96% of the
  still-reading mass at depth 52 and over 99% at depth 56, and every undecided run up to
  depth 56. With the potential but without the data-mode bounds, most of what was left of the
  gap was complete programs still reading (89% at depth 68, 94% at depth 76).
* The data margin, gap in units of `2^{-r}` (precision):

  | text depth `r` | `k = 0` | `k = 4` | `k = 8` | `k = 12` | `k = 16` |
  |---|---|---|---|---|---|
  | 52 | 26038 (37.33) | 4426 (39.89) | 3901 (40.07) | – | 3791 (40.11) |
  | 60 | 324136 (41.69) | 70311 (43.90) | 45301 (44.53) | 42493 (44.63) | 41306 (44.67) |
  | 68 | 4303179 (45.96) | 1132718 (47.89) | 675210 (48.64) | – | – |
  | 72 | 16849873 (47.99) | 6534931 (49.36) | – | – | – |

  The certificate `omega2_bounds_D72K4` (text depth 72, data to 76 bits, chunked in 16 slices)
  had `4741567315610379263291/2^76 ≤ Ω_U2 ≤ 4741567315610483822178/2^76`, precision 49.36, and
  fixed 48 bits (`omega2_pre_48`); `omega2_bounds_52_k4` (data to 56 bits) fixed 38. Both are at
  the tag `archive/explorers-v1`.
* The text check, with the potential (`u2-bounds-x`): open text −7.8% at depth 52, −13.9% at 56
  and −10.5% at 60, text states walked −11% to −14%, precision 37.33 → 37.35, 40.21 → 40.30 and
  41.69 → 41.71.
* The data-mode bounds, with the potential (`u2-bounds-b`), gap (precision): 3778 / 2^52
  (40.12), 24587 / 2^56 (41.41), 40583 / 2^60 (44.69), 266465 / 2^64 (45.98) and
  466600 / 2^68 (49.17); at depth 44 the gap dropped from 3069 to 374 (precision 35.45). What
  was left was almost all open text (40578 of the 40583 at depth 60). The results did not change
  for caps from 16 to 256, budgets from 200 to 5000, rounds from 50 to 400 at depth 60.
* The lower bound on open text added to those (`u2-bounds-l`): precision 40.12 → 42.69 at depth
  52, 41.41 → 43.53 at 56, 44.69 → 47.04 at 60 and 45.98 → 47.96 at 64, for 1.6 to 2 times the
  time, worth about 2.5 to 3 depths for the cost of one.
* The adaptive thresholds with the full-weight charge (`u2-adaptive R t td`) gave the bounds of
  text depth `t` to one unit of `2^{-R}` while visiting a fraction of the text tree (2389338
  text nodes against 4213130 for `R, t, td = 64, 60, 64`), with the same precision at equal work,
  since the data nodes were most of the work.

### U2 is universal

`Chaitin.U2.Universal` proves U2 universal, with only `propext`, `Classical.choice` and `Quot.sound`:

* `U2_turing_universal`: every partial computable `g : ℕ →. ℕ` has a U2 text `t` with
  `Uf (t.toBits ++ encIn n) = g n`, register `a` holding `outVal (g n)` at the `%`
  (`U2_turing_haltsWith`).
* `U2_ait_universal`: every partial computable `C` with a prefix-free domain has a U2 text `σ`
  with `Uf (σ.toBits ++ x) = C x` for all `x` (`U2_ait_haltsWith` with registers), so
  `K_invariance` gives `K Uf y ≤ K C y + 4·|σ|`.

`Uf` reads its output register through the compiler's base-128 decoder `outDec`, so universality
and `K Uf` are relative to that decoder, while `Ω_U2` depends only on the domain of U2.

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
read with floors. U2 is an optimal machine (`IsOptimal`, `U2_universal`): `Uf_partrec`
(from `decode`, `step` and `run` being primitive recursive), `halts_prefixFree` and
`K_invariance`. Every optimal machine has halting probability below `1`
(`IsOptimal.omega_lt_one`: if `Ω = 1`, the search behind Chaitin's bound, run on the
`(m + 1)`-bit words `1ᵐ0`, would output numbers of complexity at least `2^{m+1}`); for U2 this is
also `omega2_lt_one` directly, from `omega2_le_half` (no word starting with the bit `0` is a
program, so `Ω_U2 ≤ 1/2`). Tests are measured with `coverMeasure`, the weight of the minimal words of a
level; `coverMeasure_eq` proves it equals the measure, under Mathlib's product of fair coins
`Measure.infinitePi`, of the sequences with a prefix in that level. The general theorems then give `chaitin : ∃ c, ∀ n, n ≤ K Uf (encode (Ω2pre n)) + c`
(Chaitin 1975), `kraft_chaitin` (Chaitin 1975) and `mlRandom_of_K` (Schnorr's direction of the
Levin–Schnorr theorem: Levin 1973, Schnorr 1973, Chaitin 1975) for U2. All use only `propext`, `Classical.choice` and
`Quot.sound`.

## Next steps

* Ω_U2: with the data-mode bounds and the lower bound on open text in the combined explorer,
  what is left is mostly the open text below an unfinished `=`, and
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
  detection in `brentS` (`Chaitin/U2/Explore.lean`).
* **Mathlib.** The mathlib Community, *The Lean Mathematical Library*, Proceedings of the 9th ACM
  SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), 367–381,
  [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824);
  <https://github.com/leanprover-community/mathlib4> (here `v4.36.0`). The universality proofs
  build on `Turing.PartrecToTM2` (`Mathlib.Computability.TuringMachine.ToPartrec`) and
  `Turing.TM2` (`Mathlib.Computability.TuringMachine.StackTuringMachine`).
