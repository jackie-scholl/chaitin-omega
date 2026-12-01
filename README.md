# Chaitin's Ω in Lean

Lean 4 + Mathlib proofs about the halting probability `Ω_U2` of the register machine U2 of
Calude & Dinneen, *Exact Approximations of Omega Numbers* (IJBC 17(6), 2007; CDMTCS report 293;
see [References](#references)). They got 40 bits of `Ω_U2` from all programs of up to 84 bits,
without a proof of non-halting.

* **Bounds on `Ω_U2` to precision 53.96**:
  `296347957225654340029/2^72 ≤ Ω_U2 ≤ 296347957225654609479/2^72`.
  They come from `omega u2-run 72`, the compiled run of a function whose output Lean proves to
  bound `Ω_U2` (`Ω_U2_bounds_jobs`); the run is recorded in
  [`docs/runs/u2-run-72.txt`](docs/runs/u2-run-72.txt). Precision is `-log2(hi - lo)`, the width
  of the interval in bits. The interval fixes the first 53 bits (50 significant):
  `0.00010000000100001010011101110000111110100101101111001`, which are the first bits of `Ω_U2`
  by `bitString_binPrefix_Ω_U2_jobs`. They begin with all 40 bits the paper claims.
* **Certificates** (Lean theorems) go to depth 56: `Ω_U2_bounds_56` has precision 44.85 and
  fixes 44 bits (41 significant). `Ω_U2_pre_44` states those 44 bits as a theorem about
  `binPrefix Ω_U2 44`, and `Ω_U2_pre_40` states that the first 40 are the 40 the paper claims.
  The certificates checked by the kernel alone (no `native_decide`) go to depth 44 and fix 29
  bits (`Ω_U2_bounds_plain_44_dead`).
* **The halting counts match Table 2** of the paper at every length up to 61 bits
  (`halts_counts_61`), and are exact up to 75 bits (`omega u2-table 75`, by `countU2_halts`,
  recorded in [`docs/runs/u2-table-75.txt`](docs/runs/u2-table-75.txt)).
* **U2 is universal**, both as a Turing machine (`Universal.turing_universal`) and as a
  prefix-free machine (`Universal.ait_universal`, with `Universal.K_invariance`), so `Ω_U2` is a
  Chaitin Ω.
* **`Ω_U2` is Martin-Löf random** (`Chaitin.U2.mlRandom_binBit_Ω_U2`; Martin-Löf 1966). On the
  way it satisfies Chaitin's bound `K(Ω↾n) ≥ n − c` (`exists_le_K_binPrefix_Ω_U2_add`; Chaitin
  1975), and it is irrational (`Ω_U2_irrational`).
* **The bits of `Ω_U2` decide halting**: its first `n` bits decide halting on every word shorter
  than `n` (`exists_partrec_halts_binPrefix_Ω_U2`), so halting on U2 is computable from them
  (`exists_computableIn_halts_binBit_Ω_U2`).
* **`Ω_U2` is left-c.e.**: a computable increasing sequence of dyadic rationals converges to it
  (`exists_computable_tendsto_Ω_U2`).

To audit the statements, read `Challenge.lean` and the modules in `Challenge/`. They import
Mathlib and nothing of the project, define what the statements use from scratch, and state each
headline theorem with `sorry`. `lake comparator` checks that the project proves exactly these
statements. The end of `Challenge.lean` restates some of them with the definitions unfolded, and
`Statements.lean`, the module checked against it, pins the axioms of each theorem.

The approach follows the BB(5)/BB(6) proofs: executable deciders with soundness proofs, run by
`decide`/`native_decide` or as proved programs, with hand proofs for programs the deciders can't
settle. None has been needed: the explorer bounds every finished program it reaches, at full
weight if need be.

## Results

* [`docs/TRUST.md`](docs/TRUST.md): how results are trusted. Proved functions, certificates and
  proved-program runs, the run cache, `#u2_recheck`, the independent kernel `nanoda`, and what
  `lake comparator` checks and what it doesn't.
* [`docs/RESULTS.md`](docs/RESULTS.md): the results. The machine U2 and the decisions taken
  where the paper leaves points open; halting counts and Table 2; the certified bounds and the
  explorers behind them; proved-program runs, chunked certificates and the diagnostic commands;
  universality; randomness.
* [`docs/runs/`](docs/runs/): the recorded output of the `omega` runs that results rely on, each
  with its command, theorem and Lean version. `ChaitinFileTest/Readme.lean` checks that the
  numbers in these documents match them.
* [`docs/HISTORY.md`](docs/HISTORY.md): results that exist only at archive tags (deeper plain
  certificates, earlier chunked certificates and explorers, the earlier machine `U`).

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
* `ChaitinReadme`: `ChaitinFileTest/Readme.lean`, the check of the numbers in `README.md` and
  `docs/`, rerun whenever one of them changes.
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
lake exe omega u2-study 40 1 0 16   # how much of the open text charge is real mass (untrusted)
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
* `Certificates/`: the certificates (`KernelExamples`, `Examples`, `BestExamples`, `Paper`), in
  `Certificates/Deep/` those of `ChaitinDeep`, and in `Certificates/Chunks/` the chunked ones that
  `omega u2-chunks-best` writes (`ChaitinChunks`).
* `Statements.lean`: the solution of `lake comparator`, with the axioms of its theorems pinned.
* `Challenge.lean`, `Challenge/`, `comparator.json`: the headline statements over Mathlib alone,
  and the configuration of `lake comparator`; `ComparatorTest.lean` and `ComparatorCases/`: its
  tests.
* `ChaitinTest/`: the tests, with their helpers in `ChaitinTest/Helpers.lean` and the small
  chunked certificate in `ChaitinTest/Chunks/`.
* `ChaitinFileTest/`: the tests that read `lakefile.toml`, `README.md` and `docs/`, each a
  library of its own.
* `docs/`: how results are trusted, the results, their history, and in `docs/runs/` the
  recorded `omega` runs.
* `Main.lean`: the `omega` executable.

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
  (December 2001), <https://hdl.handle.net/2292/3675>. The machine `U` (see
  [`docs/HISTORY.md`](docs/HISTORY.md)).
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
