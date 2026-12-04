# Chaitin's Ω in Lean

Lean 4 + Mathlib proofs about the halting probability `Ω_U2` of the register machine U2 of
Calude & Dinneen, *Exact Approximations of Omega Numbers* (IJBC 17(6), 2007; CDMTCS report 293;
see [References](#references)). They got 40 bits of `Ω_U2` from all programs of up to 84 bits,
without a proof of non-halting. The paper's other machine, U16 of its §5 (data in base 16, for
which it computes 43 bits of its Ω), is not formalized: only U2 and its results (§6) are reproduced here.

* **Bounds on `Ω_U2` to precision 60.11**:
  `75865077049767550130681/2^80 ≤ Ω_U2 ≤ 75865077049767551104273/2^80`.
  They come from `omega u2-run 80`, the compiled run of a function whose output Lean proves to
  bound `Ω_U2` (`Ω_U2_bounds_jobs`); the run is recorded in
  [`docs/runs/u2-run-80.txt`](docs/runs/u2-run-80.txt). Precision is `-log2(hi - lo)`, the width
  of the interval in bits. The interval fixes the first 58 bits (55 significant):
  `0.0001000000010000101001110111000011111010010110111100101010`, which are the first bits of `Ω_U2`
  by `bitString_binPrefix_Ω_U2_jobs`. They begin with all 40 bits the paper claims.
* **Certificates** (Lean theorems) go to depth 60: `Ω_U2_bounds_run_60`, the bounds of
  `omega u2-run 60`, has precision 49.28 and fixes 49 bits (46 significant). `Ω_U2_pre_49` states
  the first 49 as a theorem about `binPrefix Ω_U2 49`, and `Ω_U2_pre_40` states that the first 40
  are the 40 the paper claims (from `Ω_U2_bounds_44`). `paper_bounds` proves the paper's final
  interval, its lower bound at 84 bits and upper bound at 85.
  The certificates checked by the kernel alone (no `native_decide`) go to depth 44 and fix 29
  bits (`Ω_U2_bounds_plain_44_dead`).
* **The halting counts match Table 2** of the paper at every length up to 61 bits
  (`halts_counts_61`), and are exact up to 75 bits (`omega u2-table 75`, by `countU2_halts`,
  recorded in [`docs/runs/u2-table-75.txt`](docs/runs/u2-table-75.txt)).
* **U2 is universal**, both as a Turing machine (`Universal.turing_universal`) and as a
  prefix-free machine (`Universal.ait_universal`, with `Universal.K_invariance`), so `Ω_U2` is a
  Chaitin Ω. Halting on U2 is c.e. (`halts_re`) but undecidable (`halting_problem`), and no
  computable function of the length bounds halting times (`not_computable_halting_time_bound`).
* **`Ω_U2` is Martin-Löf random** (`Chaitin.U2.mlRandom_binBit_Ω_U2`; Martin-Löf 1966). On the
  way it satisfies Chaitin's bound `K(Ω↾n) ≥ n − c` (`exists_le_K_binPrefix_Ω_U2_add`; Chaitin
  1975), and it is irrational (`Ω_U2_irrational`). As in the paper's Theorem 3 (a sound ZFC
  determines only finitely many bits of `Ω`), every c.e. set of correct facts about its bits is
  finite (`finite_of_re_binBit_Ω_U2`, from `MLRandom.finite_of_re`).
* **The bits of `Ω_U2` decide halting**: its first `n` bits decide halting on every word shorter
  than `n` (`exists_partrec_halts_binPrefix_Ω_U2`), so halting on U2 is computable from them
  (`exists_computableIn_halts_binBit_Ω_U2`).
* **`Ω_U2` is left-c.e.**: a computable increasing sequence of dyadic rationals converges to it
  (`exists_computable_tendsto_Ω_U2`), but no computable modulus says how fast
  (`not_exists_computable_modulus_Ω_U2`).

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
  with its command, theorem, Lean version and the commit `omega` was built from.
  `ChaitinFileTest/Readme.lean` checks that the numbers in these documents match them. CI reruns
  `u2-run 40` on every push and compares its output with `u2-run-40.txt`; the deeper runs are
  too slow for CI, so they are rerun and refreshed when the explorer or the job value changes.
* [`docs/HISTORY.md`](docs/HISTORY.md): results that exist only at archive tags or earlier
  commits (deeper plain certificates, earlier chunked certificates, explorers and runs, the
  earlier machine `U`), and the work measured and rejected.

## Reproduce the paper

From the repository root, with elan installed (if `~/.elan/bin` is not on `PATH`, run
`export PATH=$HOME/.elan/bin:$PATH` first):

```
lake exe cache get                        # Mathlib's compiled files, once
lake build                                # checks Certificates/Paper.lean among the rest
lake exe omega u2-table 61                # the halting counts up to 61 bits, next to Table 2
lake exe omega u2-run 40                  # proved bounds at depth 40
lake comparator --inadvisably-no-sandbox  # the statements against Challenge.lean (macOS)
```

`lake build` checks `halts_counts_61` (Table 2 up to 61 bits), `paper_partial_sums` (the partial
sums of §6), `Ω_U2_pre_40` (the paper's 40 bits), `paper_upper_bound` (its final upper bound, at
85 bits), `paper_lower_bound` (its final lower bound, at 84 bits, from the bounds of
`omega u2-run 60`) and `paper_bounds` (both; see
[`docs/RESULTS.md`](docs/RESULTS.md#fixed-bits)). `u2-table 61` prints the same counts as a
proved-program run, and `u2-run 40` prints bounds whose 31 fixed bits match the paper's; its
output is [`docs/runs/u2-run-40.txt`](docs/runs/u2-run-40.txt). On Linux, `lake comparator`
runs sandboxed by bubblewrap and needs no flag. It reads `comparator.json` from the current
directory, so with `lake --dir DIR` add `--config DIR/comparator.json`, with `DIR` an absolute
path.

## Building

The toolchain, the version in `lean-toolchain`, comes from elan; Mathlib's version is the `rev`
in `lakefile.toml`. Before the first build, fetch Mathlib's compiled files with
`lake exe cache get`, or `lake build` compiles all of Mathlib.

Quick commands, at small depths or sampled:

```
lake build                          # the libraries, the certificates and omega
lake test                           # the tests
lake lint                           # Batteries' linters
lake build ComparatorTest           # the statements against Challenge.lean, by lake comparator
lake exe omega help                 # the commands, with their arguments and defaults
lake exe omega u2-table 40          # halting counts of U2 per length, next to the paper's Table 2
lake exe omega u2-best 40           # the combined explorer: every bound at once, depth ≤ 40
lake exe omega u2-run 40            # the proved bounds function at depth 40, jobs in parallel
lake exe omega u2-study 40 --extra 16  # how much of the open text charge is real mass (untrusted)
lake exe omega u2-estimate-best 72  # estimated cost and gap at depth 72 (untrusted)
lake exe omega u2-compare 76 default nolow  # one optimization against the default, sampled
lake exe omega u2-deepen --from 32 --to 44 --store .lake/store32  # deepen a fixed partition
lake exe omega u2-seal --store .lake/store32  # its proved bounds; the store's are untrusted
lake exe omega u2-store-status --store .lake/store32  # what the store holds
```

Deep commands; estimate them with `u2-estimate-best R t td` first:

```
lake exe omega u2-run 80                # the headline bounds
lake exe omega u2-deepen --to 80        # from 60 by 4, resumable; without --to until stopped (Ctrl-C releases its claims)
lake exe omega u2-best 68               # the combined explorer at depth 68
lake exe omega u2-chunks-best 72       # a chunked certificate, then
                                        #   lake build Certificates.Chunks.B72T72D0.Total
lake build ChaitinDeep                  # the kernel-checked certificates at depth 44
```

## Layout

The libraries and the executable are declared in `lakefile.toml`; `lake build` builds the first
five below, `lake test` builds `ChaitinTest` and the libraries it needs, and `lake lint` runs
Batteries' environment linters (`runLinter`) on the library and the `omega` commands. Each
module's docstring describes it. As in Mathlib (`Mathlib/`, `MathlibTest/`, `Archive/`), the
library is in `Chaitin/` and the rest is outside it. `ChaitinFileTest/Modules.lean` checks that
every module in the tree belongs to one of them.

* `Chaitin` (root `Chaitin.lean`): the theory and the explorers.
  * `Chaitin/Computability/`: the theory that does not depend on the machine: Kraft's
    inequality, prefix complexity, optimal machines, Martin-Löf tests and randomness.
  * `Chaitin/Compile/`: the machine-independent compiler pieces: TM2 stacks as numbers and the
    layout of Mathlib's `PartrecToTM2` machine.
  * `Chaitin/U2/`: the machine U2, its halting counts, `Ω_U2`, and the explorers that bound it
    with their soundness proofs; `Chaitin/U2/Universal/`: universality of U2;
    `Chaitin/U2/Random/`: randomness of `Ω_U2`.
  * `ChaitinCore`, a sub-library: U2's Mathlib-free computational core, compiled to native
    code.

  `Chaitin.lean` does not import the modules of the `omega` commands (`Chaitin.U2.Commands`, which
  joins their tables, and the modules it imports, such as `Cli`, `Frontier` and `Run` of `u2-run`,
  `Store`, `Deepen` and `LeafSample` of `u2-deepen` and `u2-seal`, `Estimate`, `Compare`, `Study` and `Gap`), nor those of `ChaitinCert`: they are in
  `Chaitin/U2/` but built through `omega` and `ChaitinCert`. The proved run, `ParRun`, is in `Chaitin`.
  `Chaitin/Cli.lean` (the argument parser, number formatting and a worker pool with a deadline)
  is imported by both; the fixed bits it prints are those of `Chaitin/Computability/Bits.lean`,
  in `Chaitin`.
* `ChaitinCert`: the commands of the chunked certificates (`u2_slice%`, an `unsafe` elaborator,
  and `u2_total%`) and the generator of their text (`SliceCmd`, `TotalCmd`, `ChunkGen`).
* `Certificates` (root `Certificates.lean`): the certificates in `Certificates/`
  (`KernelPlain`, `KernelExamples`, `Examples`, `BestExamples`, `Paper`, `Run40`, `Run60`), which
  import none of each other.
* `Statements`: `Statements.lean`, the solution of `lake comparator`: the proofs of the theorems
  of `comparator.json`, with their axioms pinned; rebuilt whenever `comparator.json` changes.
* `omega`: the executable (`Main.lean`).
* `ChaitinTest`: the tests in `ChaitinTest/`, with their helpers in `ChaitinTest/Helpers.lean`
  and the small chunked certificate in `ChaitinTest/Chunks/`, built by `lake test`, which also
  builds the libraries of `ChaitinFileTest/`, each of its own so that it reruns only when the
  files it reads change:
  * `ChaitinCoreTests`: `ChaitinFileTest/Core.lean`, the checks of the core, which read
    `lakefile.toml`;
  * `ChaitinReadme`, `ChaitinVersions` and `ChaitinCommandLines`: `ChaitinFileTest/Readme.lean`,
    `Versions.lean` and `CommandLines.lean`, the checks of the numbers, the versions and the
    command lines stated in `README.md`, `docs/` and the docstrings of `Chaitin/`, with their
    helpers in `ChaitinFileTest/DocText.lean` (`ChaitinDocText`);
  * `ChaitinChallengeCopies`: `ChaitinFileTest/Challenge.lean`, the check that the challenge's
    copies of U2 declare what the project declares;
  * `ChaitinModules`: `ChaitinFileTest/Modules.lean`, the check that every module belongs to a
    library or the executable.
* `Challenge`: `Challenge.lean` and `Challenge/`, the headline statements over Mathlib alone, and
  `comparator.json`, the configuration of `lake comparator`; not in the default build, as its
  proofs are `sorry`.
* `ComparatorTest`: `ComparatorTest.lean`, which runs the comparator on the challenge and on the
  cases of the library `ComparatorCases` (`ComparatorCases/`), which it must reject; not in the
  default build: `lake build ComparatorTest`.
* `ChaitinDeep`: the slow kernel-checked certificates at depth 44 in `Certificates/Deep/`, not
  in the default build.
* `ChaitinChunks`: the chunked certificates that `omega u2-chunks-best` writes on demand in
  `Certificates/Chunks/` (ignored by git; the one in the tree is the test
  `ChaitinTest.Chunks.B32T32D0`), not in the default build:
  `lake build Certificates.Chunks.B<R>T<t>D<td>.Total`.
* `docs/`: how results are trusted, the results, their history, and in `docs/runs/` the
  recorded `omega` runs.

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
  <https://github.com/leanprover-community/mathlib4> (at the `rev` in `lakefile.toml`). The
  universality proofs build on `Turing.PartrecToTM2` (`Mathlib.Computability.TuringMachine.ToPartrec`) and
  `Turing.TM2` (`Mathlib.Computability.TuringMachine.StackTuringMachine`).
