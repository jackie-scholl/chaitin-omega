# How results are trusted

Lean proves, for every depth and setting, that the bounds functions (`u2Bounds`, `u2JobsFrom`,
…) return a lower and an upper bound on `Ω_U2`. A result is one of two kinds:

* A **certificate** is a Lean theorem `lo/2^r ≤ Ω_U2 ≤ hi/2^r`. `native_decide` checks its
  computation, or the kernel does, for the plain certificates. For a chunked certificate, the
  `u2_slice%` command computes it. Chunked certificates are generated on demand by
  `omega u2-chunks-best`; the one in the tree is `ChaitinTest.Chunks.B32T32D0`.
* A **proved-program run** is the compiled `omega` binary evaluating the same proved function
  and printing its result (`omega u2-run R`). The output names the theorem it relies on. The
  runs that results rely on are recorded in [`runs/`](runs/), each with its command, theorem,
  Lean version and commit, and `ChaitinFileTest/Readme.lean` checks that the numbers stated in
  `README.md` and [`RESULTS.md`](RESULTS.md) match them. The check reads the recorded files; it
  does not run `omega`. CI reruns `u2-run 40` and compares its whole output with its record; the
  deeper records are refreshed by hand when the code they ran changes (see
  [`RESULTS.md`](RESULTS.md#proved-program-runs)).

## What the compiled code is trusted for

Both kinds trust the Lean compiler and runtime. `ChaitinFileTest/Core.lean` checks two things.
In U2's computational core (`ChaitinCore`) and in the modules a run goes through
(`Chaitin/U2/Run.lean`, `ParRun.lean`, `Frontier.lean`, `Cli.lean`, `Chaitin/Cli.lean` and
`Chaitin/Computability/Bits.lean`), no declaration is `partial`, `opaque` or `unsafe` or has
`implemented_by` or `extern`. Every core module that calls the dead check imports the proved
`@[csimp]` lemmas that replace it with faster code.

## How a run computes its bounds

A run computes `u2RunSliced` on its frontier and its cut into slices (`Chaitin/U2/ParRun.lean`,
in the library). It checks that the slices cut the jobs (`Tiles`) against `u2Jobs` itself, values
each slice with `u2SliceValue`, unless the cache gives its value, and sums the slices. A slice's
value orders its jobs heaviest first by their upper charge (`runOrder`), evaluates them in parallel
with `parMap` and sums them with `List.sum`.

* `parMap_eq` proves `parMap f l = l.map f` from Lean's logical model of tasks, in which
  `Task.spawn fn` is the task `⟨fn ()⟩` and `Task.get` its value. The runtime implements both
  natively, on its thread pool, and is trusted to agree with that model.
* The order changes no sum (`Tally.sum_perm`).
* `u2SliceValue_eq` proves that a slice's value equals its `u2ChunkSum`.
* The slices cut the jobs in order (`Tiles`), so their sum is `u2JobsFrom … 0`
  (`u2JobsFrom_tiles`). `u2RunValue_eq` proves the same of all the jobs at once.
* `u2RunSliced_eq` puts these together: when every value the cache gives is its slice's
  `u2ChunkSum`, the weights of `u2RunSliced` are `u2JobsFrom … 0`, and `Ω_U2_bounds_sliced`
  bounds `Ω_U2` by what `u2RunSliced` returns with no cached value.
* `u2RunSlicedOf_eq` proves that slice values computed in any order, each the cache's value of
  its slice or else its `u2SliceValueOf`, and summed with `u2RunSlicedOf`, are `u2RunSliced`;
  `u2RunSlicedOf_computed` is the case with no cache, where they are `u2RunSliced` with no cached
  value.
* The run computes `u2RunSliced` unfolded: it lists the jobs once, keeps the values that the
  cache gives, computes each missing slice's `u2SliceValueOf` in a task, a few at a time, each on
  a thread of its own, so as to store each finished slice in the cache, and sums the values with
  `u2RunSlicedOf`. Its frontier is `u2ChunkSplits` unfolded, `u2ChunkSplitsOf` of
  `u2ChunkFrontier` (`Chaitin/U2/Frontier.lean`), computed once; the cut, from measured costs,
  is untrusted but checked by `Tiles`. So the only untrusted input to a printed result is the
  cache: the plan (frontier and cut) and the slice values read from it.
* Each task values its own copy of its job (`freshJob`, equal to the job by `freshJob_of_mem`),
  so that no value is shared between threads.

The call that a run prints names `u2Thresh` and `u2ChunkSplits` of `Chaitin.U2`, so it
elaborates as printed (`Ω_U2_bounds_run_40`, in `Certificates/Run40.lean`, proves the one of
`u2-run 40`, and `Ω_U2_bounds_run_60`, in `Certificates/Run60.lean`, the one of `u2-run 60`). The
output also gives the Lean version. `lake comparator` checks the statements of
`u2RunValue_eq`, `u2SliceValue_eq`, `u2JobsFrom_tiles`, `u2RunSliced_eq` and
`Ω_U2_bounds_sliced`.

## The run cache

A run keeps its plan (the frontier and its cut) and each finished slice's tally in a cache (see
[`RESULTS.md`](RESULTS.md#proved-program-runs)). What is read from the cache is untrusted, and it
is the only untrusted input to a run's result. A run that used the cached plan or cached values
says so, and says that its bounds are those of the theorem only if the cached values are right. A
run that computed its plan and every slice prints the theorem's call as above. The recorded runs
in [`runs/`](runs/) use `--cache none`, so they computed every slice.

A slice or plan read from the cache may have been computed by another run sharing it, or by an
earlier build: the cache's subdirectory is named by a hash of the sources of the code the values
depend on (`Chaitin/U2/Run.lean` and every module it imports) and of the toolchain, so a value
from different code is not found, but nothing checks that a file was written by this code. A
claim file only decides which run computes a slice; it holds no value.

## The fact store and the seal

The bounds that `u2-store-status` prints, and the precision of those bounds that `u2-deepen`
prints, are untrusted: they add up what the store's logs say (see [`RESULTS.md`](RESULTS.md#deepening-a-fixed-partition)), and the output
says so. Each fact names the code key of its producer (a hash of `Chaitin/U2/Cells.lean` and of
every module it imports) and its settings, but nothing checks that a line was written by that
code: a line's check only catches damage. Facts of one cell that do not intersect mean that a
producer was unsound; they are reported and left out, and `u2-store-purge` drops the facts of a
code key.

`u2-seal` is a proved-program run. From the store it reads only the partition's splits and cells
and the settings of each cell's deepest fact, not their values. The partition of those splits and
cells is checked in the proof: `sealOf` sums only if the cells cover the frontier of the splits
with the current code (`Partition.Covers`, computed), and it recomputes every live cell's value at
its settings with the current code, so its sum is `Partition.coverValueAt` of the assignment
(`sealOf_eq`). So `Ω_U2_bounds_cover` proves the bounds it prints, whatever the store held, on the
partition and the assignment file that it names.

## Chunked certificates: `u2_slice%` and `u2_total%`

`u2_slice%` computes a slice of a chunked certificate once, while its module is built. It states
the slice's value with an auxiliary axiom of exactly that statement, as `native_decide` does. It
trusts what `native_decide` trusts, plus the conversion of the value to a term. `u2_total%` adds
the slices up in the kernel and adds no axiom. The module docstring of
`Chaitin/U2/SliceCmd.lean` gives the details. Both commands are in the library `ChaitinCert`,
outside `Chaitin`.

## Rechecking: `nanoda` and `#u2_recheck`

The toolchain's independent kernel `nanoda_bin` can recheck the theorems.
`lake env leanexport <module> -- <theorem> > t.ndjson` exports a theorem with everything it
depends on, Mathlib included. `nanoda_bin c.json` then checks it, where `c.json` gives
`"export_file_path": "t.ndjson"`, `"nat_extension": true` and `"permitted_axioms"`: `propext`,
`Classical.choice`, `Quot.sound` and a certificate's own `native_decide` and `u2_slice%` axioms.
It accepts those axioms without evaluating them. CI's `leanchecker` step
(`.github/workflows/ci.yml`, on pushes to `main` and on manual runs) replays in the toolchain's
`leanchecker`, Lean's kernel run again on the built `.olean`s, the declarations of each module of
`Chaitin/`, of `Certificates/` outside `Deep/` and `Chunks/`, of the tests and of
`Statements.lean`, except the modules whose name prefixes another's; it too accepts the axioms
without evaluating them.

An axiom named like a `u2_slice%` one could be written by hand. `#u2_recheck <theorem>` (in
`ChaitinCert`) guards against that:

* For each `…._native.u2_slice.ax_<k>` axiom the theorem depends on, it evaluates the slice
  again, and fails unless the axiom states exactly what `u2_slice%` would state.
* For each `…._native.native_decide.ax_<k>` axiom, it compiles and evaluates the term `e` again,
  and fails unless the axiom states `e = true` of a closed `e` that evaluates to `true`.
* It lists the other axioms, which it does not check.

`ChaitinTest/U2/Recheck.lean` runs it on `ChaitinTest.Chunks.B32T32D0`, `Ω_U2_bounds_28`,
`paper_partial_sums` (the axiom of `countU2_61`), `Ω_U2_pre_40` (the axiom of `Ω_U2_bounds_44`),
`paper_lower_bound` (the axiom of `Ω_U2_bounds_48`), `Ω_U2_bounds_56`, `Ω_U2_bounds_run_40` and `Ω_U2_bounds_run_60`, so `lake test` evaluates again
every `native_decide` axiom that `comparator.json` permits.

## The statements, checked from outside the project

A statement elaborated inside the project could be changed by a notation, macro, elaborator or
instance of the project. `Challenge.lean` cannot: it and `Challenge/` import Mathlib and nothing
of the project. `Challenge/Core.lean`, the machine, imports nothing at all, as `ChaitinCore`
imports no Mathlib, and neither does `Challenge/Bits.lean`, the fixed bits that `omega` prints.

They copy the definitions that the headline statements use, under the project's names: the
machine (`Chaitin/U2/Syntax.lean` and `Machine.lean`), `weight`, `tailOf`, `Halts`, `Ω_U2`,
`binBit`, `binPrefix`, `numeral`, `Uf`, `K`, `haltingProb`, `MLTest`, `coverMeasure`, `cantor`,
`encIn`, `Text.toBits`, `bitString`, `sharedBits`, `fixedBits`, …. Then they state the headline
theorems with `sorry`:

* the bounds: `Ω_U2_bounds_56`, `Ω_U2_bounds_plain_36`, `Ω_U2_bounds_run_40` (the bounds of the
  call that `omega u2-run 40` prints, which CI reruns), `Ω_U2_bounds_run_60` (those of
  `omega u2-run 60`), the soundness theorems `Ω_U2_bounds` and
  `Ω_U2_bounds_jobs`, `u2RunValue_eq`, `u2SliceValue_eq`, `u2JobsFrom_tiles`, `u2RunSliced_eq`
  and `Ω_U2_bounds_sliced`;
* the fixed bits that `omega` prints: `bitString_binPrefix_Ω_U2` for any bounds, and
  `bitString_binPrefix_Ω_U2_jobs` for the output of `u2JobsFrom`;
* the prefixes `Ω_U2_pre_49`, `Ω_U2_pre_44`, `Ω_U2_pre_40` and `Ω_U2_pre_27`;
* Table 2 up to 32 bits, checked by the kernel (`halts_table2_counts`, and the halting words of
  20, 24 and 28 bits: `halts_table2_20`, `halts_table2_24`, `halts_table2_28`), the counts of
  `countU2` (`countU2_halts`, `countU2_exactBelow`, `countU2_maxEqs`, `aDead_sound`), Table 2
  and the partial sums of §6 up to 61 bits (`halts_counts_61`,
  `paper_partial_sums`), and the final interval of §6 (`paper_upper_bound`, `paper_lower_bound`
  and both, `paper_bounds`), against the paper's data copied from `Chaitin/U2/Paper.lean`;
* `halts_prefixFree` and `Ω_U2_le_half`;
* the machine as a function: `dom_Uf`, `mem_Uf`, `haltingProb_Uf`;
* universality: `turing_universal`, `ait_universal`, `turing_universal_iff`,
  `ait_universal_iff`, `acceptable`, `K_invariance`, `Uf_isOptimal`;
* halting: `halts_re`, `halting_problem`, `not_computable_halting_time_bound`;
* randomness: `exists_le_K_binPrefix_Ω_U2_add`, `mlRandom_binBit_Ω_U2`,
  `mlRandom_binBit_Ω_U2_cantor`, `mlRandom_iff_K`, `coverMeasure_eq`, and the corollaries
  `Ω_U2_pos`, `binBit_Ω_U2_not_computable`, `Ω_U2_irrational`, `Ω_U2_ne_dyadic`,
  `eq_binBit_Ω_U2_of_bitsValue`, `finite_of_re_binBit_Ω_U2` and, for any random sequence,
  `MLRandom.finite_of_re`;
* halting from the bits of `Ω_U2`, and `Ω_U2` left-c.e. without a computable modulus:
  `exists_partrec_halts_binPrefix_Ω_U2`, `exists_computableIn_halts_binBit_Ω_U2`,
  `exists_computable_tendsto_Ω_U2`, `not_exists_computable_modulus_Ω_U2`;
* the machine-independent theorems for any optimal machine: `IsOptimal.haltingProb_lt_one`,
  `IsOptimal.exists_le_K_binPrefix_add`, `IsOptimal.mlRandom_iff_K`,
  `IsOptimal.haltingProb_mlRandom`, `IsOptimal.exists_partrec_halts_binPrefix`,
  `IsOptimal.exists_computableIn_halts`, `IsOptimal.exists_computable_tendsto_haltingProb`;
* Kraft–Chaitin: `exists_kraftChaitin_machine`, `_re`, `_computable`.

`comparator.json` lists them. Lean's comparator then checks the project against them:

```
lake comparator                           # on Linux, sandboxed by bubblewrap
lake comparator --inadvisably-no-sandbox  # elsewhere, trusting the project's build
lake build ComparatorTest                 # the same check, then the cases it must reject
```

It exports the two environments with `leanexport`. Without loading the project's `.olean`s into
its own process, it checks:

* that each theorem of `comparator.json` has in `Statements` (the module that imports the
  project's proofs, `Statements.lean`) the statement it has in `Challenge`, as a term;
* that every constant the statements use, recursively, is the same declaration (name, universe
  parameters, type and value) in both, down to Mathlib and Lean's core;
* that the proofs use only the axioms `propext`, `Classical.choice`, `Quot.sound` and the
  `native_decide` axioms of `Ω_U2_bounds_56`, `Ω_U2_bounds_44` (for `Ω_U2_pre_40`),
  `Ω_U2_bounds_48` (for `paper_lower_bound`), `Ω_U2_bounds_run_40`, `Ω_U2_bounds_run_60` and `countU2_61`, whose statements `Challenge.lean`
  gives: `decide (u2Bounds 1000 56 0 0 = (…, …)) = true`, the same at depths 44 and 48,
  `decide ((u2JobsFrom 1000 (u2Thresh 40 40) … 0).lo potD = …) = true` and the same for `hi`, the
  same two at depth 60, and
  `decide (… countU2 61 10000 …) = true`;
* that the kernel accepts the project's export.

A forged axiom, of that name but another statement or of another name, is rejected.
`#u2_recheck` evaluates the permitted ones again: the tests run it on each of them (on
`paper_partial_sums` for `countU2_61`, on `Ω_U2_pre_40` for `Ω_U2_bounds_44`, on
`paper_lower_bound` for `Ω_U2_bounds_48`, and on
`Ω_U2_bounds_56`, `Ω_U2_bounds_run_40` and `Ω_U2_bounds_run_60`). `lake build ComparatorTest`
(`ComparatorTest.lean`) runs the comparator on exports of `Challenge` and `Statements`, then on
the cases of `ComparatorCases/`: a bound off by one, an `Ω_U2` summed over other words, a forged
axiom and an axiom not permitted. It must reject each of them. `Statements.lean`, in the default
build, runs `#print axioms` on each theorem that `comparator.json` lists, read from the file, and
pins the output. `lake test` checks the copies that import nothing, `Challenge/Core.lean`,
`Challenge/Paper.lean` and `Challenge/Bits.lean`, without the comparator: `ChaitinFileTest/Challenge.lean` elaborates each
from its text and fails unless every declaration in it has the type and value of the project's.

## What the comparator does not check

* That the challenge's definitions mean what they should. They are the project's, and must be
  read: the machine against Calude and Dinneen's description, the rest against the textbook
  notions.
* The functions that the bounds and counts are computed with (`u2Bounds`, `u2JobsFrom`,
  `u2RunValue`, `u2Jobs`, `u2ChunkSum`, `u2SliceValue`, `u2RunSliced`, `u2Thresh`,
  `u2ChunkSplits`, `countU2`, `aDead`). They are holes of
  the challenge, checked by type only, so the theorems about them hold whatever they compute.
  `Ω_U2_bounds_56`, `Ω_U2_bounds_run_40`, `Ω_U2_bounds_run_60`, the prefixes and the bounds of
  §6 do not mention them.
* The theorem that `Uf` uses, `HaltsWith.unique`, which is checked by statement only.
* The evaluations behind the `native_decide` axioms, which only `#u2_recheck` redoes (in
  `lake test`, for each permitted one).
* Mathlib and Lean themselves.
* Without the sandbox, that building the project did not tamper with the exports.
* Theorems outside `comparator.json`, such as the chunked certificates and the certificates of
  `ChaitinDeep` (`Ω_U2_bounds_plain_44_dead`), which are outside the default build.
