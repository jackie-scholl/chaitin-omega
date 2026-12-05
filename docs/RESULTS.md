# Results

Every number here is a Lean theorem or the output of a proved-program run recorded in
[`runs/`](runs/); [`TRUST.md`](TRUST.md) explains how each is trusted.
`ChaitinFileTest/Readme.lean` checks the certificate rows of the tables below against the
theorems, and the numbers from runs against the recorded outputs.

**Terms.**

* *Depth `r`*: every program text of up to `r` bits is explored.
* *Precision*: `-log2(hi - lo)` of the bounds, the width of the interval in bits. It is the
  headline measure: it moves with every improvement, while the count of fixed bits jumps.
* *Fixed bits*: the leading bits that `lo` and `hi` share (`Chaitin.sharedBits`, printed by
  `Chaitin.fixedBits`); they are the first bits of `Ω_U2` (`bitString_binPrefix_Ω_U2`).
  `Ω_U2` starts with 3 zeros (`%` has 4 bits; `Ω_U2_pre_27`), so the *significant* bits are the
  fixed bits after them, 3 fewer.

## The machine U2

U2 (Calude & Dinneen 2007) has 16 symbols of 4 bits (`a`–`h + , = & ! % 0 1`). Its instructions
are `=R1,X,R3` (jump to the label held in `R3` if `R1 = X`), `&R1,X`, `+R1,X`, `!R1` (read one
raw bit) and `%`. A word has `4·|text| + |data|` bits.

The paper leaves some points open. The decisions taken here, each with its evidence from Table 2,
are listed in the docstring of `Chaitin/U2/Syntax.lean`. In short: registers start at 0 and may
be read before they are written, new register names come in shortlex order (`a, …, h, aa, …`),
`R3` is a register, a jump to the label of `%` halts and a larger label is an illegal branch,
constants have no leading zeros, and the data must be read exactly.

## Halting counts and Table 2

`lake exe omega u2-table maxBits` prints the halting counts per length next to Table 2, and the
partial sums `Ω^k_{U2}`. It is a proved-program run of `countU2`:

* `countU2_halts` (`Chaitin/U2/CountSound.lean`) proves that when `countU2` reports no
  undecided run, its count for each length `L ≤ N` is
  `{w : Word | w.length = L ∧ Halts w}.ncard`.
* `countU2_exactBelow` proves the count of every length below the first one with an undecided
  run, which `u2-table` prints.

`countU2` never calls a run non-halting because of a step cutoff. Between reads, a run ends at
`%`, an illegal branch, a read, or an exact repeat (Brent's cycle detection, `runSeg_ok`). A run
still going after the fuel must be proved dead by the abstract check `aDead`, or it is reported
as undecided. `aDead` keeps exact-or-lower-bound register values plus exact differences between
registers (`aDead_sound`, in `Chaitin/U2/RelDeadSound.lean`).

Two other routes give the same counts:

* `bruteU2` runs every parsed word with `run`, extending the data only where the run reaches its
  end. It gives the same counts up to 44 bits (in the tests).
* `haltsAt fuel L` (`Chaitin/U2/HaltsAt.lean`) lists the halting words of exactly `L` bits and
  is proved exact (`haltsAt_iff`). So the kernel checks that the number of halting words of each
  length up to 32 is Table 2's (`halts_table2_counts` in `Examples`), and that the halting words
  of 20, 24 and 28 bits are exactly the ones listed (`halts_table2_20`, `_24`, `_28`).

The results:

* **Every count from 1 to 61 bits equals Table 2**, and every length is exact (no undecided
  run). This is a theorem about `Halts`: `halts_counts_61` in `Certificates/Paper.lean`, by
  `countU2_halts`, against Table 2 as `u2Paper` in `Chaitin/U2/Paper.lean`.
* **The partial sums `Ω^k_{U2}` agree with every line printed in §6** (`k` = 0 to 61). Each line,
  read as a binary fraction of `k` digits, equals the sum of `2^{-|w|}` over the halting words of
  at most `k` bits (`paper_partial_sums` in `Certificates/Paper.lean`, by `countU2_halts`, on the
  same `native_decide` evaluation of `countU2 61 10000`).
* **No halting word of up to 75 bits executes `=` more than 39 times**, so the paper's cutoff of
  1000 branches lost nothing in this range. This is the run `omega u2-table 75`
  ([`runs/u2-table-75.txt`](runs/u2-table-75.txt)), by `countU2_maxEqs`, which proves that
  `maxEqs` is the most executions of `=` (`eqsRun`) in a halting run (`HaltEqs`). The most is
  `!a=a,b,a%` with data `0…01`, which executes `=` 39 times (`haltEqs_75` in
  `ChaitinTest/U2/Count.lean`).
* **Every count up to 75 bits is exact**, by the same run and `countU2_halts`. From 62 bits the
  paper gives lower bounds. Ours are the paper's plus 9 at each of 62–67 bits, and larger from 68
  bits:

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

## Certified bounds on Ω_U2

`Ω_U2 = ∑_{w halts} 2^{-|w|}` (`Chaitin/U2/Omega.lean`). The domain of U2 is prefix-free
(`halts_prefixFree`), so `Ω_U2 ≤ 1/2` (`Ω_U2_le_half`), and the generic `tailOf` facts of
`Chaitin/Computability/Kraft.lean` apply.

### The plain explorer

The plain explorer (`Chaitin/U2/Explore.lean`, sound by `Ω_U2_bounds_plain` in
`Chaitin/U2/ExploreSound.lean`) walks the text symbol by symbol and the data bit by bit. It runs
each data prefix from the start for at most `fuel` steps.

* A prefix is settled by a run that halts, ends in `fatal` (illegal branch, unread data) or
  repeats a configuration exactly, and by a text the parser rejects.
* Every other prefix adds its full weight to the upper bound: text with fewer than 4 bits left,
  complete programs that still read after `r` bits, and runs still going after `fuel` steps.

With `u2BoundsPlainDead` (sound by `Ω_U2_bounds_plain_dead`), a run that reads past its data or
is still going may also be proved dead. `deadFrom` (`Chaitin/U2/Dead.lean`, sound by
`deadFrom_sound`) is an abstract interpretation: each register is `exact n` or `≥ n`, capped at
64, and it looks for a closed set of abstract configurations without `%`. Where that fails, the
combined explorer below tries again at cap 8, which closes some reading loops whose search runs
out of budget at 64. Where that fails too, it runs `countU2`'s relational check `aDead`, which
also keeps exact differences between registers (`u2Dead`, sound by `u2Dead_sound` from
`deadFrom_sound` and `aDead_sound`).

The kernel can evaluate `deadFrom`, so its certificates are checked by `decide +kernel`; it
cannot reduce `aDead`, whose search keeps a `Std.HashSet`, nor the graphs of the data-mode bounds
below (`bBuild`, a `Std.HashMap`), so the combined explorer's certificates rely on `native_decide`.
Nor can it build the potential's table (below), but it can check a literal one
(`Chaitin/U2/LitTables.lean`): `Ω_U2_bounds_kernel` takes the parts of the combined explorer that
it can run (the text check, the dead check without `aDead` and the potential, whose table
`potTablePacked` it checks to be a super-solution) and gives the plain explorer's lower bound with
an upper bound close to the combined explorer's. `Ω_U2_bounds_kernel_36` in `KernelExamples`
fixes 27 bits: `4312430100/2^36 ≤ Ω_U2 ≤ 4312430354/2^36`. Compiled code runs a hash-set version of the dead check, connected by the
`@[csimp]` lemmas `closedFrom_eq_fast` and `deadFrom_eq_fast` (`Chaitin/U2/DeadFast.lean`). Both
versions are the worklist search of `Chaitin/U2/ClosedSearch.lean`, generic over the type of
abstract configurations.

The plain certificates are `Ω_U2_bounds_plain_20`, `_28`, `_36` and `Ω_U2_bounds_plain_28_dead`
in `KernelPlain`, all checked by the kernel. The check "dead" is `deadFrom`; the gap is in units
of `2^{-r}`. Deeper plain certificates exist only at archive tags and commits
([`HISTORY.md`](HISTORY.md)).

| depth | check | certificate | lower bound | upper bound | gap | precision | fixed bits |
|---|---|---|---|---|---|---|---|
| 20 | none | `Ω_U2_bounds_plain_20` | `65800/2^20` | `65858/2^20` | 58 | 14.14 | 13 |
| 28 | none | `Ω_U2_bounds_plain_28` | `16845386/2^28` | `16845813/2^28` | 427 | 19.26 | 19 |
| 36 | none | `Ω_U2_bounds_plain_36` | `4312430100/2^36` | `4312433510/2^36` | 3410 | 24.26 | 20 |
| 28 | dead | `Ω_U2_bounds_plain_28_dead` | `16845386/2^28` | `16845813/2^28` | 427 | 19.26 | 19 |

### The combined explorer

The combined explorer (`exploreText` in `Chaitin/U2/Best.lean`, sound by `Ω_U2_bounds` in
`Chaitin/U2/BestSound.lean`) adds these bounds to the plain one. Each module's docstring explains
its bound.

* *A potential on open text* (`Chaitin/U2/Potential.lean`, `tailOf_le_pot`). A table with one
  entry per parser key, checked to be a super-solution, bounds the mass below each open text
  prefix from above. A `#guard` in `Potential.lean` checks that there are 1413 keys.
* *A dead check on unfinished text* (`Chaitin/U2/TextDead.lean`, `textDead_sound`). If the
  finished instructions of a text prefix, run abstractly from the start, never leave the
  finished code, no completion halts. `textCheck` runs it (cap 8, budget 2000) only where an
  instruction was just finished, and only after two concrete runs on all-zero and all-one data
  (`textEscapes`): if either leaves the finished code, the abstract search would fail too. The
  check removes text without changing the lower bound, since the complete programs below dead
  text are already settled by `deadFrom`.
* *Data-mode bounds* (`Chaitin/U2/DataBound.lean`, `dataBound_sound`). A complete program still
  reading at the cutoff is charged an interval on its halting mass over fair-coin input. The
  interval comes from a graph of abstract configurations, with Bellman iterations from below and
  a checked super-solution from above, built once per program (`chargerTable`). `deadFrom` is
  the case `hi = 0`. The dead check runs after the charge, and only where the interval is
  `(0, hi)` with `hi > 0` or missing: elsewhere it could not change the tally. Runs resume where
  they read past their data (`exploreData`, with Brent's cycle detection in `brentS`; Brent 1980)
  instead of restarting.
* *Dead nodes in the data-mode graph* (`DGraph.relHi` in `Chaitin/U2/DataBound.lean`,
  `hiInv_kill` and `relHi_good` in `Chaitin/U2/DataBoundSound.lean`). Past the cap the graph's
  values forget that two registers move in step, so a loop such as that of `!a+b,1+c,a=b,c,a%`
  (`b = c` forever once `a = 1`) seems to reach `%`, and the upper bound stays at the full weight.
  Where `hi − lo ≥ potD / 2` at the first node and the text leaves at least 12 of the `R` bits
  (`dbAt R`), the relational check (`aDeadD`, `aDead` from a node) is tried at the first node
  with `lo = 0 < hi` and only exact values; a node it proves dead loses its successors, and the
  upper bound is computed and checked again (`hiOk`).
* *A lower bound on open text* (`Chaitin/U2/LowPot.lean`, `tailOf_ge_potLo`). Completing a text
  with straight-line code (no `=`) and `%` halts with at least the mass of the program that ends
  the text right there (`hmass_straight`). So the open text is charged from below too (`potLo`).
  What it misses is the text inside an unfinished `=` and the completions through `=`.
* *A lower bound inside `=`* (`Chaitin/U2/LowPot.lean`, `potLoEq_sound` and `eqQ_qsound` in
  `Chaitin/U2/EqLowSound.lean`). An open leaf inside `=` whose upper charge is at least `E / 8`
  is charged from below by its completions of up to 4 symbols (`eqDefault`): where the `=` is finished, the straight-line bound after it, with the
  halting mass of `B (=r,x,t) %` bounded by the lower iteration of `dataBound` on one graph per
  finished code `B`, that of `B % %` (`eqGraph`), whose first `%` stands for the `=`. That graph
  counts every run the `=` sends back into `B` as failing, so where the graph has such a jump
  (`eqBack`) the bound also takes `dataBound` on the graph of `B (=r,x,t) %` itself, of at most
  200 nodes (`qOfN`, `qOfN_qsound` in `Chaitin/U2/LowPotSound.lean`).
* *An upper bound inside `=`* (`Chaitin/U2/EqClose.lean`, `eqPot_sound` in
  `Chaitin/U2/EqCloseSound.lean`). At an open leaf `=R1,X`, the `=` cannot close before `,R3`,
  and it is often a jump to a small label inside the finished code, so that for most `R3` the
  closed text is dead. The potential `u2EqPot` looks 3 symbols ahead there: it charges each child
  its own look-ahead, a child that closes the `=` nothing where the text check's `textDead` holds
  at the closed instruction, and takes the smaller of their sum and `u2Pot`.
* *Leaving the finished code* (`exitOf` in `Chaitin/U2/LowPot.lean`, `exitOf_sound` in
  `Chaitin/U2/ExitSound.lean`). A run of a program whose body starts with the finished code `B`
  must reach a label of at least `|B|` before it can halt. Where the data-mode graph of `B %`
  from its first read is closed (no illegal branch, no successor outside it), every such run
  reaches that `%` first, so the halting mass below the open text is at most that of `B %`, the
  upper end of `dataBound`'s table. The upper charge of open text is scaled by it (`hiX`).
* *Runs that halt with probability 1* (`Chaitin/U2/SureHalt.lean`, `sureCheck_sound` in
  `Chaitin/U2/SureHaltSound.lean`). The lower iteration of `dataBound` rounds down, so where the
  halting mass is exactly 1, as for a program that reads until it gets a `1`, it stops one unit
  short. `sureCheck` proves the mass 1 instead, when every node of the data-mode graph is in the
  attractor of `%`. The charger `u2ChargerAt R` tries it where the lower end is one unit short and
  the text leaves at least 32 of the `R` bits (`sureGate`), and then charges the full weight from
  below too.

The children of a text node that finish the same instruction share one text check, one `qOf`
and the data table of `%` (`exploreTextS`). This gives the same tally as computing them per
child (`exploreTextS_eq`).

`Ω_U2_bounds_with` gives bounds for any `Kit`: explorer `Parts` (a dead check, text check, leaf
charger, upper and lower potential, and which open text to expand) with their soundness.
`Ω_U2_bounds` is the default `u2Bounds fuel R E Ed` (the parts `u2Parts R`, the kit `u2Kit R`),
and `Ω_U2_bounds_jobs` the same for its job values `u2JobVal` over any frontier of the text tree.

Two thresholds stop the walk: text whose charges differ by less than `2^{-t}` (the width
`pot − potL`, `Expand.width`), and data whose charges differ by less than `2^{-td}`
(`E = u2Thresh R t`, `Ed = u2Thresh R td`; `omega u2-best R [t] [td] [fuel]`). The defaults are
`t = R` and `td = 0`. With both thresholds `0`, the combined explorer walks every word of at most
`R` bits with every bound.

Its certificates are in `Examples`, and `BestExamples` has two with thresholds and jobs,
`Ω_U2_bounds_44_thresh` and `Ω_U2_bounds_48_jobs`. They are checked by `native_decide`:

| depth | certificate | lower bound | upper bound | gap | precision | fixed bits |
|---|---|---|---|---|---|---|
| 28 | `Ω_U2_bounds_28` | `16845431/2^28` | `16845432/2^28` | 1 | 28.00 | 24 |
| 36 | `Ω_U2_bounds_36` | `4312430351/2^36` | `4312430353/2^36` | 2 | 35.00 | 31 |
| 44 | `Ω_U2_bounds_44` | `1103982170021/2^44` | `1103982170030/2^44` | 9 | 40.83 | 40 |
| 48 | `Ω_U2_bounds_48` | `17663714720347/2^48` | `17663714720430/2^48` | 83 | 41.62 | 40 |
| 52 | `Ω_U2_bounds_52` | `282619435525562/2^52` | `282619435525664/2^52` | 102 | 45.33 | 42 |
| 56 | `Ω_U2_bounds_56` | `4521910968409030/2^56` | `4521910968410052/2^56` | 1022 | 46.00 | 45 |

### Fixed bits

`binPrefix_Ω_U2_of_bounds` (`Chaitin/U2/Digits.lean`) turns bounds whose first `k` bits agree
into a theorem about `binPrefix Ω_U2 k`, the first `k` bits of `Ω_U2`. `bitString_binPrefix_Ω_U2`
(`Chaitin/U2/FixedBits.lean`) applies it to the count of fixed bits in the tables, and
`bitString_binPrefix_Ω_U2_jobs` to the output of `u2JobsFrom` that `omega u2-run` prints.
It is applied four times, in `KernelExamples`, `Examples` and `Run60`:

* to the kernel-checked `Ω_U2_bounds_kernel_36`, giving `Ω_U2_pre_27`, `000100000001000010100111011`;
* to `Ω_U2_bounds_44`, the smallest certificate that fixes 40 bits, giving `Ω_U2_pre_40`;
* to `Ω_U2_bounds_56`, giving `Ω_U2_pre_44`, `00010000000100001010011101110000111110100101`;
* to `Ω_U2_bounds_run_60`, the bounds of `omega u2-run 60`, giving `Ω_U2_pre_49`,
  `0001000000010000101001110111000011111010010110111`.

The paper claims 40 exact bits, `0001000000010000101001110111000011111010` (§6, from its upper
bound at 85 bits and lower bound at 84, without a proof of non-halting). `Ω_U2_pre_40` proves
that the first 40 bits of `Ω_U2` are exactly these. The 58 bits fixed by the interval of
`omega u2-run 80` ([`runs/u2-run-80.txt`](runs/u2-run-80.txt)) begin with them too.

The paper's two bounds are `paperUpper` and `paperLower` in `Chaitin/U2/Paper.lean`, as printed.
Its upper bound `Ω^85_U2(ub)` is above the upper bound of `Ω_U2_bounds_56`, so
`paper_upper_bound` (`Certificates/Examples.lean`) proves `Ω_U2 ≤ Ω^85_U2(ub)`. Its lower bound
`Ω^84_U2(lb)` is below the lower bound of `Ω_U2_bounds_48`, so `paper_lower_bound`
(`Certificates/Examples.lean`) proves `Ω^84_U2(lb) ≤ Ω_U2`, and `paper_bounds` the whole final interval of
§6. The lower bound of every recorded run in the table below is above it too.

## Proved-program runs

`omega u2-run R [t] [td] [fuel] [--slices k] [--cache DIR] [--seconds S]` evaluates
`u2RunSliced`, whose weights are `u2JobsFrom fuel E Ed R splits 0` (`u2RunSliced_eq`), in the
compiled binary, with the jobs in parallel. It prints its bounds and the call that
`Ω_U2_bounds_jobs` covers. It uses the frontier and the slices of
`u2-chunks-best R t td --slices k` (`u2ChunkSplits`, `Chaitin/U2/Frontier.lean`), and keeps
them in its cache (`Chaitin/U2/Run.lean`).

A child on which the text check holds gives no job (`frontier`), as the explorer drops it, so a
frontier gives the bounds of the explorer except at the open leaves inside `=`: an open leaf
inside `=` that a job splits gets the bounds of its children instead of its own. Below, that is
the bound inside `=` (`EqLook.leafLo`), which can move the lower bound by a few units; above, the
look-ahead of `u2EqPot`, which looks ahead only at `=R1,X`, so that the children of a split leaf
there get `u2Pot`. At depth 40 the frontier of `u2-run 40` gives the upper bound of the explorer
without the look-ahead. `ChaitinTest/U2/Cli.lean` checks a uniform frontier at depth 40 against
`u2-best 40`.

The runs at depths 60 to 80, with the default settings (`t = R`, `td = 0`, fuel 1000), by
`Ω_U2_bounds_jobs`. Depth 80 gives the headline bounds:

| depth | lower bound | upper bound | gap | precision | fixed bits | record |
|---|---|---|---|---|---|---|
| 60 | `72350575494543738/2^60` | `72350575494545207/2^60` | 1469 | 49.48 | 49 | [`u2-run-60.txt`](runs/u2-run-60.txt) |
| 64 | `1157609207912708302/2^64` | `1157609207912714442/2^64` | 6140 | 51.42 | 49 | [`u2-run-64.txt`](runs/u2-run-64.txt) |
| 68 | `18521747326603396028/2^68` | `18521747326603416027/2^68` | 19999 | 53.71 | 53 | [`u2-run-68.txt`](runs/u2-run-68.txt) |
| 72 | `296347957225654443114/2^72` | `296347957225654514522/2^72` | 71408 | 55.88 | 54 | [`u2-run-72.txt`](runs/u2-run-72.txt) |
| 76 | `4741567315610471799199/2^76` | `4741567315610472044078/2^76` | 244879 | 58.10 | 57 | [`u2-run-76.txt`](runs/u2-run-76.txt) |
| 80 | `75865077049767550130681/2^80` | `75865077049767551104273/2^80` | 973592 | 60.11 | 58 | [`u2-run-80.txt`](runs/u2-run-80.txt) |

These runs use the lower bounds on open text, inside `=` too, the upper bound inside `=` and
`sureCheck`, but not yet the dead nodes of `DGraph.relHi` or the bound `exitOf` on open text
(the run at 60 does). The same depths without some of them, from older code, are in
[`HISTORY.md`](HISTORY.md).

Each record names the commit its `omega` was built from. CI does not rerun these: they are too
deep for it. It reruns `u2-run 40` on every push and compares the whole output with
[`u2-run-40.txt`](runs/u2-run-40.txt), with the running time and the Lean version removed, so a
change to the explorer, the job value or the frontier that moves any number there fails CI.
`Ω_U2_bounds_run_40` (`Certificates/Run40.lean`, checked by `lake comparator`) proves those bounds
on the call that the run prints, and `Ω_U2_bounds_run_60` (`Certificates/Run60.lean`) the bounds
of [`u2-run-60.txt`](runs/u2-run-60.txt), so `lake build` evaluates that call again too.
Such a change also moves the deeper runs: their records are stale until they are rerun and
refreshed, commit included.

**The cache.** The run keeps its plan (the frontier and the cut) and each finished slice's tally
in a cache, `DIR` (default `.lake/omega-cache`; `--cache none` turns it off). There is one file
for the plan and one per slice, under a key line with the fuel, the thresholds, the depth, a hash
of the frontier and the slice's range. The files
are in a subdirectory per version of the code the values depend on (`codeKey` in
`Chaitin/U2/Run.lean`): its name is the Lean version and a hash of the toolchain's commit and of
the sources of `Chaitin/U2/Run.lean` and of every module it imports (the frontier, the plan, the
slice values and the explorer), read when that module is built. Lake rebuilds it whenever one of
those sources changes, so an edit to any of them starts an empty cache, while an edit elsewhere
(the command tables and their help, `Study`, `Compare`, `Gap`) keeps it. An
interrupted run resumes: a rerun reads the plan instead of measuring the frontier again, and
computes only the missing slices. With `--seconds S` the run starts no slice after `S` seconds
(except one, if it has started none), finishes the slices still running then, at most 3, and exits
with 3, to be rerun. If a finished slice cannot be stored, the run finishes and stores the slices
still running and exits with 1. A cached value is untrusted
([`TRUST.md`](TRUST.md#the-run-cache)). `ChaitinTest/U2/Cli.lean` checks that runs with a full
and with a partial cache, and a run stopped by its budget then rerun, give the same tally, and
that the key covers exactly those modules.

Several runs can share one cache, on one machine or on several that see the same directory. Before
a run measures the plan or computes a slice, it creates a claim file beside the result (`.claim`,
an exclusive create that fails if the file exists), and it removes the claim once the result is
stored. A run skips the slices that others claimed, computes the rest, and then waits for the
claimed ones, looking every 2 s, and reads them from the cache once they are stored; a run started
while another measures the plan waits for that plan, so that both cut the jobs the same way. A run
rewrites each claim it holds every minute. A claim that a waiting run sees unchanged for 10
minutes, such as one left by a run that crashed, is taken over: removed, then claimed and
computed. With `--seconds S` a run waits for no claimed slice once its budget is spent.

`omega u2-cache-gc [--cache DIR] [--delete yes]` lists what no run of this code needs in the cache:
the subdirectories of other code, and in this code's subdirectory the temporary and claim files
older than 10 minutes. A subdirectory of other code that holds a younger claim or temporary file is
in use by a run, and kept. It only lists them, unless given `--delete yes`.

### Deepening a fixed partition

`omega u2-deepen [--from 60] [--to none] [--step 4] [--seconds S] [--batches N] [--store DIR]
[--threads 0] [--fuel 1000] [--sample-rate 0.5] [--unit-seconds 20]` deepens the cells of one fixed partition, the
frontier of `u2-run <R0>` for `R0` the depth `--from` (`u2Partition fuel R0 R0 0 32`, `Chaitin/U2/Cells.lean`),
at the depths `R0`, `R0 + 4`, … up to `--to`, or until it is stopped, and prints a line after
every batch of cells: the precision `-log2(hi − lo)` of its bounds on `Ω_U2` and its change since the
process started, and its progress. A cell's value at a depth (`Cell.val`) is a fact: the halting mass of
the programs that extend the cell's text lies between two exact dyadics. It is a statement about
U2 alone (`Cell.val_holds`), so it stays true when the deciders change, and the facts of one cell,
from any depth or code, are intersected. The facts are kept in a store, the directory `DIR`
(default `.lake/omega-store`, see `Chaitin/U2/Store.lean`), named by a hash of
`Chaitin/U2/Syntax.lean` and `Chaitin/U2/Machine.lean`, the Lean version and the format of the
cell values (`cellsFormat`); it holds the partition, fixed when the store is created, and one
append-only log per process, each line with its check.

The partition's cells need not stay the frontier of its splits. Cells whose texts are pairwise
incomparable (none a prefix of another) bound `Ω_U2` from below, and cells that every halting
program extends bound it from above (`CellVal.brackets_Ω_U2`, `Chaitin/U2/CellsSound.lean`). A
process reads the cells from the store and checks, by hash sets of their texts, that they are
disjoint and that every cell of the frontier of the splits with the current code extends one of
them (`Partition.Covers`), since that frontier only drops text below which no program halts. So a
stronger text check, which drops cells from that frontier, keeps the store, with a note: the cells
that no cell of the frontier extends carry no mass, and are left out of the bounds and not
deepened (`Partition.live`). A weaker one, whose frontier reaches text below no stored cell, is
refused, naming that cell, as are cells of which one extends another.

Its bounds are the sum of the best fact of each live cell, the trivial bounds for a cell with none,
and they tighten after every batch. A cell whose facts pin its mass exactly is not deepened
further. Each line starts with the time since the start and a word (`start`, `round`, `batch`,
`interrupted`, `end`). The round is the shallowest depth that a cell still has to reach; a `batch`
line gives how many of the open cells (those not pinned exactly) have reached it, the share of the
gap still in the cells below it, the share of the gap in open text leaves (below), and the batch's
units, their CPU time and that of the largest. The cells at each depth are printed when a round starts and at the end, with
the precision at the start and at the end. `--seconds S` or `--batches N` finish the batches
claimed and exit with 3. SIGINT, SIGTERM or SIGHUP stop it at once: it releases the claims it
holds, stores the units already valued, drops only the units being computed, and exits with 128 plus the
signal's number (130 for Ctrl-C); a second signal exits at once. A rerun resumes. When the output
goes through `tee`, `tee -i` keeps Ctrl-C from stopping `tee` before the last lines. Several processes, on one machine or on several that share the directory, can deepen one
store: each claims a cell at a depth before computing it, as `u2-run` claims slices, so that no
cell is computed twice at a depth. A store created with another `--from` or `--fuel` is refused.
From 60 to 80 it ends at the bounds of the run at depth 80 above, with the bounds of every depth
on the way.

A unit of work is a live cell valued at its next depth. The cost of a cell grows about 15 times per
8 bits, and the cells of one depth range over four orders of magnitude, so `--unit-seconds B` (a
decimal; `none` turns it off) keeps each unit at about `B` CPU seconds or less: before it claims
a batch, `u2-deepen` predicts each candidate's time at its next depth, and splits a cell predicted
over `B` (as `u2-store-split` does, below, so that every process sees it) into the cells below
it (past a whole program, its 16 data extensions, when `dataSplits` allows it), which are valued at that depth instead; valuing a cell as its children takes about its time. The
prediction is the cell's time at its deepest depth, or its share of that of the nearest split cell
above it, grown by the median growth per 4 bits of the cells measured at two depths
(`Chaitin/U2/Sched.lean`). A cell's time is shared among its children by its walk's counts of
events per child, weighted by the fit of `omega u2-cost-fit` (`Chaitin/U2/CostFit.lean`), or evenly without counts. A child
still predicted over `B` is split in turn, but at most two levels below a measured cell, so that a
misprediction cannot make the frontier explode; a cell measured over `3 · B` is split before its
next depth. A run from 60 to 76 with `--unit-seconds 0.2` splits hundreds of cells and ends at the
bounds of the run without splits, which `u2-seal` proves on its refined partition.

The walk that values a cell also samples its leaves with a positive width, those that `u2-gap`
reports: each leaf of width `w` is kept on its own with the probability `min(1, w · M / 2^K)`,
from a generator seeded by the cell, its settings and the rate. `M / 2^K` is set before the walk so
that about `r` leaves are kept per CPU-second, for `--sample-rate r` (a decimal; `none` turns it
off), whatever the depth: from the cell's estimated time and its estimated gap (its best bound in
the store, shrunk by `2^{-0.8}` per 4 bits deepened). The estimates only change how many leaves are
kept; `M` and `K` are on the cell's line, so each leaf's probability is exact. The
kept leaves, with `u2-gap`'s detail, go to a samples log beside the process's facts log
(`Chaitin/U2/LeafSample.lean`). So the leaves of each cell's deepest fact, weighted by `1/p`,
estimate the store's gap without bias. The walk also adds up, over all the leaves, the width of the
open text leaves (text still being read when the bits ran out) and of the others (complete
programs: data leaves, runs going after the fuel, undecided runs), which sum to the cell's gap; the
`batch` lines give the share of the gap in open text leaves, over the cells whose deepest fact has
this breakdown, and the share of the gap those cells hold. The value is `Cell.val` whether or not it samples
(`LeafSample.sampleCell_fst`), and the samples are untrusted diagnostics.

`omega u2-seal [--store DIR] [--threads 0]` turns a store into proved bounds. It takes for each
live cell the settings of its deepest fact, writes this assignment to a file in the store named by
its hash, recomputes every live cell at it with the current code, and adds them up;
`Ω_U2_bounds_cover` proves the result on `(u2Partition …).coverValueAt A` (on the store's splits
and cells, when they are not that frontier), which it prints with the assignment's file, next to
the store's bounds. `omega u2-store-status`, `u2-store-compact` and `u2-store-purge CODE`
show what a store holds (facts by depth and code, cells by depth, bounds, and facts that do not
intersect, which would mean an unsound producer), rewrite the logs of finished processes into one,
and drop the facts of one code key.

`omega u2-store-split KEYS [--store DIR]` refines a store's partition: each of the comma-separated
keys must be a live cell of its frontier, and it is replaced by the cells below it, one symbol longer
(but those the text check kills, which the frontier leaves out too), which `u2-deepen` values from
the next depth after the cell's deepest fact on. A cell of a whole program is split into its 16 data
extensions by 4 bits, one hexadecimal symbol of the key each, so one program's data walk is cut
into cells too; that needs runs showing that no word of fewer than 4 more data bits halts
(`dataSplits`), so that the extensions carry the cell's whole mass. The splits go
to files of their own in the store, which every process reads, also while it runs; the partition and
its identity stay, and a store without splits is read as before. The facts of a split cell stay in
use: its value is the intersection of its facts and of the sum of the values of the cells below it,
which cover it, so a split never loosens the bounds. At the cell's own settings the cells below it
usually sum to its value, but not always: a decider can settle the cell's text while the cells
below it, with fewer bits left, stay open. `u2-seal` values each cell of the refined frontier at the
settings of its own deepest fact, or else of the nearest split cell above it with one, and
`Ω_U2_bounds_cover` proves the bounds on the refined partition, whose splits the assignment file
lists. `u2-store-status` gives the number of splits and of live cells.

`ChaitinTest/U2/Deepen.lean` checks, at depths 32 to 40, that
a run stopped and resumed gives the bounds of one run without computing a cell twice, that facts
of other code are used, that two processes split the cells, that the seal is
`Partition.coverValueAt` of its assignment; `ChaitinTest/U2/DeepenCover.lean`, that a store whose
cells cover a changed frontier is used while one whose cells do not is refused;
`ChaitinTest/U2/DeepenSplit.lean`, that the refined cells are the frontier of all the splits, also of
splits deeper than the partition's depth, that a split cell's facts stay in use while a run reads
the splits that another process writes, and that the seal is `Partition.coverValueAt` of the refined
partition; `ChaitinTest/U2/Sched.lean`, the plan of splits on fixed predictions and shares, and that
a run told that three cells took long splits each of them and their children, two levels deep, and
ends near the bounds of a run without splits, inside those that the seal proves.

## Chunked certificates

`omega u2-chunks-best R [t] [td] [fuel] [--slices k] [--root DIR] [--module M]` writes the
certificate `<M>.B<R>T<t>D<td>` as modules under `DIR` (the current directory by default), without
computing anything. `M` is `Certificates.Chunks` by default. It writes:

* a jobs module with the settings and the frontier;
* one slice module per range of jobs, whose `u2_slice%` computes its value when it is built;
* a root module `<M>.B<R>T<t>D<td>.Total`, whose `u2_total%` adds them up into bounds by
  `Ω_U2_bounds_jobs`.

The code is in `Chaitin/U2/ChunkGen.lean`, `Chaitin/U2/SliceCmd.lean` and
`Chaitin/U2/TotalCmd.lean`, the library `ChaitinCert`. The jobs are cut into `k` slices of
similar predicted cost; with `--slices 0`, the default, it picks the number. A `#guard_msgs`
check on `#print axioms` requires exactly the standard axioms, the `native_decide` axiom of the
number of jobs, and one `u2_slice%` axiom per slice.

`lake build` builds the slices in parallel and keeps each finished one in its `.olean`, so an
interrupted build computes only the missing slices. Running the generator again with the same
arguments rewrites no unchanged file.

`ChaitinTest.Chunks.B32T32D0` (written by `omega u2-chunks-best 32 --slices 3 --module
ChaitinTest.Chunks` from the repository root) is built by `lake test`. `ChaitinTest/U2/Cli.lean`
checks that its files are what `ChunkGen`'s templates write, and that its bounds are those of
`omega u2-run 32`.

`u2-chunks-best` and `u2-run` keep the plan they pick in the cache, so both cut the jobs the same
way. When the cache holds every slice of the certificate, `u2-chunks-best` prints the bounds that
its build will give (untrusted).

A chunked certificate and a run give the same numbers by different routes. A chunked
certificate is a theorem in the Lean environment, which other proofs can import and build on (a
prefix theorem, say). A run is the compiled binary evaluating the same proved function: a result
that names its theorem but adds nothing to the environment.

## Diagnostic commands

These are untrusted: they sample or instrument the explorer, prove nothing, and their output is
not a result.

* `omega u2-estimate-best R [t] [td] [fuel] [--samples n]` estimates what
  `u2-chunks-best R t td` would cost and give on the hardware threads, from a stratified random
  sample of its jobs.
* `omega u2-compare R A B [--samples n] [--seed s] [--budget S] [--full 1] [--threads k]`
  compares two configurations of the job value on paired samples, to judge an optimization at a
  depth too deep to run (`Chaitin/U2/Compare.lean`; a new variant is one line in its `variants`).
  `noeqclose` and `nosure` are the default without the upper bound inside `=` or `sureCheck`, and
  `noeqclose,nosure` the job value before both; `norelhi` is the default without the dead nodes
  of `DGraph.relHi`, `noeqfull` the default without `qOfN` inside `=`, and `noexithi` the
  default without `exitOf` on open text.
  `omega u2-compare-cell R CELL A B` values one cell under both.
* `omega u2-hfrac L extra` measures how much of the mass of the complete texts of each length is
  real halting mass.
* `omega u2-study R …` counts the events of the job value on the jobs of `u2-run R` and splits
  the gap and the work by kind; with `--extra`, it also measures how much of the open text charge
  is real halting mass (`Chaitin/U2/Study.lean`).
* `omega u2-gap R [t] [td] [--slices k] [--cache DIR] [--top n] [--file F] [--probe yes]` lists the
  leaves of the jobs of `u2-run R t td` whose charges differ: the ones that make up the gap. It
  uses the same frontier, from the same plan. It lists the widest, and the data leaves widest for
  their weight, and groups them by kind, by bits left, by text prefix, by program and by program
  length. It diagnoses each data leaf by building the charger's graph again from its
  configuration: the nodes, the edges past the budget, the choices that may fail and why, whether
  the bounds converged and the upper check held, and how the check of halting with probability 1
  went. It sums the data leaves by the first of these causes, and lists the widest programs per
  cause and the widest programs and configurations; with `--probe yes`, it also charges them with
  larger caps, budgets and sweeps; with `--sample n`, it runs each on `n` random data streams
  (`u2-sample`'s `sampleHalt`) and sums the data leaves by how the sampled 95% interval compares
  with the charge: outside it, no run halting under a positive upper charge, every run halting
  under a lower charge below 1, or inside. With `--file`, it writes all the leaves as TSV, with the parser
  mode, the registers, the charges per unit of weight, whether the leaf stopped at the threshold
  or at the depth, and the configuration and diagnosis of each data leaf. It checks that their
  tally is the run's, that their widths add up to the gap and that the causes' widths add up to
  those of the data leaves (`Chaitin/U2/Gap.lean`).
* `omega u2-sample TEXT [--fuel f] [--samples n] [--reads m] [--seed s]` estimates the halting
  probability of a complete program on fair-coin data by running it on `n` pseudo-random data
  streams: the data bits written after `%` are read first, then at most `m` random ones, with at
  most `fuel` steps between two reads. It counts the runs that halt, loop between reads, end in
  an illegal branch, or are left undecided (out of fuel or of data bits), and gives a 95% Wilson
  interval, with the undecided runs counted as halting for its upper end. Its `sampleLeaf` is the
  ground truth for the bounds that the data charger gives a data leaf of `u2-gap`
  (`Chaitin/U2/Sample.lean`).
* `omega u2-table-profile R CELL [--fuel f] [--top n]` values one cell of a store (its key, as
  `u2-store-status` and the facts logs write it) at the settings of `u2-deepen` at depth `R`, and
  builds each data table its walk builds a second time to measure it: where the walk built it
  (the lower potential `qOf` of a finished code, or the charger at a program's first read past the
  data or outside its table), its nodes and whether they filled the budget, the sweeps of each
  bound and whether the lower ones settled before `loRounds`, the time of the graph, the lower and
  the upper phase, how many tables share a graph (what a cache of tables would save), and the
  graphs of the most time (`Chaitin/U2/TableProfile.lean`).
* `omega u2-study-time R [--cfg C] [--every n] [--seed s]` times the jobs of `u2-run R` under
  `u2JobVal` (`--cfg jobval`, the default) or a `u2-compare` configuration, and their schedules on the
  hardware threads.

## U2 is universal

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
  reads the code number written after it (`exists_primrec_compiler`). The way back is Mathlib's
  `curry` (`exists_primrec_decompiler`).
* Halting on U2 is undecidable (paper §2: the domain of a universal machine is c.e. but not
  computable). It is c.e. (`halts_re`), and `halting_problem : ¬ ComputablePred Halts`, as the
  compiler reduces Mathlib's `ComputablePred.halting_problem` to it
  (`Chaitin/U2/Universal/Halting.lean`). So no computable `f` bounds the halting times by length:
  `not_computable_halting_time_bound` gives, for every computable `f`, a halting word `w` that
  runs more than `f |w|` steps.

`Uf w` is register `a` at the halt, with no decoding: the compiled program turns the machine's
base-128 output into the number itself (`aitOut`) before its `%`.

Mathlib's `PartrecToTM2` machine (`Turing.PartrecToTM2` in
`Mathlib.Computability.TuringMachine.ToPartrec`, a `Turing.TM2` machine) is compiled to U2
(`Chaitin.U2.Universal.TM2ToU2`, `stmt_sim`, `eval_sim`, `diverges_sim`). The compiler is
computable, and the tests compile and run small codes. A read-on-demand loop over `!f` runs the
compiled domain search on the prefix read so far, reading one more bit until the search answers
that the prefix is in the domain; then it runs the compiled machine (`aitProg_spec`).

How the compiled code works:

* Each TM2 stack lives in a register as a base-128 numeral, top symbol lowest.
* A push is seven doublings `+R,R` and an addition. A pop or a peek runs `divmod`, a loop that
  counts up to the value using only equality tests, and then dispatches on the digit with a
  chain of `&t,L=D,s,t`.
* A jump loads its target label into a scratch register first (`&t,L=t,t,t`).
* Code is placed at absolute labels (`Layout`). A label counts instructions, so the length of a
  piece does not depend on the labels it jumps to, and a program is laid out before its labels
  are known.
* A prologue `&a,0&b,0…` names the registers in shortlex order, and `decode_render` proves that
  the parser reads the printed program back.

## Ω_U2 is Martin-Löf random

`Chaitin.U2.mlRandom_binBit_Ω_U2 : MLRandom (binBit Ω_U2)`, where `binBit Ω_U2` is the binary
expansion of `Ω_U2` read with floors.

The machine-independent theory of prefix complexity is in `Chaitin.AIT`. `K V y` is notation for
`prefixComplexity V y` (scoped to `Chaitin.AIT`), `haltingProb M` is the halting probability of
`M`, and `IsOptimal M` says that `M` is an optimal prefix-free machine. Randomness (`MLTest`,
`MLRandom`, `coverMeasure`) is in `Chaitin.Random`.

U2 is an optimal machine (`Uf_isOptimal`), from `Uf_partrec` (`decode`, `step` and `run` are
primitive recursive), `halts_prefixFree` and `K_invariance`; and `haltingProb Uf = Ω_U2`
(`haltingProb_Uf`).

Every optimal machine has halting probability below `1` (`IsOptimal.haltingProb_lt_one`). If
`Ω = 1`, the search behind Chaitin's bound, run on the `(m + 1)`-bit words `1ᵐ0`, would output
numbers of complexity at least `2^{m+1}`. For U2 this is also `Ω_U2_lt_one` directly, from
`Ω_U2_le_half`.

Tests are measured with `coverMeasure`, the weight of the minimal words of a level.
`coverMeasure_eq` proves that it equals the measure, under Mathlib's product of fair coins
`Measure.infinitePi`, of the sequences with a prefix in that level.

The general theorems then give, for U2:

* Chaitin's bound (Chaitin 1975), from `IsOptimal.exists_le_K_binPrefix_add`:
  `exists_le_K_binPrefix_Ω_U2_add : ∃ c, ∀ n, n ≤ K Uf (encode (binPrefix Ω_U2 n)) + c`;
* `kraft_chaitin` (Chaitin 1975);
* `mlRandom_iff_K`, the Levin–Schnorr theorem (Levin 1973, Schnorr 1973, Chaitin 1975).

The Kraft–Chaitin machine itself is public. `exists_kraftChaitin_machine` gives, for primitive
recursive requests `(d, y)` of total weight at most `1`, a partial computable prefix-free machine
with a program of length exactly `d` for each `y`, by Chaitin's on-line allocation of free
dyadic intervals. It also holds for a c.e. set of requests (`_re`) and for computable ones
(`_computable`).

Schnorr's direction (`mlRandom_of_K`) builds requests from a test that covers `x`. Levin's
direction (`IsOptimal.K_of_mlRandom`) uses the test whose level `k` holds the words with a
program `k` bits shorter. Each has weight at most `2^{-k}` times that of its program, so the
level has weight at most `2^{-k}·Ω`, and a level's measure is at most its weight
(`coverMeasure_le`).

The corollaries are in `Chaitin/Computability/RandomFacts.lean`, and for U2 in
`Chaitin/U2/Random/Corollaries.lean`:

* `Ω_U2` is positive (`Ω_U2_pos`).
* A random sequence is not computable (`MLRandom.not_computable`, so
  `binBit_Ω_U2_not_computable`).
* `Ω_U2` is irrational (`Ω_U2_irrational`: the bits of a rational are computable), so not
  dyadic (`Ω_U2_ne_dyadic`).
* `binBit Ω_U2` is its only binary expansion (`bitsValue_binBit_Ω_U2`,
  `eq_binBit_Ω_U2_of_bitsValue`). The bits `binBit x` are Mathlib's base-2 digits
  `Real.digits x.toReal 2` (`binBit_eq_digits`).
* Only finitely many bits of a random sequence are c.e. facts: if `x` is random, every c.e. set
  `W ⊆ ℕ × Bool` of correct facts (`x i = b` for `(i, b) ∈ W`) is finite
  (`MLRandom.finite_of_re`, so `finite_of_re_binBit_Ω_U2`). Otherwise level `k` of a test is
  the set of sequences that agree with the first `k` facts listed, of measure `2^{-k}`. This is
  the paper's Theorem 3 (§2): if ZFC is arithmetically sound, it determines only finitely many
  bits of an Omega number, since the bit values it proves form such a set.
* The first `n` bits of `Ω_U2` decide halting on every word shorter than `n`
  (`exists_partrec_halts_binPrefix_Ω_U2`, from `IsOptimal.exists_partrec_halts_binPrefix`), so
  halting on U2 is computable from the bits of `Ω_U2` (`exists_computableIn_halts_binBit_Ω_U2`,
  Mathlib's `ComputableIn` with the bits as oracle).
* `Ω_U2` is left-c.e.: the mass of the words found halting by stage `s` is a computable
  increasing sequence of dyadic rationals that converges to it (`exists_computable_tendsto_Ω_U2`,
  from `IsOptimal.exists_computable_tendsto_haltingProb`).
* There is no computable modulus of convergence: for computable lower bounds `a s / 2^s` of
  `Ω_U2`, no computable `m` gives `Ω_U2 ≤ a (m n) / 2^{m n} + 2^{-n}` for every `n`
  (`not_exists_computable_modulus_Ω_U2`). Such an `m` would fix every bit of `Ω_U2` at some
  precision, as `Ω_U2` is not dyadic, and these bits would be an infinite c.e. set of correct
  facts.

All use only `propext`, `Classical.choice` and `Quot.sound`.
