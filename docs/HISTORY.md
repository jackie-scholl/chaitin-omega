# Results at archive tags

These results are not on `main`. Each lives at the git tag or commit named with it; at the tags,
the theorems were named `omega2_…` (on `main` they are `Ω_U2_…`). Check out the tag or commit to
build them.

## Kernel-checked plain certificates at depth 44: commit `355c119`

The plain explorer at depth 44, without and with the dead check `deadFrom`, checked by the kernel
(`decide +kernel`), with no axiom beyond the standard ones. The rows are the theorems
`Ω_U2_bounds_plain_44` and `Ω_U2_bounds_plain_44_dead` of `Certificates/Deep/U2Omega44.lean`
and `U2Omega44Dead.lean` at that commit (the library `ChaitinDeep`, outside the default
build), removed as too slow to check:

| depth | check | lower bound | upper bound | gap | precision | fixed bits |
|---|---|---|---|---|---|---|
| 44 | none | `1103982166984/2^44` | `1103982199914/2^44` | 32930 | 28.99 | 28 |
| 44 | dead | `1103982166984/2^44` | `1103982197781/2^44` | 30797 | 29.09 | 29 |

## Plain certificates at depths 56 to 68: `archive/deep-56-68`

The plain explorer with the dead check `deadFrom` (see
[`RESULTS.md`](RESULTS.md#the-plain-explorer)) at depths 56 to 68, checked by `native_decide`.
The rows are the theorems `omega2_bounds_56` to `omega2_bounds_68` of
`Chaitin/Deep/U2Omega56.lean` to `U2Omega68.lean` at that tag:

| depth | check | lower bound | upper bound | gap | precision | fixed bits |
|---|---|---|---|---|---|---|
| 56 | dead | `4521910968356973/2^56` | `4521910969422345/2^56` | 1065372 | 35.98 | 31 |
| 60 | dead | `72350575494225995/2^60` | `72350575497274291/2^60` | 3048296 | 38.46 | 37 |
| 64 | dead | `1157609207911756409/2^64` | `1157609207923700372/2^64` | 11943963 | 40.49 | 39 |
| 68 | dead | `18521747326599182355/2^68` | `18521747326633518565/2^68` | 34336210 | 42.97 | 42 |

The lower bound at depth 56 equals `Ω^56_{U2}` digit for digit: the line for 56 bits of
[`runs/u2-table-75.txt`](runs/u2-table-75.txt), which `paper_partial_sums` proves equal to the
paper's.

## Chunked certificates at depth 72: `archive/explorers-v1`

* `omega2_bounds_B72T72D0`: the combined explorer at depth 72 without the lower bound on open
  text, precision 50.74, 49 fixed bits (`omega2_pre_49`). It was written by
  `omega u2-chunks-best 72 72 0` with 16 slices.
* `omega2_bounds_D72K4`: an earlier explorer at text depth 72 with data margin 4, precision
  49.36, 48 fixed bits (`omega2_pre_48`).

Both are in the library `ChaitinChunks` at that tag, in `Chaitin/U2/Chunks/`.

## Explorers without the lower bound on open text: `archive/explorers-v1`

At that tag, `u2-bounds-b R … 0` is the explorer with the data-mode bounds but neither the text
check nor the lower bound on open text, and `u2-best R R 0` is the combined explorer without the
lower bound (`potL = 0`). Their precisions there:

| `R` | `u2-bounds-b` | `u2-best` without the lower bound | gap without | fixed bits without |
|---|---|---|---|---|
| 60 | 44.69 | 44.85 | 36330 / 2^60 | 44 |
| 64 | 45.98 | 46.24 | 222143 / 2^64 | 46 |
| 68 | 49.17 | 49.37 | 405623 / 2^68 | 48 |
| 72 | 50.43 | 50.74 | 2519995 / 2^72 | 49 |

The same depths with the lower bound, from the code on `main`, are the runs in
[`RESULTS.md`](RESULTS.md#proved-program-runs). The columns come from older code than those
runs, so the difference is not the lower bound's effect alone. Depth 72 without the lower bound
is the chunked certificate `omega2_bounds_B72T72D0` above.

## Runs before the upper bound inside `=` and `sureCheck`: commit d757ebf

The recorded `u2-run` at depths 60 to 72 with the potential `u2Pot` and the charger `u2Charger`,
before the upper bound inside `=` (`u2EqPot`) and `sureCheck` (`u2ChargerAt`) joined the default
explorer. `omega u2-compare R default noeqclose,nosure` compares the two explorers on sampled jobs.

| `R` | lower bound | upper bound | gap | precision | fixed bits |
|---|---|---|---|---|---|
| 60 | `72350575494543700/2^60` | `72350575494545776/2^60` | 2076 | 48.98 | 45 |
| 64 | `1157609207912708325/2^64` | `1157609207912722305/2^64` | 13980 | 50.23 | 49 |
| 68 | `18521747326603396082/2^68` | `18521747326603421285/2^68` | 25203 | 53.38 | 53 |
| 72 | `296347957225654443358/2^72` | `296347957225654609479/2^72` | 166121 | 54.66 | 53 |

## Runs without the lower bound inside `=`: commit 077fce9

The recorded `u2-run` at depths 60 to 72 before the lower bound inside `=` (`EqLook.leafLo`), with
the same frontiers and upper bounds as the runs at commit d757ebf above:

| `R` | lower bound | upper bound | gap | precision | fixed bits |
|---|---|---|---|---|---|
| 60 | `72350575494541943/2^60` | `72350575494545776/2^60` | 3833 | 48.10 | 45 |
| 64 | `1157609207912699172/2^64` | `1157609207912722305/2^64` | 23133 | 49.50 | 49 |
| 68 | `18521747326603377813/2^68` | `18521747326603421285/2^68` | 43472 | 52.59 | 52 |
| 72 | `296347957225654340029/2^72` | `296347957225654609479/2^72` | 269450 | 53.96 | 53 |

## The machine U: `archive/u-final`

The earlier machine `U` of Calude, Dinneen & Shu 2002 and its results. `archive/u-final` and
`archive/explorers-v1` are the same commit: the last one with both `U` and the earlier
explorers.

## Rejected and archived work

Work that was measured or started and then not merged. Each tag keeps it as it was; none of it is
used by a result.

* `archive/eq-pot`: a sharper upper potential inside `=` (`lookPot`, summing the completions of
  the `=` to its end), as the `u2-compare` variant `eqlook` of that tag (not the knob of that
  name on `main`, the proved lower bound inside `=`). Unproved. Rejected on the measure:
  +0.21, +0.06 and +0.04 precision at depths 72, 76 and 80, for 1.6, 1.2 and 1.4 times the time.
* `archive/eq-max`: an expanded text node that keeps its own lower charge where its children's
  lower charges sum to less (`exploreTextSM`), as the `u2-compare` variants `eqmax` (inside `=`)
  and `maxall` of that tag. Unproved. Rejected on the measure: no change at `t = R` (depths 72
  and 80) or `t = R + 4` (depth 76) for 1.3 to 1.4 times the time; at `t = R + 2` (depth 76)
  +0.07 precision for 1.26 times the time, where `eqmin=5` gives +0.08 for 1.10.
* `archive/see-eq`: a lower bound through an unfinished `=` (`seeLo`), as the `u2-compare` knob
  `see`. Unproved. Rejected on the measure: +1.0 precision for 10 to 43 times the time.
* `archive/deciders-u`: `cfgDeadAt`, which follows known register values so that a jump to a
  known label has one target, with its soundness proofs, for the deprecated machine `U`. Not
  merged: the gap shrank from 15479.214 to 15479.201 (in units of `2^-49`), no bit changed, and
  it would have put the deep certificates out of date.
* `archive/d3-measure`: `omega gap-split`, which split the gap by parser state, and a command
  that measured unproved candidate deciders (an abstract run of the finished body, a bound on
  labels) without using them in a certificate.
* `archive/u2-data-pot`: an untested start on a data potential for U2 (`DataPot`).
* `archive/stash-review-domain`: a stash of import changes left from the work that made `Count`
  use the abstract values of `Dead` (merged on `main`); nothing measured.
* No tag, not written: running a slice's jobs by the plan's measured costs (`Plan.costs`) instead
  of heaviest first by `Job.weight` (`runOrder`). Rejected on the measure: replaying each job's
  measured time on 16 threads, the `u2-run` of depths 76 and 80 takes 1.06 and 1.10 times as long
  with that order; heaviest first is within 1.001 and 1.016 of an ideal split.
* No tag, not written: a fast path for `sureCheck` (`bBuildS` and `okS`, as `mkTable_eq_fast`).
  Rejected on the measure: `u2-compare 80 default nosure` gives a time ratio of 1.018 (95%: 1.004
  to 1.032) without `sureCheck` at all, so it costs too little to speed up.
