# Results at archive tags

These results are not on `main`. Each lives at the git tag named with it, where its theorems
were named `omega2_…` (on `main` they are `Ω_U2_…`). Check out the tag to build them.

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

## The machine U: `archive/u-final`

The earlier machine `U` of Calude, Dinneen & Shu 2002 and its results.
