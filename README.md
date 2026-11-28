# Chaitin's Ω in Lean

Lean 4 + Mathlib proofs about the halting probability Ω of the universal register machine
`U` that Calude, Dinneen & Shu used in *Computing a Glimpse of Randomness* (Experimental
Mathematics 11:3, 2002; [arXiv nlin/0112022](https://arxiv.org/abs/nlin/0112022)) to get the
first 64 bits of Ω from all programs of up to 84 bits.

The approach follows the BB(5)/BB(6) proofs: executable deciders with soundness proofs, run
by `decide`/`native_decide`, plus hand proofs for the programs the deciders can't settle.

## Layout

| file | contents |
|---|---|
| `Chaitin/Syntax.lean` | the 48-symbol alphabet, instructions, the character-at-a-time parser `feed`, `decode` |
| `Chaitin/Machine.lean` | `step`, `run`, `Halts`, `haltsWithin` |
| `Chaitin/Decide.lean` | `runCycle` (exact-repeat detection), `classify`, and the fast explorer `exploreS` |
| `Chaitin/Omega.lean` | `Ω`, `tail p`, Kraft's inequality, prefix-freeness of the domain |
| `Chaitin/Bounds.lean` | `Classifier`, `explore`, `explore_sound`, `exploreS_eq`, `omega_bounds`, hand-proof lemmas |
| `Chaitin/Examples.lean` | worked examples |
| `Main.lean` | `lake exe omega`: enumeration against the paper's Table 1, and bounds |

Words are lists of 7-bit characters (`Fin 128`). A `k`-character word is the bit string of
length `7k` (`Word.toBits`), and `Ω = ∑_{w halts} 128^{-|w|}` in `ℝ≥0∞`. Write a word as
`w!"!a%1"`.

## Proving things

* **A word halts:** `halts_of_haltsWithin (n := steps) (by decide)`.
* **A word doesn't halt, or no extension of it halts:** take `classify_sound fuel w` and rewrite
  with `classify fuel w = .split` (the word itself doesn't halt) or `= .dead` (no extension halts),
  proved by `decide`.
* **Hand proofs:** `not_halts_of_closed` takes an invariant on configurations that is closed under
  `step`. For "no extension halts", prove `Dead w` and add it to a classifier with
  `Classifier.override`. `Classifier.withFuel` re-runs one word with more fuel.
* **Bounds on Ω:** `omega_bounds C r lo hi (by native_decide)` gives
  `lo / 128^r ≤ Ω ∧ Ω ≤ hi / 128^r`. To get `lo` and `hi`, run `lake exe omega bounds r`.
  The explorer adds `128^{-|p|}` to the upper bound for every prefix `p` that `C` can't settle.
  This is sound by Kraft's inequality on the prefix-free domain.
* **Classifiers:** `C.f rev s` is the verdict on the word `rev.reverse` given its parser state
  `s`, so the explorer (`exploreS`) never re-parses: it feeds one character per child and tries
  only the 48 alphabet characters. `exploreS_eq` proves it equal to the specification
  `explore`, which re-parses every prefix. `Classifier.override` and `withFuel` are keyed by
  word; `Classifier.ofWord` wraps a word-level verdict function.
* **Speed:** `Syntax`, `Machine` and `Decide` form the library `ChaitinCore`, which is compiled
  with `precompileModules`, so `native_decide` in modules built by `lake build` runs the
  explorer as native code instead of in the interpreter (depth 8: about 8 s instead of about
  2 min). A scratch file checked with `lake env lean` gets this only with
  `--load-dynlib=.lake/build/lib/libchaitin_ChaitinCore.dylib`.
* **A lower bound from explicit halting words:** `weight_le_omega_of_finset`.

Everything is proved; there is no `sorry`. `#print axioms` for theorems that use `decide`
shows only the standard axioms. `native_decide` adds a compiler-trust axiom.

## Current results

```
lake exe omega table 6     # halting counts per length vs the paper's Table 1
lake exe omega bounds 8    # ~5 s natively
```

* Depths 3, 4, 7 and 8 are checked in `Examples.lean`. Depth 8 (every word of at most 56 bits)
  gives `567453336721004/128^8 ≤ Ω ≤ 567453371830873/128^8`, which fixes the first 28 bits of
  Ω: `0.0000001000000100000110001000…`. This is about this repo's `U`, whose halting counts
  differ from the paper's from 49 bits on (see below).
* At depth 6 the lower bound is exactly the paper's `Ω^42`. The certified interval fixes the
  first 23 bits of Ω: `0.00000010000001000001100…`.

## The machine, and where it differs from the paper

The paper (§5) leaves some details open. This repo resolves them as follows; see the docstring
of `Chaitin/Syntax.lean`:

* registers start at 0 and may be read before they are written;
* the `k`-th register to appear must be the `k`-th letter;
* numbers have no leading zeros, and constants are at most 127;
* labels must name an instruction, and label 0 is the first instruction after the leading run
  of static `&` instructions;
* the data bits follow `%` as the characters `0`/`1`, one 7-bit character per bit, and must be
  read exactly.

With these choices, the halting counts match Table 1 exactly for 7–42 bits (1, 1, 3, 8, 50,
311). From 49 bits on they don't: 1034 vs 1012 at 49 bits, 4460 vs 4382 at 56, and 19822 vs
19164 at 63. Table 1 is consistent with the paper's printed Ω approximations, so the paper's
interpreter has some rule this one doesn't, and that rule first matters for 7-character
programs. Also, arXiv v1 printed different Ω bits from v3, so the authors' implementation
changed between versions.

Programs that use `=`/`#` all first appear at 49 bits, which makes those instructions the main
suspect, but no simple reading of them accounts for the counts. The likely sources for the
missing rule are Shu's thesis, CDMTCS report 167, and the published version; none of them is
online. Until it is found, the bounds here are about this repo's `U`, which agrees with the
paper's machine on every program of up to 42 bits.

## Next steps

* Find the missing semantic rule (see above) and match Table 1 through 84 bits.
* Deciders for runs whose register values grow without bound (counters), which exact-repeat
  detection can't catch. The paper says every non-halting program of up to 84 bits was settled
  by such patterns.
* Speed beyond depth 8: the tree grows about tenfold per character, so depth 9 needs about a
  minute and depth 10 about ten. Most nodes are mid-instruction leaves, which could be counted
  without building their parser states.
