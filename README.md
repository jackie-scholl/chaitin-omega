# Chaitin's Ω in Lean

Lean 4 + Mathlib proofs about the halting probability Ω of a register machine `U` based on the
one that Calude, Dinneen & Shu used in *Computing a Glimpse of Randomness* (Experimental
Mathematics 11:3, 2002; [arXiv nlin/0112022](https://arxiv.org/abs/nlin/0112022)) to get the
first 64 bits of their Ω from all programs of up to 84 bits.

The approach follows the BB(5)/BB(6) proofs: executable deciders with soundness proofs, run
by `decide`/`native_decide`, plus hand proofs for the programs the deciders can't settle.

## Raw-bit data

An input to `U` is a bit string. The program text is 7-bit ASCII characters, most significant
bit first, read up to and including the first `%`. After that, every bit is a data bit and
costs one bit. So a program of `k` characters with `m` data bits is a word of `7k + m` bits,
and `Ω = ∑_{w halts} 2^{-|w|}` in `ℝ≥0∞`.

The paper writes each data bit as the character `0` or `1`, so each one costs 7 bits. That
machine is not universal in the algorithmic-information sense. Only 48 of the 128 characters
are valid, so at most about `48^{L/7} ≈ 2^{0.8 L}` words of length at most `L` are programs.
A universal prefix-free machine must give each of the `2^n` strings of length `n` a halting
program of length `n + O(log n)`, which is more than that. So the paper's Ω need not be a
Chaitin Ω (a halting probability of a universal machine, which is random).

With raw data bits, a fixed program text can read any self-delimiting input bit by bit and
simulate any prefix-free machine on it. That is the argument that this `U` is universal, so
that its Ω is a Chaitin Ω. **Both Turing universality and universality for prefix-free
machines are proved in Lean** (`U_turing_universal` and `U_ait_universal`, below), and so is
**the Martin-Löf randomness of Ω** (`omega_mlRandom`), with Chaitin's bound
`K(Ω↾n) ≥ n − c` (`chaitin`) on the way.

Everything else is as before: the instructions, canonical form, labels, the static `&`
prefix, `eof`/`fatal`, and exact data consumption.

## Layout

| file | contents |
|---|---|
| `Chaitin/Syntax.lean` | the 48-symbol alphabet, instructions, the character parser `feed`, the bit parser `BState.feedBit`, `parse`, `decode` |
| `Chaitin/Machine.lean` | `step`, `run`, `Halts`, `haltsWithin` |
| `Chaitin/Decide.lean` | `runCycle` (exact-repeat detection), `classify`, the unreachable-`%` decider `cfgDead`, the counter decider `counterDead`, their combination `stateVerdict`, and the fast explorer `exploreS` |
| `Chaitin/Potential.lean` | parser keys (`PState.norm`), the per-key tables `mkTables`, their check `Tables.ok`, the potential `Tables.pot`, `tailBounds`, and the per-character explorer `exploreC` with `tailBoundsC` |
| `Chaitin/Omega.lean` | `Ω`, `tail p`, Kraft's inequality over a finite alphabet, prefix-freeness of the domain |
| `Chaitin/Bounds.lean` | parser lemmas, `Classifier`, `Classifier.cycle`, `explore`, `explore_sound`, `exploreS_eq`, `omega_bounds`, hand-proof lemmas |
| `Chaitin/Tail.lean` | `feed_norm`, the potential bound `tail_le_pot`, and `omega_bounds` |
| `Chaitin/CharStep.lean` | splitting `tail` over a character (`tail_eq_chars`), `exploreC_sound`, `omega_bounds_char`, `omega_bounds_state`, `omega_bounds_base` |
| `Chaitin/Deciders.lean` | soundness of the two new deciders (`dead_of_cfgDead`, `counterDead_sound`, `stateVerdict_sound`), `Classifier.base`, `classifyFull` |
| `Chaitin/Examples.lean` | worked examples and the certified bounds |
| `Chaitin/Tests.lean` | hand-checked tests of the semantics, run by `lake build` |
| `Chaitin/Deep.lean` | the 51-, 52- and 63-bit certificates, in the non-default target `ChaitinDeep` |
| `Chaitin/Universal/Render.lean` | `Program.render`, `Program.WF`, and the round trip `decode_render` |
| `Chaitin/Universal/Asm.lean` | fragments with symbolic labels, `assemble`, the layout lemma `codeAt_assemble`, `program_WF` |
| `Chaitin/Universal/TM2.lean` | a compiler from Mathlib's TM2 machines to `U`, with its simulation proof |
| `Chaitin/Universal/Partrec.lean` | the input reader, `U_turing_universal`, `Uf`, `U_computes` |
| `Chaitin/Universal/Search.lean` | prefixes as numbers (`num`, `pre`) and the dovetailed domain search `exists_domSearch` |
| `Chaitin/Universal/AIT.lean` | the read-on-demand loop, `U_ait_universal`, `U_ait_computes`, `K`, `K_invariance` |
| `Chaitin/Universal/Tests.lean` | tests of the printer, the assembler, the compiler, the reader and the loop |
| `Chaitin/Random/Defs.lean` | `0 < Ω < 1`, the binary expansion `Ωbit`/`Ωpre`, Martin-Löf tests and randomness |
| `Chaitin/Random/Primcodable.lean`, `MachinePrimrec.lean`, `ParserPrimrec.lean` | `decode`, `step` and `run` are primitive recursive |
| `Chaitin/Random/Chaitin.lean`, `Computable.lean` | `U` is partial computable, its domain is c.e., and `K(Ω↾n) ≥ n − c` |
| `Chaitin/Random/KraftChaitin.lean`, `MartinLof.lean` | Kraft–Chaitin with one bit of slack, and `Ω` is Martin-Löf random |
| `Chaitin/U2/*.lean` | the machine U2 of Calude & Dinneen (2007): `Syntax`, `Machine`, the exact counter `Count` (`countU2`), and `Tests` |
| `Main.lean` | `lake exe omega`: halting counts per bit length, and bounds |

Words are `List Bool`. Program text is `Text = List Code` (`Code = Fin 128`), and
`Text.toBits` gives its 7-bit encoding. Write a word as `prog!"!a%" ++ [true]`: the bits of
the text `!a%`, then the data bit `1`.

## The parser

`BState.feedBit` reads one bit. In program mode it collects 7 bits into a character and passes
it to the character parser `feed`; in data mode the bit is appended to the data.

* A partial character is rejected as soon as no character of the 48-symbol alphabet starts
  with the bits read so far (`viable`). For example, no character starts with `0000`. This
  keeps the search tree small. `decode_eq_decodeLazy` proves it sound: `decode` agrees on
  every word with `decodeLazy`, which waits for all 7 bits before rejecting.
* A word that fails to parse has no extension that parses (`parse_eq_none_append`).

## Proving things

* **A word halts:** `halts_of_haltsWithin (n := steps) (by decide)`. Long words may need
  `decide +kernel`.
* **A word doesn't halt, or no extension of it halts:** take `classifyFull_sound fuel w` and
  rewrite with `classifyFull fuel w = .split` (the word itself doesn't halt) or `= .dead` (no
  extension halts), proved by `decide` (or `decide +kernel`). `classify` and `classify_sound`
  are the same for the exact-cycle classifier alone.
* **Hand proofs:** `not_halts_of_closed` takes an invariant on configurations that is closed under
  `step`. For "no extension halts", prove `Dead w` and add it to a classifier with
  `Classifier.override`. `Classifier.withFuel` re-runs one word with more fuel.
* **Bounds on Ω:** `omega_bounds C r lo hi (by native_decide)` gives
  `lo / 2^r ≤ Ω ∧ Ω ≤ hi / (tailE · 2^r)`, where `r` is a depth in bits and `tailE = 2^27`. To
  get `lo` and `hi`, run `lake exe omega bounds r`. For every prefix `p` that `C` can't settle,
  the explorer adds the potential bound on `tail p` (below) to the upper bound.
  `omega_bounds_plain` adds the full weight `2^{-|p|}` instead, which is Kraft's inequality on
  the prefix-free domain, and gives `lo / 2^r ≤ Ω ∧ Ω ≤ hi / 2^r`.
* **Faster bounds, one character at a time:** `omega_bounds_base fuel r lo hi (by native_decide)`
  gives the same kind of interval for `Classifier.base fuel`, from the per-character explorer
  `exploreC` (`tailBoundsC`). At a character boundary in program text with at least 7 bits left
  it feeds whole characters to `feed`, so it never visits the partial characters, which were
  most of the nodes (at 49 bits, about 22M of them against 3.5M boundaries). It only tries the
  characters the state's key accepts (`charTable`), minus letters past the next new register.
  In data mode, and with fewer than 7 bits left, it reads bit by bit like `exploreS`, so the two
  give the same bounds for `Classifier.base` (checked in the tests up to 35 bits and by the
  certificates at 49). `tail_eq_chars` is the step: at a boundary in program text, `tail p` is
  the sum over the alphabet of `tail (p ++ c)`, because no word ending inside the character
  halts and the 80 other 7-bit strings are rejected. `omega_bounds_char C` works for any
  classifier and builds the words for it; `omega_bounds_state` skips that for a classifier that
  ignores the word (`Classifier.StateOnly`, which `base` is). The classifier is never asked
  about a partial character, so an override on a word that ends inside one has no effect.
* **The potential bound** (`tail_le_pot`, the technique of the paper's §7): a halting word must
  finish its program text, so the words extending an unfinished text weigh much less than
  `2^{-|p|}`. At most 47 characters other than `%` keep the text going and `%` ends it, so at a
  character boundary `tail p ≤ 2^{-|p|} / 81` (`c = 1/128 + 47c/128`). The grammar is tighter
  in most states, so the bound is a table per parser *key*: the mode, with the finished
  instructions dropped, all 26 registers allowed, finished operands replaced by placeholders
  and numbers capped at 13, which leaves 613 keys. `feed_norm` proves that whatever `feed`
  accepts on a state it accepts on the state's key, with the same key afterwards. The table `T`
  comes from value iteration; `Tables.ok` checks that it is a super-solution,
  `∑_c T(key after c) ≤ 128 · T(key)` with `T = 1` after `%`, and that the partial sums `Q`
  used inside a character add up. Then `tail p · tailE ≤ 2^{-|p|} · pot s` by induction on a
  length cutoff, like `kraft_bounded`. The check runs inside `tailBounds`, once per call (about
  50 ms), and if it failed the bound would fall back to `2^{-|p|}`, so `omega_bounds` needs no
  extra hypothesis. `T(idle) ≈ 1/126.3`, after `?` it is about `1/1500`, and after `=` or `#`,
  which need a run of operands, it is below `2^{-20}`.
* **Classifiers:** `C.f rev s` is the verdict on the word `rev.reverse` given its parser state
  `s`, so the explorer (`exploreS`) never re-parses: it feeds one bit per child, and each node
  has two children. `exploreS_eq` proves it equal to the specification `explore`, which
  re-parses every prefix. `Classifier.override` and `withFuel` are keyed by word;
  `Classifier.ofWord` wraps a word-level verdict function.
* **The deciders in `Classifier.base`:** `Classifier.cycle` (parser failure, a run to `%`,
  `fatal` or `eof` within the fuel, an exact repeat of a configuration), then:
  * *Unreachable `%`* (`cfgDead`, sound by `dead_of_cfgDead`). The finished instructions after
    the static `&` prefix (`knownBody`) are a prefix of the body of every program that extends
    the word (`body_of_extend`). If the labels reachable from label 0 in their control-flow
    graph stay inside them, and none is `%` or `@`, no extension halts. This works on
    incomplete program text, for example `?0/…` or `!a?0(…`, and on complete programs that read
    forever, such as `!a?0%`. `@R` counts as a jump anywhere, so it always fails the check.
  * *Counters* (`counterDead`, sound by `counterDead_sound`), on complete programs. An abstract
    configuration (`AConf`) has a label, abstract registers, and the data bits known to come
    next, after which the input is arbitrary. A register is an exact value, a value known only
    mod 128, or anything. Comparisons and `(` only look at the low 7 bits, `)` of a non-exact
    value is anything, and exact values of at least `128·128` are widened to their low 7 bits.
    A worklist search (`aReach`, at most 1000 steps) collects the reachable abstract
    configurations; `aClosed` then checks that the set is closed under the abstract step
    (`aexec`) and that none of them is at `%` with no known data left. `AConf.Rel` relates
    abstract and concrete configurations, and `aexec_sound` shows that the abstract step covers
    the concrete one. So `(a,1?0%` is `dead`: `a` goes 0, 1, 129, then "1 mod 128".
* **Speed:** `Syntax`, `Machine`, `Decide` and `Potential` form the library `ChaitinCore`, which is compiled
  with `precompileModules`, so `native_decide` in modules built by `lake build` runs the
  explorer as native code instead of in the interpreter. A scratch file checked with
  `lake env lean` gets this only with
  `--load-dynlib=.lake/build/lib/libchaitin_ChaitinCore.dylib`; rebuild that file with
  `lake build ChaitinCore:shared` after changing the core.
* **A lower bound from explicit halting words:** `weight_le_omega_of_finset`.

Everything is proved; there is no `sorry`. `#print axioms` (checked with `#guard_msgs` in
`Examples.lean` and `Universal/Tests.lean`) shows only `propext`, `Classical.choice` and
`Quot.sound` for `omega_bounds`, `omega_bounds_plain`, `tail_le_pot`, `halts_prefixFree`,
`decode_eq_decodeLazy`, `decode_render`, `stateVerdict_sound`, `U_turing_universal`,
`U_ait_universal` and `K_invariance`. Each `native_decide` certificate adds one compiler-trust axiom,
`<theorem>._native.native_decide.ax_1_1`.

## Turing universality

`U_turing_universal`: for every partial computable `g : ℕ →. ℕ` there is a program text `t`
such that for every `n`, `U` halts on `t.toBits ++ encIn n` exactly when `g n` is defined, and
then, at the `%` that halts it, register `a` holds `outVal (g n)`. Equivalently
(`U_computes`), `Uf (t.toBits ++ encIn n) = g n`, where `Uf` is `U` as a partial function.

* `encIn n` is the binary digits of `n`, most significant first, each after a `1` bit, then a
  `0` bit.
* `outVal m` is the base-128 number whose digits, lowest first, are `4`/`3` for the binary
  digits of `m` (lowest first) and then `2`. It is injective (`outVal_injective`).

The proof compiles Mathlib's verified chain `Partrec` → `ToPartrec.Code` → a TM2 machine
(`Turing.PartrecToTM2`) into `U`. Each of the machine's four stacks is a register holding a
base-128 numeral, top symbol lowest, so push is `(R,s`, pop is `)R` and peek is a chain of
`=R,s,L`. The machine's local state is resolved at compile time, with one code block per
(label, state). A static prologue `&a,0&b,0…` declares the registers in canonical order, and
`decode_render` proves the parser reads the printed program back. The program for `g` is
noncomputable (it enumerates a `Finset` of labels), so it can't be printed; the tests compile
small hand-written TM2 machines instead.

## Universality for prefix-free machines

`U_ait_universal`: for every partial computable `C : Word →. ℕ` whose domain is prefix-free
there is a program text `σ` such that for every `x`, `U` halts on `σ.toBits ++ x` exactly when
`C x` is defined, and then register `a` holds `outVal (C x)`. Equivalently (`U_ait_computes`),
`Uf (σ.toBits ++ x) = C x`. With `K V y` the length of a shortest `w` with `y ∈ V w` (in `ℕ∞`),
`K_invariance` gives `K Uf y ≤ K C y + 7·|σ|` for every `y`.

The program `σ` keeps the prefix `p` read so far in a register, as the number `num p` (the
binary digits `1`, then `p`), and loops: it runs a compiled domain search on `p`, which looks
by dovetailing over `Nat.Partrec.Code.evaln` for an extension of `p` in the domain of `C` and
returns how many bits it adds. If that is `0`, `p` is in the domain, and `σ` runs a compiled
machine for `C` on `p` and stops at its `%`; otherwise it reads one more bit and loops.
Prefix-freeness means that on a proper prefix of a word in the domain the search never
answers `0`, so `σ` reads exactly that word. No blocking-read characterization of prefix-free
machines is needed.

## Ω is Martin-Löf random

`Ωpre n` is the first `n` bits of `Ω`, read with floors (`val (Ωpre n) = ⌊2ⁿ Ω⌋`), so no
dyadic case split is needed. A Martin-Löf test is a uniformly c.e. family `V k` of sets of
words whose open sets have measure at most `2^{-k}`, the measure being the weight of the
minimal elements. Proved, in `Chaitin.Random`:

* `omega_pos`, `omega_lt_one`: `0 < Ω < 1`.
* `Uf_partrec'`, `halts_re`: `U` is partial computable and its domain is c.e., because
  `decode` and `run` are primitive recursive.
* `chaitin : ∃ c, ∀ n, n ≤ K Uf (encode (Ωpre n)) + c`: from `Ω↾n` a machine finds every
  halting word shorter than `n` and outputs a number with no shorter program.
* `kraft_chaitin`: requests `(dᵢ, yᵢ)` of total weight `≤ 1` are met with `K(yᵢ) ≤ dᵢ + 1 + c`.
* `omega_mlRandom : MLRandom Ωbit`: a test covering `Ω` would compress `Ω↾m` by any
  constant.

## Current results

```
lake exe omega table 56     # halting counts per bit length
lake exe omega bounds 56    # ~5 s natively (per-character explorer)
lake exe omega compare 49   # also the per-bit explorer and the plain bound
lake build ChaitinDeep      # the 51-, 52- and 63-bit certificates (~97 s)
```

* `Examples.lean` certifies depths 21, 28, 42, 49 and 56 bits; `Deep.lean` (target
  `ChaitinDeep`) certifies 51, 52 and 63. The per-character explorer (`omega_bounds_base`) gives
  the same intervals as the per-bit one, 5–10× faster. Depth 63 (55 s natively) fixes 41 bits:
  `0.00000010000001000010000010000111011100110`. Depth 49 (0.8 s under
  `native_decide`) gives `4433497744722/2^49 ≤ Ω ≤ 595053996467295808768/(2^27·2^49)`, which
  fixes the first 32 bits of Ω: `0.00000010000001000010000010000111`. The gap is
  `15479.2/2^49`; the plain bound's was `3170349/2^49` (27 bits), so the potential bound makes
  it 205 times smaller. Of what is left, 241 is complete programs with no data bits yet (counted
  at full weight) and the rest is unfinished text.

  | depth | plain upper bound | bits | potential upper bound | bits | gap, plain → potential |
  |---|---|---|---|---|---|
  | 21 | `16759/2^21` | 12 | `2216882494848/(2^27·2^21)` | 18 | 244 → 2.06 |
  | 28 | `2116507/2^28` | 16 | `283745378741120/(2^27·2^28)` | 23 | 2453 → 13.8 |
  | 42 | `34636991559/2^42` | 23 | `4648859516974925312/(2^27·2^42)` | 28 | 290466 → 1422.0 |
  | 49 | `4433500915071/2^49` | 27 | `595053996467295808768/(2^27·2^49)` | 32 | 3170349 → 15479.2 |
  | 51 | `17734000490176/2^51` | 27 | `2380215985868370457700/(2^27·2^51)` | 32 | 9510344 → 60966.8 |
  | 52 | `35468000980352/2^52` | 27 | `4760431971736740915400/(2^27·2^52)` | 32 | 19020648 → 121893.6 |
  | 56 | `567487746066533/2^56` | 28 | `76166911309161889361792/(2^27·2^56)` | 37 | 34707239 → 168365.7 |
  | 63 | `72638427054198582/2^63` (lower) | – | `9749364644954594548334720/(2^27·2^63)` | 41 | – → 1835286.7 |

  Gaps are in units of `2^{-depth}`. The lower bounds are unchanged. Depths 50–55 gain nothing
  over 49 (the gap in units of `2^{-49}` stays at about 15237): inside a character the potential
  already sums over the characters it can become, so the gap only shrinks when a character is
  finished and the deciders can kill or settle the new texts. Depth 56 (about 5 s natively, 8 s
  under `native_decide`) fixes 37 bits, `0.0000001000000100001000001000011101110`. The tables
  add about 0.3 s per certificate. Native time per depth: 49 bits 0.5 s, 56 bits 5 s, 63 bits 55 s.
* With the plain bound, the two deciders (unreachable `%` and counters) made the upper bound at
  49 bits smaller by 71538/2^49: the unreachable-`%` check alone removes 54576 and the counter
  check alone 33936. No word is `unknown`, and no complete program that reads keeps data mass in
  the gap.
* Halting words per bit length (fuel 100). No word up to 56 bits is `unknown` any more: the
  counter decider settles the 18 at 49 bits and 243 at 56 bits that exact-cycle detection left,
  all counters such as `(a,1?0%`, `(a,1@b%` and `/(a,1?1%`. The halting counts did not change.

  | bits | 7 | 14 | 21 | 22 | 28 | 29 | 35 | 36 | 37 | 42 | 43 | 44 | 49 | 50 | 51 | 52 | 56 |
  |---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
  | halting | 1 | 1 | 3 | 2 | 6 | 4 | 46 | 18 | 8 | 293 | 48 | 24 | 978 | 406 | 132 | 40 | 4030 |

  Every other length up to 56 has none.

### Tests

`Chaitin/Tests.lean` is part of `lake build`, so a failing test fails the build. It has:

* a halting word for each instruction (both branches of `=` and `#`, both operand kinds of
  `(`), the static `&` prefix and its labels, registers read before they are written, data
  reads, and the paper's §5 example, each with a comment saying why it halts;
* a non-halting word for each failure mode: eof, unread data, a bad `@` target, an exact
  cycle, a counter (by a hand invariant), a label out of range, non-canonical registers, a
  leading zero, a constant above 127, a character outside the alphabet, and a partial
  character no alphabet character extends;
* the counter decider on counters through `?`, `@` and `=`, and on a counter that only the data
  bit `1` leads to; the unreachable-`%` decider on `!a?0%` and on incomplete text (`?0/`,
  `!a?0(`); and for each decider, words it must not call `dead` because they or an extension
  halt;
* `decode` and `parse` spot checks, including early rejection of partial characters;
* the potential bound: the uniform constant `1/81`, that the tables pass `Tables.ok` and are
  never above `1/81`, hand-derived table entries (`T(idle)` as a super-solution of its own
  equation, `T()) = ⌈26·T(idle)/128⌉`, a partial character after the bits `0100`), and the
  bound after `)a` against an exhaustive count of 28 more bits;
* the halting words of every length up to 29 bits, derived by hand and listed in the file;
* counts for 30–44 bits and 49 bits, frozen from the implementation (not hand-checked).

If a semantics change alters an expected value, derive the new value by hand before updating
the test.

## Historical: the paper's 7-bit data

Before the switch to raw bits, words were lists of 7-bit characters and the data followed `%`
as the characters `0`/`1`, with `Ω = ∑_{w halts} 128^{-|w|}`. Results then:

* Depth 8 characters (every word of at most 56 bits, about 8 s) gave
  `567453336721004/128^8 ≤ Ω ≤ 567453371830873/128^8`, which fixed the first 28 bits of that
  Ω: `0.0000001000000100000110001000…`.
* At depth 6 the lower bound was exactly the paper's `Ω^42`, and the interval fixed 23 bits.

The paper (§5) leaves some details open. This repo resolves them as follows; see the docstring
of `Chaitin/Syntax.lean`:

* registers start at 0 and may be read before they are written;
* the `k`-th register to appear must be the `k`-th letter;
* numbers have no leading zeros, and constants are at most 127;
* labels must name an instruction, and label 0 is the first instruction after the leading run
  of static `&` instructions;
* the data must be read exactly (now as raw bits; in the paper as `0`/`1` characters).

With these choices, the 7-bit-data halting counts matched Table 1 exactly for 7–42 bits (1, 1,
3, 8, 50, 311). From 49 bits on they didn't: 1034 vs 1012 at 49 bits, 4460 vs 4382 at 56, and
19822 vs 19164 at 63. After the switch to raw bits, the old accounting (a word with `k` program
characters and `m` data bits counted as `k + m` characters) still gave these counts up to 56
bits, so the program-text semantics did not change. That check has since been replaced by
`Chaitin/Tests.lean`. Table 1 is consistent with the paper's printed Ω approximations, so the
paper's interpreter has some rule this one doesn't, and that rule first matters for
7-character programs. Also, arXiv v1 printed different Ω bits from v3, so the authors'
implementation changed between versions.

Programs that use `=`/`#` all first appear at 49 bits, which makes those instructions the main
suspect, but no simple reading of them accounts for the counts. The likely sources for the
missing rule are Shu's thesis, CDMTCS report 167, and the published version; none of them is
online.

## The machine U2 (Calude & Dinneen 2007)

`Chaitin.U2` is the machine U2 of Calude & Dinneen, *Exact Approximations of Omega Numbers*
(IJBC 17(6), 2007; CDMTCS report 293): 16 symbols of 4 bits (`a`–`h + , = & ! % 0 1`), the
instructions `=R1,X,R3` (jump to the label held in `R3` if `R1 = X`), `&R1,X`, `+R1,X`, `!R1`
(read one raw bit) and `%`, and words of `4·|text| + |data|` bits. It is separate from `U`. The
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
not yet proved sound in Lean. `bruteU2`, which runs every parsed word with `run`, gives the
same counts up to 29 bits (in the tests).

Results:

* **Every count from 1 to 61 bits equals Table 2**, and every length is exact (no undecided
  run). So the paper's semantics are the ones above, and no alternative reading was needed.
  The readings the counts rule out: a constant as `R3` (28 bits would have 15, not 10),
  plain lexicographic register names, where `aa` comes right after `a` (24 bits would have 6,
  with `&a,aa%` and `+a,aa%`), and forbidding a read of a register before it is written
  (20 bits would lose `&a,b%` and `+a,b%`).
  Single-letter register names give the same counts up to 61 bits, since a ninth register
  needs at least 20 symbols.
* **The partial sums `Ω^k_{U2}` agree with all 61 lines printed in §6.**
* **No halting word of up to 75 bits executes `=` more than 39 times**, so the paper's cutoff
  of 1000 branches lost nothing in this range. The most is `!a=a,b,a%` with data `0…01`.
* **Every count up to 75 bits is exact.** From 62 bits the paper gives lower bounds. Ours are
  the paper's plus 9 at each of 62–67 bits, which fits the 9 prefixes of 61 bits (§6, `M'_61`)
  that it did not extend and that halt once per further length, and larger from 68 bits, where
  its unextended prefixes of 67 bits start to count:

  | bits | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 |
  |---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
  | exact | 153260 | 663552 | 263041 | 832881 | 441586 | 819176 | 1012067 | 1376864 | 5930765 | 2600862 | 11538156 | 7063669 | 15704835 | 9097745 |
  | Table 2 (lower bound) | 153251 | 663543 | 263032 | 832872 | 441577 | 819167 | 805542 | 1235011 | 5463760 | 2229745 | 10462631 | 6092344 | 12432992 | 4798158 |

  At 76 bits 4 runs are undecided, such as `+a,b+c,b+b,1=a,c,d%`: `a` and `c` both grow by
  the growing `b`, so they stay equal, which differences known only from exact values cannot
  show. A relational domain (linear equalities between registers) would settle them.

## Next steps

* Milestone 3 of `docs/universality-plan.md` is proved: `Ω` is Martin-Löf random
  (`Chaitin.Random.omega_mlRandom`). Possible follow-ups: the converse direction of
  Levin–Schnorr (needs the exact Kraft–Chaitin theorem), `Ω` not dyadic as a corollary, and a
  bridge from `coverMeasure` to Mathlib's product measure on `ℕ → Bool`.
* Tighter potentials. At 49 bits the gap of 15479 (units of `2^{-49}`) splits as: 12852 at
  prefixes in a label slot (`…?1`, `…=a,0,`), 1222 at `idle`, 241 in data mode (complete
  programs with no data bits yet, at full weight) and 1164 elsewhere. A label slot is worth
  about `T(idle)` plus the chance of more digits (`T(?1) ≈ 1.08·T(idle)`), so the per-key
  grammar has little left to give there. Keys that remembered the largest label so far, which
  forces a minimum number of instructions, would cut only the digit part, under 10%. Allowing all
  26 registers costs about 0.5%. Most of the gap is texts that could still halt, and only reading
  further (or a decider that reasons about the text so far) removes it.
* Speed for deeper certificates: the per-character explorer costs about 10× per character
  (0.5 s, 5 s, 55 s at 49, 56, 63 bits). Most of the time is allocating parser states, `feed`,
  candidate bookkeeping and `Mode.idx`; the deciders and the potential lookup are about 15% each.
  A 70-bit certificate needs about another 3× (an unboxed key index in the state, fewer
  allocations in `feed`), or a separate slower target.
* Deciders for words still unsettled at larger depths: `@R` whose targets are only the labels
  stored by `^` (the counter decider already tracks exact values, but the unreachable-`%`
  check treats `@` as a jump anywhere), and an abstract run of incomplete text.
* Find the missing semantic rule of the paper's machine (see above).
