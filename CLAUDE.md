# Chaitin Ω in Lean

Lean 4 + Mathlib, at the versions in `lean-toolchain` and the Mathlib `rev` in `lakefile.toml`.
The toolchain is in `~/.elan/bin`, which is not on `PATH` by default: prefix commands with
`export PATH=$HOME/.elan/bin:$PATH;`.

**Time limit: never, ever run a command that can take more than 3 minutes without explicit
permission from the owner.** This covers builds, certificate generation and `omega` runs, by
people and by agents. Agents wrap every long command in `timeout 180`, and when it hits the
limit, they stop and report it instead of retrying with a longer one. The only reason for a long
run is a specific bound the owner asked for; everything else must be fast. To learn what a deep
run would cost, estimate it, don't run it: before any deep run, run
`omega u2-estimate-best R t td` (itself well under 3 minutes) and show the owner the estimate.
The cap is on total waiting, not per command: never re-run the same build or computation to push
it through in 180 s pieces. Re-running a build after changing code is fine.

**Optimizations must pay off.** Keep one only if it pays off on the measured metric: precision
gained against the time ratio, where one more depth step gives about +0.8 precision for 1.5–2×
the time. To judge it at a depth too deep to run, add its variant to `variants` in
`Chaitin/U2/Compare.lean` and run `omega u2-compare R default <variant>` at that depth; don't
guess.

The project's machine is U2 (`Chaitin/U2/`), with the machine-independent theory in
`Chaitin/Computability/` and the machine-independent compiler pieces (TM2 stacks, the
`PartrecToTM2` layout) in `Chaitin/Compile/`. The certificates are in `Certificates/` (only ones that
are fast to regenerate: a slow one is removed), the tests in
`ChaitinTest/` and `ChaitinFileTest/`, the headline statements over Mathlib alone in
`Challenge.lean` and `Challenge/`, and the solution that `lake comparator` checks against them,
with the axioms of each theorem of `comparator.json` pinned, in `Statements.lean`. The
`omega` executable is `Main.lean`, which runs U2's commands from `Chaitin/U2/Commands.lean`, the
list of the command tables that each command module exports (`Cli.lean`, `Estimate.lean`,
`Compare.lean`, `Study.lean`, `Gap.lean`, `HaltFrac.lean`, `Bench.lean`, `CostFit.lean`), with
helpers in `Chaitin/Cli.lean`. A run goes through the frontier (`Chaitin/U2/Frontier.lean`), the plan and cache (`Run.lean`) and the
proved slice valuation (`ParRun.lean`); the certificate text of `u2-chunks-best` is in
`Chaitin/U2/ChunkGen.lean`. After changing that text, rerun
`omega u2-chunks-best 32 --slices 3 --module ChaitinTest.Chunks` from the repository root, or
`ChaitinTest/U2/Cli.lean` fails.

- Build everything: `lake build` (the library, `ChaitinCert`, the certificates, `Statements` and
  the `omega` executable); `lake test` builds the tests and `lake lint` runs Batteries' linters.
  Then run `.lake/build/bin/omega u2-table N` or `.lake/build/bin/omega u2-best R`.
- Check a single file: `lake env lean Chaitin/U2/Foo.lean`. Rebuild its imports first
  (`lake build Chaitin.U2.Bar`), or it sees stale `.olean`s.
- `lake build` runs Mathlib's standard linters on the modules that import Mathlib (the ones
  turned off, and why, are in `lakefile.toml`). Keep the build free of warnings: `lake build
  --wfail` and `lake test --wfail` must pass.
- Every library file starts with `module` (`public import`s, `@[expose] public section` where
  proofs or certificates unfold or evaluate the code, and a `meta import` of each module whose
  code `#eval`, `#guard` or `native_decide` runs). The exceptions are `Statements.lean`, the
  tests, the `native_decide` certificates and the generated chunk files. A module can only import
  modules.
- `lake comparator` checks the project's headline theorems against `Challenge.lean`, which
  imports only Mathlib (`comparator.json` lists them). It is CI's job: CI runs it sandboxed by
  bubblewrap on Linux, which is what makes it an audit. Don't run `lake comparator` or
  `lake build ComparatorTest` locally (on macOS they would run unsandboxed). When a headline
  statement or a definition it uses changes, still update `Challenge/` and `comparator.json` to
  match; locally, `lake test` checks the challenge's copies (`ChaitinFileTest/Challenge.lean`)
  and `lake build` checks the axioms pinned in `Statements.lean`, which a theorem added to
  `comparator.json` needs.
- Commit after every tested change: once `lake build` and `lake test` (the tests in
  `ChaitinTest/` and `ChaitinFileTest/`) succeed, and `lake lint` if declarations changed, commit
  right away with a short message. Never commit an untested or failing tree. Subagents follow the
  same rule unless their brief says otherwise.
- Remove a worktree (e.g. under `~/wt/`) as soon as nobody is changing it any more, i.e. once its
  branch is merged or abandoned. Keep the branch, or a tag for unmerged work (e.g.
  `archive/<name>`), in git so nothing is lost. Before removing a worktree, commit or archive any
  uncommitted work in it.
- No `sorry` in committed code. Run `#print axioms` on new headline theorems. `native_decide` is
  fine for certificates; prefer `decide` for small facts.
- Keep the computational core free of Mathlib: the modules of the `ChaitinCore` roots in
  `lakefile.toml` (U2's `Syntax`, `Machine`, `Best` and the others). `ChaitinFileTest/Core.lean`
  checks this: a new core module starts with `module` and goes in the `ChaitinCore` roots in
  `lakefile.toml` and in the imports of that test.
- Any change to the semantics in U2's `Syntax.lean` or `Machine.lean` must keep its tests
  (`ChaitinTest/U2/Basic.lean`) passing (via `lake test`), must update the "decisions" list in
  the `Syntax.lean` docstring (and its one-sentence summary in `docs/RESULTS.md`, under "The
  machine U2", if a decision changes), and must keep the `*_primrec` proofs in `Chaitin/U2/Random/`
  passing. Most of them unfold the original definition and run `primrec`; `run` and
  `BState.feedProg` go through hand copies in `Chaitin/U2/Random/Copies.lean` (an iteration,
  and `decode₂` in place of a dependent `if`), which the build checks against the originals
  with `*_eq` lemmas there. Update those copies to match, and the challenge's hand copy of both
  files, `Challenge/Core.lean` (`ChaitinFileTest/Challenge.lean`, run by `lake test`, and
  `lake build ComparatorTest` fail until it matches), and fix whatever of these breaks. If the
  change alters an expected test value, derive the new value by hand; never just copy what the
  code now gives.
- Mathlib has deprecated the `ENNReal.`-prefixed tsum lemmas. Use the generic names
  (`tsum_eq_add_tsum_ite`, `tsum_prod'`, `sum_le_tsum`, `tsum_eq_iSup_sum`), and use `gcongr`
  instead of `mul_le_mul_left'`.
