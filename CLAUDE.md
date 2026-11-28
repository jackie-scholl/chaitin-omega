# Chaitin Ω in Lean

Lean 4.36 + Mathlib v4.36.0. The toolchain is in `~/.elan/bin`, which is not on `PATH` by default:
prefix commands with `export PATH=$HOME/.elan/bin:$PATH;`.

- Build the library: `lake build`. Build the enumerator: `lake build omega`, then run
  `.lake/build/bin/omega table N` or `.lake/build/bin/omega bounds N`.
- Check a single file: `lake env lean Chaitin/Foo.lean`. Rebuild its imports first
  (`lake build Chaitin.Bar`), or it sees stale `.olean`s.
- Commit after every tested change: once `lake build` (which runs the tests in
  `Chaitin/Tests.lean`) and `lake build omega`, if `Main.lean` or the core changed, succeed,
  commit right away with a short message. Never commit an untested or failing tree. Subagents follow the same
  rule unless their brief says otherwise.
- No `sorry` in committed code. Run `#print axioms` on new headline theorems. `native_decide` is
  fine for certificates; prefer `decide` for small facts.
- Keep the computational core (`Syntax`, `Machine`, `Decide`) free of Mathlib.
- Any change to the semantics in `Syntax.lean` or `Machine.lean` must keep the tests in
  `Chaitin/Tests.lean` passing (via `lake build`), and must update the "decisions" list in the
  `Syntax.lean` docstring and in the README. If the change alters an expected test value,
  derive the new value by hand; never just copy what the code now gives.
- Mathlib has deprecated the `ENNReal.`-prefixed tsum lemmas. Use the generic names
  (`tsum_eq_add_tsum_ite`, `tsum_prod'`, `sum_le_tsum`, `tsum_eq_iSup_sum`), and use `gcongr`
  instead of `mul_le_mul_left'`.
