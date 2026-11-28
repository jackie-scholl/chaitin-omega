# Plan: universality of `U` in Lean

Three milestones, each building on the one before:

1. **Turing universality.** Every partial computable `g : ℕ →. ℕ` is computed by some program
   text of `U`, on a self-delimiting encoding of the argument.
2. **AIT universality.** For every partial computable `C : Word →. ℕ` with a prefix-free
   domain, there is a program text `σ` with `U (σ ++ x) = C x` for all `x`, so
   `K_U(y) ≤ K_C(y) + 7|σ|`.
3. **Ω_U is Martin-Löf random.**

## Status

**Milestones 1 and 2 are proved**, with only `propext`, `Classical.choice` and `Quot.sound`:
`Chaitin.Universal.U_turing_universal` and `U_computes` (milestone 1), and
`U_ait_universal`, `U_ait_computes` and `K_invariance` (milestone 2). Components B (printer),
the assembler, C (TM2 compiler) and D (reader and `PartrecToTM2` instantiation) are done, with
no `sorry`. The reader lives in `Partrec.lean` rather than a separate `Reader.lean`.
Milestone 3 has not started.

The route for milestone 1 reuses Mathlib's verified chain from `Partrec` to a 4-stack TM2
machine and adds one generic compiler from TM2 to `U`. Each TM2 stack becomes a `U` register,
used as a stack of base-128 digits.

## Mathlib names this relies on

All checked against `.lake/packages/mathlib` (v4.36.0).

| name | file | use |
|---|---|---|
| `Nat.Partrec'.part_iff₁ : Partrec' (fun v => f v.head) ↔ Partrec f` | `Computability/PartrecBasis.lean:151` | `Partrec` to `Partrec'` |
| `Turing.ToPartrec.Code.exists_code : Nat.Partrec' f → ∃ c, ∀ v, c.eval v.1 = pure <$> f v` | `TuringMachine/Config.lean:272` | to `ToPartrec.Code` |
| `Turing.PartrecToTM2.tr`, `init`, `halt`, `trList`, `trNat`, `Γ'`, `K'`, `Λ'` | `TuringMachine/ToPartrec.lean` | the TM2 machine |
| `Turing.PartrecToTM2.tr_eval : eval (TM2.step tr) (init c v) = halt <$> c.eval v` | `ToPartrec.lean:942` | its correctness |
| `Turing.PartrecToTM2.codeSupp`, `tr_supports` | `ToPartrec.lean:1042, 1274` | finite label set |
| `Turing.TM2.Stmt`, `stepAux`, `step`, `SupportsStmt`, `Supports`, `step_supports` | `TuringMachine/StackTuringMachine.lean:125–265` | TM2 semantics |
| `StateTransition.eval`, `Reaches`, `mem_eval` | `Computability/StateTransition.lean` | TM2 runs, simulated step by step in `TM2C` |
| `Nat.bits` | `Data/Nat/Bits.lean:131` | input encoding |
| `REPred` | `Computability/RE.lean:157` | milestone 3 (c.e. tests) |

Facts about the Mathlib machine that shape the design:

* `tr : Λ' → TM2.Stmt (fun _ : K' => Γ') Λ' (Option Γ')`. The stacks share one alphabet, so
  the compiler handles a single alphabet `Γ` instead of a dependent `Γ : K → Type`.
* `Γ'` has 4 symbols (`consₗ cons bit0 bit1`), `K'` has 4 stacks (`main rev aux stack`), and
  the local state `σ = Option Γ'` has 5 values.
* `Λ'` is infinite (it holds functions `Γ' → Bool`), but `codeSupp c k : Finset Λ'` is closed
  under the machine's jumps (`tr_supports`). The compiler takes a `List Λ` of labels, which
  for the existence theorem is `(codeSupp c .halt).toList` (noncomputable, which is fine).
* `halt v = ⟨none, none, K'.elim (trList v) [] [] []⟩`, so when the machine halts, the output is
  on `main` and the other three stacks are empty. This lets milestone 2 call the machine again.

## Encodings and invariants

* **Stack in a register.** For a symbol map `sym : Γ → ℕ` with values in `1..127`, a stack
  `[x₁, …, xₘ]` (top first) is the number `enc l = sym x₁ + 128·(sym x₂ + 128·(…))`. Then
  push `x` is `(R,sym x`, pop is `)R`, the top is `R mod 128` (`0` if and only if the stack is
  empty), and peek is a chain of `=R,sym γ,L`. For `PartrecToTM2`, `sym` sends `consₗ cons bit0
  bit1` to `1 2 3 4`, and `main rev aux stack` are registers `a b c d`.
* **Local state.** `σ` is finite and known at compile time: there is one code block for each
  pair (label, local state). `load`, `branch` and the state argument of `goto` are evaluated by
  the compiler, and `peek`/`pop` dispatch on the runtime top symbol to code compiled for each
  possible new state. Statements are compiled as trees (no sharing). This is exponential in
  statement depth, but `tr`'s statements are shallow and size doesn't matter for existence.
* **Register order.** The text starts with the static prologue `&a,0&b,0…`, which declares the
  registers in canonical order and occupies no labels. No body instruction is `&`, so the
  prologue ends exactly where it should, and `P.init = replicate N 0`.
* **Input** (milestone 1): `encIn n = (Nat.bits n).reverse.flatMap (fun b => [true, b]) ++
  [false]`: each binary digit of `n`, most significant first, after a `1` flag, ending with a
  `0` flag. `2·⌊log₂ n⌋ + 3` bits. A hand-written reader pushes `cons`, then each digit, onto
  `main`, giving `trList [n]` (most significant digit at the bottom), and reads the data
  exactly, as `%` requires.
* **Output.** When `U` executes `%`, register `a` holds `enc (trList [m]) = outVal m`, the
  base-128 number with digits (lowest first) `4`/`3` for the binary digits of `m` (lowest
  first), then `2`. `outVal` is injective. Because `run` returns a bare `.halt`, the output is
  read from the configuration at which `step` returns `.halt`.

## Exact statements

```lean
namespace Chaitin.Universal

/-- `w` halts and, at the `%` that halts it, register `a` holds `y`. -/
def HaltsWith (w : Word) (y : ℕ) : Prop :=
  ∃ P d, decode w = some (P, d) ∧ ∃ n c, run P n (P.start d) = .next c ∧
    step P c = .halt ∧ c.get 0 = y

-- Milestone 1 (proved)
theorem U_turing_universal (g : ℕ →. ℕ) (hg : Partrec g) :
    ∃ t : Text, ∀ n : ℕ,
      (Halts (t.toBits ++ encIn n) ↔ (g n).Dom) ∧
      ∀ m ∈ g n, HaltsWith (t.toBits ++ encIn n) (outVal m)

-- `U` as a partial function (proved: `HaltsWith.unique`, `mem_Uf`)
noncomputable def Uf (w : Word) : Part ℕ :=
  ⟨∃ m, HaltsWith w (outVal m), fun h => Classical.choose h⟩
theorem U_computes (g : ℕ →. ℕ) (hg : Partrec g) :
    ∃ t : Text, ∀ n : ℕ, Uf (t.toBits ++ encIn n) = g n

-- Milestone 2 (proved)
theorem U_ait_universal (C : Word →. ℕ) (hC : Partrec C) (hpf : PrefixFree fun x => (C x).Dom) :
    ∃ σ : Text, ∀ x : Word,
      (Halts (σ.toBits ++ x) ↔ (C x).Dom) ∧ ∀ m ∈ C x, HaltsWith (σ.toBits ++ x) (outVal m)
theorem U_ait_computes (C) (hC) (hpf) : ∃ σ : Text, ∀ x : Word, Uf (σ.toBits ++ x) = C x

noncomputable def K (V : Word →. ℕ) (y : ℕ) : ℕ∞ := ⨅ (w : Word) (_ : y ∈ V w), (w.length : ℕ∞)
theorem K_invariance (C) (hC) (hpf) : ∃ σ : Text, ∀ y, K Uf y ≤ K C y + 7 * σ.length

-- Milestone 3
def MLTest (V : ℕ → Set Word) : Prop :=
  REPred (fun p : ℕ × Word => p.2 ∈ V p.1) ∧ ∀ k, (∑' w, if w ∈ V k ∧ minimal then weight w) ≤ 2⁻¹ ^ k
def MLRandom (x : ℕ → Bool) : Prop :=
  ∀ V, MLTest V → ∃ k, ∀ w ∈ V k, ¬ w.IsPrefixOf x
theorem omega_mlRandom : MLRandom Ω.bits
```

**Milestone 2: the class of machines.** `C : Word →. ℕ` is `Partrec` (with Mathlib's
`Primcodable` structure on `List Bool`) and its domain is prefix-free. Outputs are natural
numbers, read from register `a` through `outVal`, as in milestone 1; a machine with outputs in
another `Primcodable` type can be composed with `encode`. This is the usual class of prefix-free
machines: no "blocking-read" (self-delimiting) characterization is needed, because the domain
search below turns any prefix-free partial computable function into a machine that reads its
input on demand. `K` takes values in `ℕ∞`, with `⊤` for outputs that have no program.

**Milestone 2: the construction** (`Search.lean`, `AIT.lean`). A prefix `p` is the number
`num p`, the binary digits `1` then `p`, so appending a bit is `N ↦ 2N + b`, which is a push of
`bit0`/`bit1` on the stack `trList [N]`; `pre` reads `p` back (`pre_num`, `pre_computable`).
`exists_domSearch` gives a partial computable `s` with `(s N).Dom ↔ ∃ u, (C (pre N ++ u)).Dom`
and, for `m ∈ s N`, `m = 0 ↔ (C (pre N)).Dom`: it is `Nat.rfindOpt` over pairs `(u, k)`,
succeeding with `u.length` when `evaln k c (encode (pre N ++ u))` is defined, for a code `c` of
`C`. Both `s` and `C ∘ pre` go through `PartrecToTM2` and are compiled with `specAt c base
onHalt`, so each machine halts by jumping to a chosen fragment rather than to `%`. The
fragments are:

| fragment | code | role |
|---|---|---|
| 0 | `(e,2(e,4?⟨1⟩` | `e := trList [num []]` |
| 1 | `&a,e`, jump to the search | loop head |
| 2 | `=a,2,⟨3⟩!f=f,1,+5(e,3?⟨1⟩(e,4?⟨1⟩` | test: `outVal m` has lowest digit `2` iff `m = 0`; else read a bit and push it (`⟨i⟩` is fragment `i`, `+5` offset 5) |
| 3 | `&a,e`, jump to the output machine | `p` is in the domain |
| 4… | the search's blocks, halting to fragment 2 | |
| … | the output machine's blocks, halting to the final `%` | |

Registers `a b c d` are the machines' stacks, `e` the prefix and `f` the bit read. A compiled
machine leaves its other three stacks empty, so it can be called again (`machine_run`).
`from_loop` is an induction on the unread data: from the loop with `p` read and `rest` left,
`U` halts with `outVal v` when `v ∈ C (p ++ rest)`, and never halts when `C (p ++ rest)` is
undefined. Prefix-freeness is used twice: the search on a proper prefix of a word in the domain
never answers `0`, and when it answers `0` on `p`, an unread `rest` makes the final `%` fail.

Milestone 3 is stated as `MLRandom` of the binary expansion (`Ω < 1` and Ω is irrational, so the
expansion is unique). The proof goes through Chaitin's `K_U(Ω↾n) ≥ n − c` plus either the
Levin–Schnorr theorem or a direct Solovay-test argument, and needs the Kraft–Chaitin
(machine-existence) theorem. None of these are in Mathlib.

## Module layout

| module | contents | default build |
|---|---|---|
| `Chaitin/Universal/Render.lean` | `Instr.render`, `Program.render`, `Program.WF` (decidable), `decode_render` | yes, once sorry-free |
| `Chaitin/Universal/Asm.lean` | symbolic labels `Lbl`, `AInstr`, `Frag`, `assemble`, `addr`, the layout lemma `codeAt_assemble`, per-instruction step lemmas, `Reach`/`Reach1` | yes |
| `Chaitin/Universal/TM2.lean` | `StackEnc` (registers, `sym`), `enc`, `compileStmt`, `dispatch`, `compileTM2`, `stmt_sim`, `tm2_respects` | yes |
| `Chaitin/Universal/Partrec.lean` | `encIn`, `outVal`, the reader and `reader_loop`, the instantiation with `PartrecToTM2`, `U_turing_universal`, `Uf`, `U_computes` | yes |
| `Chaitin/Universal/Search.lean` | `num`, `pre`, `pre_computable`, `search` over `evaln`, `exists_domSearch` | yes |
| `Chaitin/Universal/AIT.lean` | `specAt`-placed machines (`machine_run`), the loop program `aitProg`, `from_loop`, `U_ait_universal`, `U_ait_computes`, `K`, `K_invariance` | yes |
| `Chaitin/Universal/Tests.lean` | `decide`/`#guard` checks: render/decode round trips, a tiny assembled program run, the loop with stub machines | yes |

These import `Chaitin.Bounds` (for `decode_eq_decodeLazy`) and Mathlib. The core (`Syntax`,
`Machine`, `Decide`) is not changed.

## The assembler

```lean
inductive Lbl | ext (i : ℕ) | loc (n : ℕ)          -- fragment i / offset n in this fragment
inductive AInstr | goto (l : Lbl) | eq (r : ℕ) (x : Operand) (l : Lbl) | right (r : ℕ)
  | left (r : ℕ) (x : Operand) | read (r : ℕ) | halt | …   -- `Instr` with `Lbl` labels
abbrev Frag := List AInstr

def addr (fs : List Frag) (i : ℕ) : ℕ := ((fs.take i).map List.length).sum
def AInstr.resolve (fs : List Frag) (base : ℕ) : AInstr → Instr   -- ext i ↦ addr fs i, loc n ↦ base + n
def assemble (fs : List Frag) : List Instr := (fs.zipIdx).flatMap fun (f, i) => f.map (·.resolve fs (addr fs i))
def CodeAt (body : Array Instr) (fs : List Frag) (p : ℕ) (f : Frag) : Prop :=
  ∀ j (h : j < f.length), body[p + j]? = some (f[j].resolve fs p)

theorem codeAt_assemble (fs) (i) (h : i < fs.length) :
    CodeAt (assemble fs).toArray fs (addr fs i) fs[i]
```

Fragments are concatenated with `f ++ₗ g = f ++ g.map (shift f.length)`, which moves `g`'s
local labels; `CodeAt body fs p (f ++ₗ g) ↔ CodeAt body fs p f ∧ CodeAt body fs (p + f.length) g`.
That is the only fact about label arithmetic the compiler proof uses. Step lemmas read
`CodeAt body fs p f → f[j] = i → step P ⟨p + j, regs, inp⟩ = exec P (i.resolve fs p) …`.

Runs of `U` are described by `Reach P c c'` (some number of steps) and `Reach1` (at least one).
The simulation goes from `StateTransition.Reaches (TM2.step M)` to `Reach` directly, one TM2 step
at a time (`step_sim`, `reaches_sim`, `diverges_sim`), so `U` needs no `StateTransition` wrapper.

## Proof strategy per component

**(B) Printer.** `render P = prologue N ++ P.body.toList.flatMap Instr.render`, characters as
`Code`. Character level: an invariant `s.close = some ⟨done, N, .idle⟩` is preserved by each
instruction's text, and `%` enters `.data []`. Each operand is a letter or decimal digits:
`decDigits n` (most significant first) feeds to `Tok.num n (n == 0)`, by strong induction on
`n`. Bit level: `decode = decodeLazy` (`decode_eq_decodeLazy`), and the lazy reader turns each
7-bit group back into its character (`decide` over `Fin 128`), so no `viable` reasoning is
needed. Data bits follow `foldlM_feedBit_data`. Then `buildProgram` gives back `P`: the
prologue is the `takeWhile isSet` part (no body instruction is `&`), and `applyStatic` of
`&x,0` leaves zeros.

`Program.WF P`: `P.init = replicate N 0` with `N ≤ 26`; the body is nonempty, ends in `halt`,
and has no other `halt` and no `set`; registers are below `N`, constants are at most 127, and
labels are below `body.size`. It is decidable, so tests check it by `decide`.

**(C) TM2 compiler.** Parameters: `M : Λ → Stmt`, `labels : List Λ`, `states : List σ`,
`syms : List Γ`, `sym : Γ → ℕ` (injective, values `1..127`), `reg : K → ℕ` (injective, below
`N`), and the fragment indices `base` (where block `(l, v)` lives) and `onHalt`. Block `(l, v)`
is fragment `base + labels.idxOf l * states.length + states.idxOf v`. A label that is not in
`labels` is clamped to block 0, so every label is in range and WF never depends on
`Supports`. The relation is
`Rel ⟨some l, v, S⟩ c ↔ l ∈ labels ∧ c.pc = addr (block l v) ∧ c.input = [] ∧ regsOK c S`,
and `Rel ⟨none, v, S⟩ c` means `c.pc = addr onHalt` with the same register condition.
`stmt_sim` is by induction on the statement, generalizing `v` and `S`: running from
`CodeAt … p (compileStmt Q v)` reaches, in at least one step, the configuration `Rel`-related to
`stepAux Q v S`. `dispatch_spec` handles peek and pop once. `step_sim` combines
`stmt_sim` with the supports condition to show that each TM2 step is a `Reach1` step of `U`.

**(D) Partrec.** `Partrec g` gives `Partrec'` (`part_iff₁`), then a `Code` (`exists_code`),
then `tr_eval`. `tr_eval` with `eval_sim` and `diverges_sim` give halting and output, and
the reader proof connects `P.start (encIn n)` to the `Rel`-image of `init c [n]`.
`trNat n = (Nat.bits n).map (cond · bit1 bit0)` is a small `Num`/`PosNum` induction.
`decode_render` turns the assembled program into a text.

## Risks

* **Label arithmetic** (C): handled once, by `++ₗ` and `codeAt_assemble`. Dispatch offsets are
  sums of fragment lengths. Keep them as `List.length` terms, never computed numerals.
* **The `feed` round trip** (B): the `ops` mode carries the argument list as `args ++ [a]` and
  slot lookups `op.slots[args.length]?`. Per-opcode lemmas with `simp [feed, …]` should
  discharge it. Fallback: prove the per-instruction lemma by cases on `Instr` with operands
  abstracted, and a separate digits lemma.
* **Register bounds:** `Config.put` uses `setIfInBounds`, so every register written must be
  below `regs.size = N`. `regsOK` carries `regs.size = N`.
* **Universe and instance friction** with `TM2.Stmt (fun _ : K' => Γ')`, `Cfg'` being a `def`,
  and `Inhabited Λ'` (`tr_supports` uses a custom `⟨trNormal c k⟩` instance). Use `@` and
  `show` where needed.
* **`Finset.toList`** is noncomputable, so the program for a given `g` can't be evaluated. That
  is fine for existence; tests use small hand-written TM2 machines.
* Milestone 3 needs Kraft–Chaitin, which is the largest unknown.

## Order and checkpoints

Steps 1–7 are done.

1. Render + `decode_render`, with tests (`decide` on `WF` and on decoding rendered programs).
   *Checkpoint:* the round trip is proved and the tests pass.
2. Asm: `Lbl`, `AInstr`, `assemble`, `codeAt_assemble`, `++ₗ`, step lemmas, `Reach`. Test:
   assemble a two-fragment program and `decide` that it halts.
   *Checkpoint:* layout lemma proved.
3. TM2 encoding: `enc` lemmas (push/pop/top), `compileStmt`, `dispatch`, WF of the compiled
   program. Test: compile a 1-stack TM2 machine (e.g. pop until empty) and run it.
4. `dispatch_spec`, `stmt_sim`, `tm2_respects`. *Checkpoint:* generic simulation theorem.
5. Reader and its proof; `trNat`/`Nat.bits` lemma.
6. `PartrecToTM2` instantiation and `U_turing_universal`. *Checkpoint:* milestone 1, checked
   with `#print axioms`.
7. Milestone 2: the domain search and its `Partrec` proof, the outer loop, and
   `U_ait_universal`, `K_invariance`.
8. Milestone 3: Kraft–Chaitin, Chaitin's lower bound on `K(Ω↾n)`, and ML randomness.

## Estimates (full-time weeks)

The first estimates for milestone 1 were 4.5–5.5 weeks. It took one agent session, about 2,000
lines of Lean. Milestone 2 took part of one session, about 750 lines: the domain search was
small (about 150 lines, since Mathlib has `primrec_evaln`, `Partrec.rfindOpt` and
`Computable.nat_strong_rec`), and the loop proof reused the step-by-step style of the reader. The friction points the risks section expected (label arithmetic, the `feed`
round trip, `Stmt'` being a `def`) each cost a few iterations, not days. The revised estimates
assume the same style of work.

| part | first estimate | revised |
|---|---|---|
| B: render + round trip | 1 | done |
| Asm + layout | 0.5 | done |
| C: TM2 compiler + simulation | 2–3 | done |
| D: reader + Partrec instantiation | 1 | done |
| **Milestone 1 total** | **4.5–5.5** | **done** |
| Milestone 2: the domain search is `Partrec` (dovetailing over `Nat.Partrec.Code.evaln`) | | done |
| Milestone 2: the outer loop in `U` (copy, call, test, read, push) and its proof | | done |
| Milestone 2: `U_ait_universal`, `K` and the invariance theorem | | done |
| **Milestone 2 total** | 3–4 | **done** |
| Milestone 3: Kraft–Chaitin (machine existence) | | 2–3 |
| Milestone 3: `K(Ω↾n) ≥ n − c`, using that the domain of `U` is c.e. | | 1–2 |
| Milestone 3: ML randomness (Solovay tests or Levin–Schnorr) | | 1.5–3 |
| **Milestone 3 total** | 5–8 | **4.5–8** |

Milestone 3 is the least certain: none of its ingredients are in Mathlib, and measure on
Cantor space has to be set up from scratch or adapted from `MeasureTheory`.
