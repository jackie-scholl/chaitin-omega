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
the assembler, C (TM2 compiler) and D (`PartrecToTM2` instantiation) are done, with no `sorry`.
Milestone 1 was first proved with a hand-written reader for `encIn n`; it is now a corollary of
milestone 2 (see "Input" below), and the reader is gone.

**Milestone 3 is proved** (`Chaitin/Random/`), with the same three axioms: `0 < Ω < 1`, `U` is
effective (`haltReg_primrec`, `Uf_partrec'`, `halts_re`), Chaitin's incompressibility bound
`chaitin`, Kraft–Chaitin (`kraft_chaitin`), and `omega_mlRandom : MLRandom Ωbit`.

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
  registers in canonical order and occupies no labels. The body does not start with `&`, so the
  prologue ends exactly where it should, and `P.init = replicate N 0`.
* **Input** (milestone 1): `encIn n = (Nat.bits n).reverse.flatMap (fun b => [true, b]) ++
  [false]`: each binary digit of `n`, most significant first, after a `1` flag, ending with a
  `0` flag. `2·⌊log₂ n⌋ + 3` bits. These words are prefix-free (`pairs_append_inj`) and
  `encIn` is computable (`encIn_computable`, through `pre`), so `onEncIn g`, which finds `n`
  with `encIn n = x` by `Nat.rfind` and then runs `g n`, is partial computable with a
  prefix-free domain. `U_ait_universal` for `onEncIn g` is `U_turing_universal`.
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

-- Milestone 1 (proved, from `U_ait_universal`)
theorem U_turing_universal (g : ℕ →. ℕ) (hg : Partrec g) :
    ∃ t : Text, ∀ n : ℕ,
      (Halts (t.toBits ++ encIn n) ↔ (g n).Dom) ∧
      ∀ m ∈ g n, HaltsWith (t.toBits ++ encIn n) (outVal m)

-- `U` as a partial function (proved: `HaltsWith.unique`, `mem_Uf`, `Uf_eq_of`)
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

-- Milestone 3 (namespace Chaitin.Random)
theorem omega_pos : 0 < Ω                                  -- proved
theorem omega_lt_one : Ω < 1                               -- proved
noncomputable def ΩA (n : ℕ) : ℕ := ⌊Ω.toReal * 2 ^ n⌋₊
noncomputable def Ωbit (n : ℕ) : Bool := decide (ΩA (n + 1) % 2 = 1)
def prefixOf (x : ℕ → Bool) (n : ℕ) : Word := (List.range n).map x
noncomputable def Ωpre (n : ℕ) : Word := prefixOf Ωbit n
theorem val_Ωpre_le (n) : (val (Ωpre n) : ℝ≥0∞) ≤ Ω * 2 ^ n      -- proved
theorem lt_val_Ωpre (n) : Ω * 2 ^ n < val (Ωpre n) + 1           -- proved

def haltReg (s : ℕ) (w : Word) : Option ℕ     -- register `a` if `w` halts at step `s + 1`
theorem haltReg_primrec : Primrec₂ haltReg     -- proved
theorem Uf_partrec' : Partrec Uf               -- proved
theorem halts_re : REPred Halts                -- proved
theorem chaitin : ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K Uf (Encodable.encode (Ωpre n)) + c  -- proved

def Minimal (S : Word → Prop) (w : Word) : Prop := S w ∧ ∀ u v, u ++ v = w → v ≠ [] → ¬ S u
noncomputable def coverMeasure (S : Word → Prop) : ℝ≥0∞ :=
  ∑' w, if Minimal S w then weight w else 0
structure MLTest where
  V : ℕ → Word → Prop
  re : REPred fun p : ℕ × Word => V p.1 p.2
  small : ∀ k, coverMeasure (V k) ≤ 2⁻¹ ^ k
def MLRandom (x : ℕ → Bool) : Prop := ∀ T : MLTest, ∃ k, ∀ n, ¬ T.V k (prefixOf x n)
theorem omega_mlRandom : MLRandom Ωbit         -- proved

-- requests `req i = some (d, y)`; `S req n` is the real sum of `2^{-dᵢ}` over `i < n`
theorem kraft_chaitin {req : ℕ → Option (ℕ × ℕ)} (hreq : Primrec req) (hS : ∀ n, S req n ≤ 1) :
    ∃ c : ℕ, ∀ i d y, req i = some (d, y) → K Uf y ≤ (d + 1 + c : ℕ)   -- proved
```

**Milestone 3: choices.** The expansion is read with floors, so it is the one ending in zeros
if `Ω` were dyadic; no case split on dyadic numbers is needed anywhere, and randomness of
`Ωbit` implies that `Ω` is not dyadic. The measure of the open set generated by `S` is the
weight of the minimal elements of `S`, whose cylinders are disjoint and cover the same set, so
no measure theory on Cantor space is needed. The complexity of a word is the complexity of its
Mathlib code `encode`, since `Uf` outputs naturals.

**Milestone 3: Chaitin's bound** (`Random/Chaitin.lean`). `chaitinM` runs `U` on `x`; when
`U x = encode p` with `n = |p|` and `A = val p`, it waits for a stage `s ≥ n` at which the
halting words with code `< s` that halt within `s` steps (`found s`) have mass at least
`(A − 1)/2ⁿ`. For `p = Ω↾n`, `A ≤ 2ⁿΩ < A + 1`, so the stage exists (`exists_stage`), and at
it every halting word shorter than `n` is found, since a missing one would add `2/2ⁿ`
(`complete`). The output, one more than the sum of the halting registers of those words, has
no program shorter than `n` (`le_length_of_mem`, using `m < outVal m`). The domain of
`chaitinM` lies inside the domain of `U`, so `K_invariance` applies.

**Milestone 3: `U` is effective** (`Random/Primcodable.lean`, `MachinePrimrec.lean`,
`ParserPrimrec.lean`, `Computable.lean`). Every syntax and machine type gets a `Primcodable`
instance from an equivalence with sums and products of `ℕ`, lists, arrays (as lists) and finite
types. Functions defined by pattern matching are restated with non-dependent eliminators
(`Instr.elim`, `Mode.elim`, …; `exec_eq`, `feed_eq`, `build_eq`, all `rfl` or near it), whose
`Primrec` lemmas are one `sumCasesOn` per constructor. Functions of a character or an opcode are
primitive recursive because their domain is finite (`Primrec.dom_finite`, `Primrec.finite_cases`).
`run` is an iteration of one step on `Result`, and `parse` is a `foldl` in `Option`. This took
about 1,100 lines, far below the 2–3 weeks estimated.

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

**Milestone 3: from `chaitin` to `MLRandom Ωbit`** (Schnorr's direction of Levin–Schnorr,
`KraftChaitin.lean`, `MartinLof.lean`). Given a test covering `Ω`:
1. *Disjoint generators.* `WB T j τ`: some prefix of `τ` is enumerated into `V j` within `|τ|`
   steps (by `evaln` on a code for the test), and no proper prefix of `τ` has that property.
   It is decidable and prefix-free, its weight is at most `coverMeasure (V j)`
   (`weight_WB_le`: map each word to the shortest prefix in `V j`, a minimal element, and apply
   Kraft under it), and it holds of some prefix of `Ω` when `V j` does (`exists_WB_Ωpre`).
2. *Kraft–Chaitin with one bit of slack.* The codeword for request `i` is the `(dᵢ+1)`-bit
   numeral of `⌈Sᵢ 2^{dᵢ+1}⌉`, with `Sᵢ = ∑_{j<i} 2^{-dⱼ}` (computed in `ℕ` over a common
   denominator): its dyadic interval lies in `[Sᵢ, Sᵢ₊₁)`, so no codeword is a prefix of another
   (`cw_prefix`), and the machine that searches for the request with codeword `x` is partial
   computable. No online interval bookkeeping is needed.
3. Request `(|τ| − k, encode τ)` for `WB T (2k) τ`, `k ≥ 1`: total weight at most
   `∑_{k≥1} 2^k 2^{-2k} = 1`. With `k = c₀ + c₁ + 2` and `τ = Ω↾m` (so `m ≥ 2k`),
   `m ≤ K(Ω↾m) + c₀ ≤ m − k + 1 + c₁ + c₀ < m`.

## Module layout

| module | contents | default build |
|---|---|---|
| `Chaitin/Universal/Render.lean` | `Instr.render`, `Program.render`, `Program.WF` (decidable), `decode_render`, `length_toBits` | yes |
| `Chaitin/Universal/Asm.lean` | symbolic labels `Lbl`, `AInstr`, `Frag`, `++ₗ`, `offset`, `assemble`, `program`, `addr`, the layout lemma `codeAt_assemble`, the step lemma `step_frag`, `Config` simp lemmas, `Reach`/`Reach1`, `program_WF` | yes |
| `Chaitin/Universal/TM2.lean` | `Spec` (registers, `sym`, labels, states, `base`, `onHalt`), `Spec.Valid`, `enc`, `Spec.compile`, `Spec.dispatch`, `Spec.blocks`, `StkOK`/`Frame`/`Rel`, `stmt_sim`, `step_sim`/`eval_sim`/`diverges_sim`, `compiled_program`, `blocks_ok` | yes |
| `Chaitin/Universal/Uf.lean` | `HaltsWith`, `outDec`, `Uf`, `mem_Uf`, `K` | yes |
| `Chaitin/Universal/Partrec.lean` | `outVal`, the layout `specAt` for a `ToPartrec.Code`, `specAt`-placed machines (`machine_run`), `outVal_mod`, `trList_push`, `outDec_outVal`, `Uf_eq_of` | yes |
| `Chaitin/Universal/Search.lean` | `num`, `pre`, `bits_reverse_pre`, `pre_computable`, `search` over `evaln`, `exists_domSearch` | yes |
| `Chaitin/Universal/AIT.lean` | the loop program `aitProg`, `from_loop`, `U_ait_universal`, `U_ait_computes`, `K_invariance` | yes |
| `Chaitin/Universal/Turing.lean` | `encIn`, `onEncIn`, `U_turing_universal`, `U_computes` | yes |
| `Chaitin/Universal/Tests.lean` | `decide`/`#guard` checks: render/decode round trips, tiny assembled programs and a compiled TM2 machine run, the loop with stub machines, `#print axioms` | yes (`ChaitinTests`) |
| `Chaitin/Random/Defs.lean` | `0 < Ω < 1`, `Ωbit`, `Ωpre`, `val`, `coverMeasure`, `MLTest`, `MLRandom` | yes |
| `Chaitin/Random/Chaitin.lean` | `haltReg`, `Uf_partrec` and `chaitin_of` (Chaitin's bound, assuming `haltReg` primitive recursive) | yes |
| `Chaitin/Random/Primcodable.lean` | `Primcodable` instances and eliminators for instructions, programs, configurations, results; `Primrec.finite_cases` | yes |
| `Chaitin/Random/MachinePrimrec.lean` | `exec`, `step`, `run` primitive recursive | yes |
| `Chaitin/Random/ParserPrimrec.lean` | `Op.build`, `feed`, `feedBit`, `parse`, `buildProgram`, `decode` primitive recursive | yes |
| `Chaitin/Random/Computable.lean` | `haltReg_primrec`, `Uf_partrec'`, `halts_re`, `chaitin` | yes |
| `Chaitin/Random/KraftChaitin.lean` | numerals, codewords `cw`, `cw_prefix`, the machine `kcM`, `kraft_chaitin` | yes |
| `Chaitin/Random/MartinLof.lean` | enumerating a test, `WB`, `weight_WB_le`, the requests `mlReq`, `omega_mlRandom` | yes |

These import `Chaitin.ParseFacts` (for `decode_eq_decodeLazy`) and Mathlib. The core (`Syntax`,
`Machine`, `Decide`) is not changed.

## The assembler

```lean
inductive Lbl | ext (i : ℕ) | loc (n : ℕ)          -- fragment i / offset n in this fragment
inductive AInstr | goto (l : Lbl) | eq (r : ℕ) (x : Operand) (l : Lbl) | right (r : ℕ)
  | left (r : ℕ) (x : Operand) | read (r : ℕ) | halt | …   -- `Instr` with `Lbl` labels
abbrev Frag := List AInstr

def offset (fs : List Frag) (i : ℕ) : ℕ := ((fs.take i).map List.length).sum
def AInstr.resolve (A : ℕ → ℕ) (base : ℕ) : AInstr → Instr   -- ext i ↦ A i, loc n ↦ base + n
def assembleAux (A : ℕ → ℕ) : ℕ → List Frag → List Instr
  | _, [] => []
  | b, f :: fs => f.map (AInstr.resolve A b) ++ assembleAux A (b + f.length) fs
def assemble (fs : List Frag) : List Instr := assembleAux (offset fs) 0 fs
def CodeAt (body : List Instr) (A : ℕ → ℕ) (p : ℕ) (f : Frag) : Prop :=
  ∀ j (h : j < f.length), body[p + j]? = some (f[j].resolve A p)

theorem codeAt_assemble (fs) (i) (h : i < fs.length) :
    CodeAt (assemble fs) (offset fs) (offset fs i) fs[i]

def program (N : ℕ) (fs : List Frag) : Program   -- `N` zero registers, `fs ++ [[.halt]]`
def addr (fs : List Frag) : ℕ → ℕ := offset (fs ++ [[.halt]])
```

The fragment addresses `A` are a parameter of `CodeAt`, so the compiler's lemmas hold for any
layout. Fragments are concatenated with `f ++ₗ g = f ++ g.map (shift f.length)`, which moves
`g`'s local labels; `CodeAt.app_left` and `CodeAt.app_right` split `CodeAt body A p (f ++ₗ g)`
into `CodeAt body A p f` and `CodeAt body A (p + f.length) g`. Those are the only facts about
label arithmetic the compiler proof uses. The step lemma is
`step_frag : CodeAt P.body.toList A p f → f[j]? = some i → c.pc = p + j →
step P c = exec P (i.resolve A p) c`.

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
has no other `halt`, and does not start with a `set`; registers are below `N`, constants are at most 127, and
labels are below `body.size`. It is decidable, so tests check it by `decide`.

**(C) TM2 compiler.** Parameters: `M : Λ → Stmt`, `labels : List Λ`, `states : List σ`,
`syms : List Γ`, `sym : Γ → ℕ` (injective, values `1..127`), `reg : K → ℕ` (injective, below
`N`), and the fragment indices `base` (where block `(l, v)` lives) and `onHalt`. Block `(l, v)`
is fragment `base + labels.idxOf l * states.length + states.idxOf v`. A label that is not in
`labels` is clamped to block 0, so every label is in range and WF never depends on
`Supports`. The relation `S.Rel A bg a c` says that the label of `a`, if any, is in `labels`,
`c.pc` is the address of the block for `a` (or of `onHalt` when `a` has halted), every stack is
in its register (`StkOK`), and `c` agrees with a fixed configuration `bg` on the input and on
the registers that hold no stack (`Frame bg`). `stmt_sim` is by induction on the statement,
generalizing `v` and the stacks: running from `CodeAt … p (S.compile Q v)` reaches, in at
least one step, a configuration at the code for `stepAux Q v T`. `dispatch_spec` handles peek
and pop once. `step_sim` combines `stmt_sim` with the supports condition to show that each TM2
step is a `Reach1` step of `U`; `eval_sim` and `diverges_sim` lift it to whole runs.

**(D) Partrec.** `Partrec g` gives `Partrec'` (`part_iff₁`), then a `Code` (`exists_code`),
then `tr_eval`. `tr_eval` with `eval_sim` and `diverges_sim` give halting and output
(`machine_run`). `trNat n = (Nat.bits n).map (cond · bit1 bit0)` is a small `Num`/`PosNum`
induction. `decode_render` turns the assembled program into a text.

## Risks

* **Label arithmetic** (C): handled once, by `++ₗ` and `codeAt_assemble`. Dispatch offsets are
  sums of fragment lengths. Keep them as `List.length` terms, never computed numerals.
* **The `feed` round trip** (B): the `ops` mode carries the argument list as `args ++ [a]` and
  slot lookups `op.slots[args.length]?`. Per-opcode lemmas with `simp [feed, …]` should
  discharge it. Fallback: prove the per-instruction lemma by cases on `Instr` with operands
  abstracted, and a separate digits lemma.
* **Register bounds:** `Config.put` uses `setIfInBounds`, so every register written must be
  below `regs.size = N`. `StkOK` carries `reg k < regs.size`, and `Frame` keeps `regs.size`.
* **Universe and instance friction** with `TM2.Stmt (fun _ : K' => Γ')`, `Cfg'` being a `def`,
  and `Inhabited Λ'` (`tr_supports` uses a custom `⟨trNormal c k⟩` instance). Use `@` and
  `show` where needed.
* **`Finset.toList`** is noncomputable, so the program for a given `g` can't be evaluated. That
  is fine for existence; tests use small hand-written TM2 machines.
* Milestone 3 needed Kraft–Chaitin; the version with one bit of slack (Shannon–Fano–Elias
  intervals) avoids the online bookkeeping of the exact theorem.

## Order and checkpoints

All steps are done.

1. Render + `decode_render`, with tests (`decide` on `WF` and on decoding rendered programs).
   *Checkpoint:* the round trip is proved and the tests pass.
2. Asm: `Lbl`, `AInstr`, `assemble`, `codeAt_assemble`, `++ₗ`, step lemmas, `Reach`. Test:
   assemble a two-fragment program and `decide` that it halts.
   *Checkpoint:* layout lemma proved.
3. TM2 encoding: `enc` lemmas (push/pop/top), `Spec.compile`, `Spec.dispatch`, WF of the
   compiled program. Test: compile a 1-stack TM2 machine (e.g. pop until empty) and run it.
4. `dispatch_spec`, `stmt_sim`, `step_sim`, `diverges_sim`. *Checkpoint:* generic simulation
   theorem.
5. Reader and its proof; `trNat`/`Nat.bits` lemma. (The reader was later dropped, when
   milestone 1 became a corollary of milestone 2.)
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
| Milestone 3: statements, `0 < Ω < 1`, floor-based expansion | | done |
| Milestone 3: `U` effective (`decode`, `run` primitive recursive) | 2–3 | done |
| Milestone 3: `K(Ω↾n) ≥ n − c` | 1–2 | done |
| Milestone 3: Kraft–Chaitin with one bit of slack | 2–3 | done |
| Milestone 3: disjoint generators of a test and Schnorr's direction | 1.5–3 | done |
| **Milestone 3 total** | 5–8 | **done** (one session, about 2,300 lines) |

