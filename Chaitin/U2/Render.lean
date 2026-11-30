module

public import Chaitin.U2.ParseFacts

/-!
# Printing U2 programs

`Program.render P` is the text of `P`, instruction by instruction. A well-formed program
(`Program.WF`) starts with the prologue `&a,0&b,0…`, which names its registers in shortlex
order before any other instruction uses them; `decode_render` proves that `decode` reads the
text back: `decode (P.render.toBits ++ d) = some (P, d)`.

A register `r` is named by the bijective base-8 numeral of `r + 1` over `a`–`h`, and a
constant is written in binary without leading zeros.
-/

@[expose] public section

namespace Chaitin.U2

/-! ## Rendering -/

/-- The digits of `v` in base `b`, most significant first, when `v ≤ fuel`: with offset `o = 0`
the ordinary digits, with `o = 1` the bijective ones of `v ≥ 1` (digit `d` standing for `d + 1`). -/
def digitsF (b o : Nat) : Nat → Nat → List Nat
  | 0, v => [v - o]
  | f + 1, v => if v < b + o then [v - o] else digitsF b o f ((v - o) / b) ++ [(v - o) % b]

/-- The bijective base-8 digits (`0`–`7`) of `v ≥ 1`. -/
def nameDigits (v : Nat) : List Nat := digitsF 8 1 v v

/-- Binary digits. -/
def binDigits (k : Nat) : List Nat := digitsF 2 0 k k

/-- The letter `a`–`h` for the base-8 digit `d`. -/
def letterCode (d : Nat) : Code := ⟨d % 8, by omega⟩

/-- The symbol `0` or `1` for the binary digit `d`. -/
def bitCode (d : Nat) : Code := ⟨14 + d % 2, by omega⟩

/-- The name of register `r`. -/
def regText (r : Nat) : Text := (nameDigits (r + 1)).map letterCode

/-- The constant `k` in binary. -/
def constText (k : Nat) : Text := (binDigits k).map bitCode

/-- The text of an argument: a register name or a binary constant. -/
def Arg.render : Arg → Text
  | .reg r => regText r
  | .const k => constText k

/-- The text of an instruction, e.g. `=a,b,c` or `&a,0`. -/
def Instr.render : Instr → Text
  | .eq r x t => [10] ++ regText r ++ [9] ++ x.render ++ [9] ++ regText t
  | .set r x => [11] ++ regText r ++ [9] ++ x.render
  | .add r x => [8] ++ regText r ++ [9] ++ x.render
  | .read r => [12] ++ regText r
  | .halt => [13]

/-- The text of a program: its instructions one after another. -/
def Program.render (P : Program) : Text := P.body.toList.flatMap Instr.render

/-- `&a,0&b,0…` for `N` registers. -/
def prologue (N : Nat) : List Instr := (List.range N).map fun r => .set r (.const 0)

/-! ## Well-formed programs -/

/-- A register argument is below `N`; constants are always fine. -/
def Arg.ok (N : Nat) : Arg → Bool
  | .reg r => r < N
  | .const _ => true

/-- The registers are below `N`; `halt` is excluded. -/
def Instr.ok (N : Nat) : Instr → Bool
  | .eq r x t => r < N && x.ok N && t < N
  | .set r x | .add r x => r < N && x.ok N
  | .read r => r < N
  | .halt => false

/-- `P` is the program of its own rendering: the body is the prologue for `P.nregs`
registers, then instructions on those registers, then the only `halt`. -/
def Program.WF (P : Program) : Bool :=
  P.body.toList.take P.nregs == prologue P.nregs &&
    (P.body.toList.drop P.nregs).getLast? == some .halt &&
    (P.body.toList.drop P.nregs).dropLast.all (Instr.ok P.nregs)

/-! ## Digits -/

theorem digitsF_fuel {b o : Nat} (hb : 2 ≤ b) :
    ∀ f g v, v ≤ f → v ≤ g → digitsF b o f v = digitsF b o g v
  | 0, 0, _, _, _ => rfl
  | 0, g + 1, v, h, _ => by
    have : v = 0 := by omega
    subst this; simp [digitsF]; omega
  | f + 1, 0, v, _, h => by
    have : v = 0 := by omega
    subst this; simp [digitsF]; omega
  | f + 1, g + 1, v, hf, hg => by
    simp only [digitsF]
    split
    · rfl
    · have := Nat.div_lt_self (n := v - o) (by omega) (show 1 < b by omega)
      rw [digitsF_fuel hb f g ((v - o) / b) (by omega) (by omega)]

theorem digitsF_eq {b o : Nat} (hb : 2 ≤ b) (v : Nat) :
    digitsF b o v v = if v < b + o then [v - o] else
      digitsF b o ((v - o) / b) ((v - o) / b) ++ [(v - o) % b] := by
  cases v with
  | zero => simp [digitsF]; omega
  | succ m =>
    simp only [digitsF]
    split
    · rfl
    · have := Nat.div_lt_self (n := m + 1 - o) (by omega) (show 1 < b by omega)
      rw [digitsF_fuel hb m _ _ (by omega) (Nat.le_refl _)]

theorem nameDigits_eq (v : Nat) :
    nameDigits v = if v ≤ 8 then [v - 1] else nameDigits ((v - 1) / 8) ++ [(v - 1) % 8] := by
  rw [nameDigits, digitsF_eq (by decide)]
  simp only [show v < 8 + 1 ↔ v ≤ 8 by omega]
  rfl

theorem binDigits_eq (k : Nat) :
    binDigits k = if k < 2 then [k] else binDigits (k / 2) ++ [k % 2] := by
  rw [binDigits, digitsF_eq (by decide)]
  rfl

/-! ## Reading symbols -/

/-- `s` is between instructions, or inside one that finishes as `done.head`. -/
def Ready (done : List Instr) (N : Nat) (s : PState) : Prop :=
  s = ⟨done, N, .idle⟩ ∨ s.close = some ⟨done, N, .idle⟩

/-- An opcode or `%` after a finished instruction. -/
theorem feed_ready {done : List Instr} {N : Nat} {s : PState} (hs : Ready done N s) {c : Code}
    (hc : c.val = 8 ∨ 10 ≤ c.val ∧ c.val ≤ 13) :
    feed s c = PState.start ⟨done, N, .idle⟩ c := by
  rcases hs with rfl | hs
  · rfl
  · unfold feed
    cases hm : s.mode with
    | idle => simp [PState.close, hm] at hs
    | data bits => simp [PState.close, hm] at hs
    | ops op args tok =>
      have h1 : ¬ c.val < 8 := by omega
      have h2 : ¬ (c.val = 14 ∨ c.val = 15) := by omega
      have h3 : ¬ c.val = 9 := by omega
      simp only [h1, h2, h3, ↓reduceIte, hs, Option.bind_eq_bind, Option.bind_some]

theorem feed_open {done : List Instr} {N : Nat} {s : PState} (hs : Ready done N s) {c : Code}
    {op : Op} (hc : opOf c = some op) :
    feed s c = some ⟨done, N, .ops op [] .none⟩ := by
  have hv : c.val = 8 ∨ 10 ≤ c.val ∧ c.val ≤ 13 := by
    revert hc; unfold opOf; split <;> simp_all
  have h13 : c.val ≠ 13 := by intro h; simp [opOf, h] at hc
  rw [feed_ready hs hv]
  simp [PState.start, h13, hc]

theorem feed_halt {done : List Instr} {N : Nat} {s : PState} (hs : Ready done N s) :
    feed s 13 = some ⟨.halt :: done, N, .data []⟩ := by
  rw [feed_ready hs (by decide)]
  rfl

theorem letterCode_val {d : Nat} (h : d < 8) : (letterCode d).val = d := by
  simp [letterCode, Nat.mod_eq_of_lt h]

/-- The letters of a name with value `v` (its shortlex rank plus one), `v ≤ N + 1`. -/
theorem feed_name {d : List Instr} {N : Nat} {op : Op} {args : List Arg} (v : Nat)
    (hv1 : 1 ≤ v) (hv : v ≤ N + 1) :
    feedText ⟨d, N, .ops op args .none⟩ ((nameDigits v).map letterCode) =
      some ⟨d, N, .ops op args (.name v)⟩ := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    rw [nameDigits_eq]
    split
    · next h8 =>
      simp only [List.map_cons, List.map_nil, feedText_cons, feedText_nil]
      unfold feed
      have hl := letterCode_val (show v - 1 < 8 by omega)
      simp only [hl, show v - 1 < 8 by omega, ↓reduceIte, show v - 1 + 1 = v by omega,
        show v ≤ N + 1 from hv]
      simp
    · next h8 =>
      have hw := ih ((v - 1) / 8) (by omega) (by omega) (by omega)
      rw [List.map_append, feedText_append, hw]
      simp only [Option.bind_some, List.map_cons, List.map_nil, feedText_cons, feedText_nil]
      unfold feed
      have hl := letterCode_val (show (v - 1) % 8 < 8 by omega)
      simp only [hl, show (v - 1) % 8 < 8 by omega, ↓reduceIte,
        show 8 * ((v - 1) / 8) + (v - 1) % 8 + 1 = v by omega, show v ≤ N + 1 from hv]
      simp

theorem feed_reg {d : List Instr} {N : Nat} {op : Op} {args : List Arg} {r : Nat}
    (hr : r ≤ N) :
    feedText ⟨d, N, .ops op args .none⟩ (regText r) = some ⟨d, N, .ops op args (.name (r + 1))⟩ :=
  feed_name (r + 1) (by omega) (by omega)

theorem bitCode_val {d : Nat} (h : d < 2) : (bitCode d).val = 14 + d := by
  simp [bitCode, Nat.mod_eq_of_lt h]

/-- The binary digits of a constant, in a slot that takes one. -/
theorem feed_const {d : List Instr} {N : Nat} {op : Op} {args : List Arg} (k : Nat)
    (hc : (op.slots[args.length]?).getD false = true) :
    feedText ⟨d, N, .ops op args .none⟩ (constText k) =
      some ⟨d, N, .ops op args (.num k (k == 0))⟩ := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    unfold constText
    rw [binDigits_eq]
    split
    · next h2 =>
      simp only [List.map_cons, List.map_nil, feedText_cons, feedText_nil]
      unfold feed
      have hb := bitCode_val h2
      simp only [hb, show ¬ 14 + k < 8 by omega, show 14 + k = 14 ∨ 14 + k = 15 by omega,
        ↓reduceIte, hc, Bool.not_true, Bool.false_eq_true, show 14 + k - 14 = k by omega]
      simp
    · next h2 =>
      have hw := ih (k / 2) (by omega)
      unfold constText at hw
      rw [List.map_append, feedText_append, hw]
      simp only [Option.bind_some, List.map_cons, List.map_nil, feedText_cons, feedText_nil]
      unfold feed
      have hb := bitCode_val (show k % 2 < 2 by omega)
      have hz : (k / 2 == 0) = false := by simp; omega
      have hz' : (k == 0) = false := by simp; omega
      simp only [hb, show ¬ 14 + k % 2 < 8 by omega,
        show 14 + k % 2 = 14 ∨ 14 + k % 2 = 15 by omega, ↓reduceIte, hc, Bool.not_true,
        Bool.false_eq_true, show 14 + k % 2 - 14 = k % 2 by omega, hz, hz',
        show 2 * (k / 2) + k % 2 = k by omega]
      rfl

theorem feed_comma {d : List Instr} {N n : Nat} {op : Op} {args : List Arg} {tok : Tok}
    {a : Arg} (ha : finishTok N tok = some (a, n)) (hl : args.length + 1 < op.slots.length) :
    feed ⟨d, N, .ops op args tok⟩ 9 = some ⟨d, n, .ops op (args ++ [a]) .none⟩ := by
  have h9 : ((9 : Code) : Nat) = 9 := rfl
  unfold feed
  simp [h9, ha, hl]

/-- The token an operand leaves when it is read with `N` registers named. -/
def Arg.tok : Arg → Tok
  | .reg r => .name (r + 1)
  | .const k => .num k (k == 0)

theorem Arg.finish_tok {N : Nat} {x : Arg} (hx : x.ok N) : finishTok N x.tok = some (x, N) := by
  cases x with
  | reg r =>
    simp only [Arg.ok, decide_eq_true_eq] at hx
    simp [Arg.tok, finishTok]; omega
  | const k => rfl

theorem feed_arg {d : List Instr} {N : Nat} {op : Op} {args : List Arg} {x : Arg}
    (hx : x.ok N) (hc : (op.slots[args.length]?).getD false = true) :
    feedText ⟨d, N, .ops op args .none⟩ x.render = some ⟨d, N, .ops op args x.tok⟩ := by
  cases x with
  | reg r =>
    simp only [Arg.ok, decide_eq_true_eq] at hx
    exact feed_reg (by omega)
  | const k => exact feed_const k hc

theorem finish_reg {N r : Nat} (hr : r < N) : finishTok N (.name (r + 1)) = some (.reg r, N) := by
  simp [finishTok]; omega

/-- An opcode, a register `r < N` and a comma. -/
theorem feedText_rc {done : List Instr} {N : Nat} {s : PState} (hs : Ready done N s) {c : Code}
    {op : Op} (hc : opOf c = some op) (hlen : 1 < op.slots.length) {r : Nat} (hr : r < N)
    (t : Text) :
    feedText s ([c] ++ regText r ++ [9] ++ t) = feedText ⟨done, N, .ops op [.reg r] .none⟩ t := by
  simp only [List.append_assoc, feedText_append, List.singleton_append, feedText_cons,
    feed_open hs hc, Option.bind_some, feed_reg (show r ≤ N by omega)]
  rw [feed_comma (args := []) (finish_reg hr) hlen]
  rfl

theorem feedText_instr {done : List Instr} {N : Nat} {s : PState} (hs : Ready done N s)
    (i : Instr) (hi : i.ok N) :
    ∃ s', feedText s i.render = some s' ∧ Ready (i :: done) N s' := by
  cases i with
  | eq r x t =>
    simp only [Instr.ok, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨⟨hr, hx⟩, ht⟩ := hi
    refine ⟨⟨done, N, .ops .eq [.reg r, x] (.name (t + 1))⟩, ?_, .inr ?_⟩
    · rw [Instr.render, show [(10 : Code)] ++ regText r ++ [9] ++ x.render ++ [9] ++ regText t =
          [10] ++ regText r ++ [9] ++ (x.render ++ [9] ++ regText t) by simp,
        feedText_rc hs rfl (by decide) hr, feedText_append, feedText_append,
        feed_arg (op := .eq) (args := [.reg r]) hx rfl, Option.bind_some,
        feedText_cons, feed_comma (Arg.finish_tok hx) (by simp [Op.slots])]
      simp only [Option.bind_some, feedText_nil, List.singleton_append]
      exact feed_reg (by omega)
    · simp [PState.close, finish_reg ht, Op.build]
  | set r x =>
    simp only [Instr.ok, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨hr, hx⟩ := hi
    refine ⟨⟨done, N, .ops .set [.reg r] x.tok⟩, ?_, .inr ?_⟩
    · rw [Instr.render, feedText_rc hs rfl (by decide) hr]
      exact feed_arg hx rfl
    · simp [PState.close, Arg.finish_tok hx, Op.build]
  | add r x =>
    simp only [Instr.ok, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨hr, hx⟩ := hi
    refine ⟨⟨done, N, .ops .add [.reg r] x.tok⟩, ?_, .inr ?_⟩
    · rw [Instr.render, feedText_rc hs rfl (by decide) hr]
      exact feed_arg hx rfl
    · simp [PState.close, Arg.finish_tok hx, Op.build]
  | read r =>
    simp only [Instr.ok, decide_eq_true_eq] at hi
    refine ⟨⟨done, N, .ops .read [] (.name (r + 1))⟩, ?_, .inr ?_⟩
    · simp only [Instr.render, List.singleton_append, feedText_cons,
        feed_open hs (rfl : opOf 12 = _), Option.bind_some]
      exact feed_reg (by omega)
    · simp [PState.close, finish_reg hi, Op.build]
  | halt => simp [Instr.ok] at hi

/-- `&R,0` for the next new register `R`, the `N`-th. -/
theorem feedText_set_new {done : List Instr} {N : Nat} {s : PState} (hs : Ready done N s) :
    ∃ s', feedText s (Instr.set N (.const 0)).render = some s' ∧
      Ready (.set N (.const 0) :: done) (N + 1) s' := by
  refine ⟨⟨done, N + 1, .ops .set [.reg N] (.num 0 true)⟩, ?_, .inr ?_⟩
  · simp only [Instr.render, List.append_assoc, feedText_append, List.singleton_append,
      feedText_cons, feed_open hs (rfl : opOf 11 = _), Option.bind_some,
      feed_reg (show N ≤ N from Nat.le_refl _)]
    rw [feed_comma (args := []) (show finishTok N (.name (N + 1)) = some (.reg N, N + 1) by
      simp [finishTok]) (by decide)]
    simp only [Option.bind_some, List.nil_append]
    exact feed_const 0 rfl
  · simp [PState.close, finishTok, Op.build]

theorem feedText_prologue (N : Nat) :
    ∃ s, feedText PState.init ((prologue N).flatMap Instr.render) = some s ∧
      Ready (prologue N).reverse N s := by
  induction N with
  | zero => exact ⟨PState.init, rfl, .inl rfl⟩
  | succ N ih =>
    obtain ⟨s, hs, hr⟩ := ih
    obtain ⟨s', hs', hr'⟩ := feedText_set_new hr
    refine ⟨s', ?_, ?_⟩
    · simp only [prologue, List.range_succ, List.map_append, List.flatMap_append,
        feedText_append] at hs ⊢
      simp [hs, hs']
    · simpa [prologue, List.range_succ] using hr'

theorem feedText_instrs {N : Nat} (is : List Instr) (hi : ∀ i ∈ is, i.ok N)
    {done : List Instr} {s : PState} (hs : Ready done N s) :
    ∃ s', feedText s (is.flatMap Instr.render) = some s' ∧ Ready (is.reverse ++ done) N s' := by
  induction is generalizing done s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons i is ih =>
    obtain ⟨s1, h1, r1⟩ := feedText_instr hs i (hi i (by simp))
    obtain ⟨s2, h2, r2⟩ := ih (fun j hj => hi j (by simp [hj])) r1
    refine ⟨s2, ?_, by simpa using r2⟩
    rw [List.flatMap_cons, feedText_append, h1, Option.bind_some, h2]

/-! ## Reading bits -/

theorem decode_render (P : Program) (hP : P.WF = true) (d : List Bool) :
    decode (P.render.toBits ++ d) = some (P, d) := by
  simp only [Program.WF, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hP
  obtain ⟨⟨hpro, hlast⟩, hok⟩ := hP
  generalize hN : P.nregs = N at hpro hlast hok
  generalize hr : P.body.toList.drop N = rest at hlast hok
  have hrest : rest = rest.dropLast ++ [.halt] := by
    obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.1 hlast
    simp
  have hbody : P.body.toList = prologue N ++ (rest.dropLast ++ [.halt]) := by
    rw [← hpro, ← hrest, ← hr, List.take_append_drop]
  obtain ⟨s1, h1, r1⟩ := feedText_prologue N
  obtain ⟨s2, h2, r2⟩ := feedText_instrs rest.dropLast hok r1
  have hfeed : feedText PState.init P.render =
      some ⟨.halt :: (rest.dropLast.reverse ++ (prologue N).reverse), N, .data []⟩ := by
    rw [Program.render, hbody, List.flatMap_append, feedText_append, h1, Option.bind_some,
      List.flatMap_append, feedText_append, h2, Option.bind_some]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Instr.render,
      feedText_cons, feedText_nil, feed_halt r2, Option.bind_some]
  unfold decode parse
  rw [List.foldlM_append, show BState.init = ⟨PState.init, 0, 0⟩ from rfl,
    foldlM_text _ _ _ hfeed]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [foldlM_data _ [] rfl d]
  simp only [Option.bind_some, PState.finish, List.nil_append, List.reverse_cons,
    List.reverse_append, List.reverse_reverse, List.append_assoc, Option.some.injEq,
    Prod.mk.injEq, and_true]
  rw [← hbody, ← hN]

end Chaitin.U2
