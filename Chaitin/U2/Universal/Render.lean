import Chaitin.U2.Machine

/-!
# Printing U2 programs

`Program.render P` is the text of `P`, instruction by instruction. A well-formed program
(`Program.WF`) starts with the prologue `&a,0&b,0…`, which names its registers in shortlex
order before any other instruction uses them; `decode_render` proves that `decode` reads the
text back: `decode (P.render.toBits ++ d) = some (P, d)`.

A register `r` is named by the bijective base-8 numeral of `r + 1` over `a`–`h`, and a
constant is written in binary without leading zeros.
-/

namespace Chaitin.U2

/-! ## Rendering -/

/-- The bijective base-8 digits (`0`–`7`) of `v ≥ 1`, most significant first, when
`v ≤ fuel`. -/
def nameDigitsF : Nat → Nat → List Nat
  | 0, v => [v - 1]
  | f + 1, v => if v ≤ 8 then [v - 1] else nameDigitsF f ((v - 1) / 8) ++ [(v - 1) % 8]

def nameDigits (v : Nat) : List Nat := nameDigitsF v v

/-- Binary digits, most significant first, when `k ≤ fuel`. -/
def binDigitsF : Nat → Nat → List Nat
  | 0, k => [k]
  | f + 1, k => if k < 2 then [k] else binDigitsF f (k / 2) ++ [k % 2]

def binDigits (k : Nat) : List Nat := binDigitsF k k

def letterCode (d : Nat) : Code := ⟨d % 8, by omega⟩

def bitCode (d : Nat) : Code := ⟨14 + d % 2, by omega⟩

/-- The name of register `r`. -/
def regText (r : Nat) : Text := (nameDigits (r + 1)).map letterCode

def constText (k : Nat) : Text := (binDigits k).map bitCode

def Arg.render : Arg → Text
  | .reg r => regText r
  | .const k => constText k

def Instr.render : Instr → Text
  | .eq r x t => [10] ++ regText r ++ [9] ++ x.render ++ [9] ++ regText t
  | .set r x => [11] ++ regText r ++ [9] ++ x.render
  | .add r x => [8] ++ regText r ++ [9] ++ x.render
  | .read r => [12] ++ regText r
  | .halt => [13]

def Program.render (P : Program) : Text := P.body.toList.flatMap Instr.render

/-- `&a,0&b,0…` for `N` registers. -/
def prologue (N : Nat) : List Instr := (List.range N).map fun r => .set r (.const 0)

/-! ## Well-formed programs -/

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

theorem nameDigitsF_fuel : ∀ f g v, v ≤ f → v ≤ g → nameDigitsF f v = nameDigitsF g v
  | 0, 0, _, _, _ => rfl
  | 0, g + 1, v, h, _ => by
    have : v = 0 := by omega
    subst this; simp [nameDigitsF]
  | f + 1, 0, v, _, h => by
    have : v = 0 := by omega
    subst this; simp [nameDigitsF]
  | f + 1, g + 1, v, hf, hg => by
    simp only [nameDigitsF]
    split
    · rfl
    · rw [nameDigitsF_fuel f g ((v - 1) / 8) (by omega) (by omega)]

theorem nameDigits_eq (v : Nat) :
    nameDigits v = if v ≤ 8 then [v - 1] else nameDigits ((v - 1) / 8) ++ [(v - 1) % 8] := by
  unfold nameDigits
  cases v with
  | zero => rfl
  | succ m =>
    simp only [nameDigitsF]
    split
    · rfl
    · rw [nameDigitsF_fuel m ((m + 1 - 1) / 8) ((m + 1 - 1) / 8) (by omega) (Nat.le_refl _)]

theorem binDigitsF_fuel : ∀ f g k, k ≤ f → k ≤ g → binDigitsF f k = binDigitsF g k
  | 0, 0, _, _, _ => rfl
  | 0, g + 1, k, h, _ => by
    have : k = 0 := by omega
    subst this; simp [binDigitsF]
  | f + 1, 0, k, _, h => by
    have : k = 0 := by omega
    subst this; simp [binDigitsF]
  | f + 1, g + 1, k, hf, hg => by
    simp only [binDigitsF]
    split
    · rfl
    · rw [binDigitsF_fuel f g (k / 2) (by omega) (by omega)]

theorem binDigits_eq (k : Nat) :
    binDigits k = if k < 2 then [k] else binDigits (k / 2) ++ [k % 2] := by
  unfold binDigits
  cases k with
  | zero => rfl
  | succ m =>
    simp only [binDigitsF]
    split
    · rfl
    · rw [binDigitsF_fuel m ((m + 1) / 2) ((m + 1) / 2) (by omega) (Nat.le_refl _)]

/-! ## Reading symbols -/

def feedText (s : PState) (t : Text) : Option PState := t.foldlM feed s

theorem feedText_append (s : PState) (a b : Text) :
    feedText s (a ++ b) = (feedText s a).bind fun s' => feedText s' b := by
  simp [feedText, List.foldlM_append]

theorem feedText_cons (s : PState) (c : Code) (t : Text) :
    feedText s (c :: t) = (feed s c).bind fun s' => feedText s' t := by
  simp [feedText]

theorem feedText_nil (s : PState) : feedText s [] = some s := rfl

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

theorem code_bits : ∀ c : Code, ∃ b3 b2 b1 b0 : Bool, c.toBits = [b3, b2, b1, b0] ∧
    b3.toNat = c.val >>> 3 ∧ 2 * b3.toNat + b2.toNat = c.val >>> 2 ∧
    2 * (2 * b3.toNat + b2.toNat) + b1.toNat = c.val >>> 1 ∧
    2 * (2 * (2 * b3.toNat + b2.toNat) + b1.toNat) + b0.toNat = c.val := by
  decide

theorem Code.toBits_length (c : Code) : c.toBits.length = 4 := by simp [Code.toBits]

theorem length_toBits (t : Text) : t.toBits.length = 4 * t.length := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    simp only [Text.toBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [Code.toBits_length, ih]; omega

theorem feedBit_prog {s : BState} (hs : ∀ bits, s.ps.mode ≠ .data bits) (b : Bool) :
    s.feedBit b = if s.n + 1 < 4 then
        (if viable s.ps (s.n + 1) (2 * s.acc + b.toNat) then
          some ⟨s.ps, s.n + 1, 2 * s.acc + b.toNat⟩ else none)
      else if h : 2 * s.acc + b.toNat < 16 then (feed s.ps ⟨_, h⟩).map (⟨·, 0, 0⟩) else none := by
  unfold BState.feedBit
  cases hm : s.ps.mode with
  | data bits => exact absurd hm (hs bits)
  | _ => rfl

theorem feedBit_ps {ps : PState} (hnd : ∀ bits, ps.mode ≠ .data bits) (n acc : Nat) (b : Bool) :
    BState.feedBit ⟨ps, n, acc⟩ b = if n + 1 < 4 then
        (if viable ps (n + 1) (2 * acc + b.toNat) then
          some ⟨ps, n + 1, 2 * acc + b.toNat⟩ else none)
      else if h : 2 * acc + b.toNat < 16 then (feed ps ⟨_, h⟩).map (⟨·, 0, 0⟩) else none :=
  feedBit_prog (s := ⟨ps, n, acc⟩) hnd b

/-- The four bits of a symbol that `feed` accepts. -/
theorem foldlM_code {ps ps' : PState} {c : Code} (h : feed ps c = some ps') :
    c.toBits.foldlM BState.feedBit ⟨ps, 0, 0⟩ = some ⟨ps', 0, 0⟩ := by
  have hnd : ∀ bits, ps.mode ≠ .data bits := by
    intro bits hb; simp [feed, hb] at h
  have hv : ∀ n, viable ps n (c.val >>> (4 - n)) = true := by
    intro n
    unfold viable
    rw [List.any_eq_true]
    exact ⟨c, List.mem_finRange c, by simp [h]⟩
  obtain ⟨b3, b2, b1, b0, hb, e3, e2, e1, e0⟩ := code_bits c
  have h1 : viable ps 1 (c.val >>> 3) = true := hv 1
  have h2 : viable ps 2 (c.val >>> 2) = true := hv 2
  have h3 : viable ps 3 (c.val >>> 1) = true := hv 3
  have s1 : BState.feedBit ⟨ps, 0, 0⟩ b3 = some ⟨ps, 1, c.val >>> 3⟩ := by
    rw [feedBit_ps hnd, show 2 * 0 + b3.toNat = c.val >>> 3 by omega]; simp [h1]
  have s2 : BState.feedBit ⟨ps, 1, c.val >>> 3⟩ b2 = some ⟨ps, 2, c.val >>> 2⟩ := by
    rw [feedBit_ps hnd, ← e3, e2]; simp [h2]
  have s3 : BState.feedBit ⟨ps, 2, c.val >>> 2⟩ b1 = some ⟨ps, 3, c.val >>> 1⟩ := by
    rw [feedBit_ps hnd, ← e2, e1]; simp [h3]
  have s4 : BState.feedBit ⟨ps, 3, c.val >>> 1⟩ b0 = some ⟨ps', 0, 0⟩ := by
    rw [feedBit_ps hnd, ← e1, e0]; simp [h]
  rw [hb]
  simp [s1, s2, s3, s4]

theorem foldlM_text (t : Text) : ∀ ps ps' : PState, feedText ps t = some ps' →
    t.toBits.foldlM BState.feedBit ⟨ps, 0, 0⟩ = some ⟨ps', 0, 0⟩ := by
  induction t with
  | nil => intro ps ps' h; cases h; rfl
  | cons c t ih =>
    intro ps ps' h
    rw [feedText_cons] at h
    cases h1 : feed ps c with
    | none => rw [h1] at h; cases h
    | some ps1 =>
      rw [h1, Option.bind_some] at h
      simp only [Text.toBits, List.flatMap_cons, List.foldlM_append]
      rw [foldlM_code h1]
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact ih ps1 ps' h

theorem foldlM_data (s : BState) (bits : List Bool) (hs : s.ps.mode = .data bits) (d : List Bool) :
    d.foldlM BState.feedBit s = some { s with ps := { s.ps with mode := .data (bits ++ d) } } := by
  induction d generalizing s bits with
  | nil => cases s; simp; rw [← hs]
  | cons b d ih =>
    simp only [List.foldlM_cons]
    have h1 : s.feedBit b = some { s with ps := { s.ps with mode := .data (bits ++ [b]) } } := by
      unfold BState.feedBit; rw [hs]
    rw [h1]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ih _ (bits ++ [b]) rfl]
    simp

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
