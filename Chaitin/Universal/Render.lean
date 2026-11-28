import Chaitin.ParseFacts

/-!
# Printing programs

`Program.render P` is the canonical compressed text of `P`: a static prologue `&a,0&b,0…` that
declares the registers in canonical order, then the body. `decode_render` proves that `decode`
reads it back: `decode ((render P).toBits ++ d) = some (P, d)` for every well-formed `P` and
data `d`.
-/

namespace Chaitin

/-! ## Rendering -/

/-- Decimal digits of `n`, most significant first, when `n ≤ fuel`. Structural recursion keeps
it reducible by `decide`. -/
def decDigitsF : Nat → Nat → List Nat
  | 0, n => [n]
  | f + 1, n => if n < 10 then [n] else decDigitsF f (n / 10) ++ [n % 10]

/-- Decimal digits, most significant first, without leading zeros. -/
def decDigits (n : Nat) : List Nat := decDigitsF n n

def digitCode (d : Nat) : Code := ⟨48 + d % 10, by omega⟩

/-- The letter naming register `r`, for `r < 26`. -/
def regCode (r : Nat) : Code := ⟨97 + r % 26, by omega⟩

def renderNat (n : Nat) : Text := (decDigits n).map digitCode

def Operand.render : Operand → Text
  | .reg r => [regCode r]
  | .const k => renderNat k

def Instr.render : Instr → Text
  | .goto l => 63 :: renderNat l
  | .jump r l => [94, regCode r, 44] ++ renderNat l
  | .goback r => [64, regCode r]
  | .eq r x l => [61, regCode r, 44] ++ x.render ++ 44 :: renderNat l
  | .neq r x l => [35, regCode r, 44] ++ x.render ++ 44 :: renderNat l
  | .right r => [41, regCode r]
  | .left r x => [40, regCode r, 44] ++ x.render
  | .set r x => [38, regCode r, 44] ++ x.render
  | .read r => [33, regCode r]
  | .dump => [47]
  | .halt => [37]

/-- The static prologue `&a,0&b,0…` for `N` registers. -/
def prologue (N : Nat) : List Instr := (List.range N).map fun r => .set r (.const 0)

def Program.render (P : Program) : Text :=
  (prologue P.init.size ++ P.body.toList).flatMap Instr.render

/-! ## Well-formed programs -/

def Operand.ok (N : Nat) : Operand → Bool
  | .reg r => r < N
  | .const k => k < 128

/-- The registers are below `N` and the constants below 128; `halt` is excluded. -/
def Instr.ok (N : Nat) : Instr → Bool
  | .goto _ | .dump => true
  | .jump r _ | .goback r | .right r | .read r => r < N
  | .eq r x _ | .neq r x _ | .left r x | .set r x => r < N && x.ok N
  | .halt => false

/-- `P` is the program of its own rendering: at most 26 registers, all starting at 0; the
body ends in `halt`, has no other `halt`, and doesn't start with `&`; registers, constants and
labels are in range. -/
def Program.WF (P : Program) : Bool :=
  P.init == Array.replicate P.init.size 0 && decide (P.init.size ≤ 26) &&
    P.body.toList.getLast? == some .halt && !(P.body.toList.head?.map isSet).getD false &&
    P.body.toList.dropLast.all (Instr.ok P.init.size) &&
    P.body.toList.all (Instr.labelsOk P.body.size)

/-! ## Reading characters -/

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
  s.close = some ⟨done, N, .idle⟩

theorem regCode_val {r : Nat} (h : r < 26) : (regCode r).val = 97 + r := by
  simp [regCode, Nat.mod_eq_of_lt h]

theorem digitCode_val {d : Nat} (h : d < 10) : (digitCode d).val = 48 + d := by
  simp [digitCode, Nat.mod_eq_of_lt h]

theorem regCode_isDigit (r : Nat) : (regCode r).isDigit = false := by
  have h : (regCode r).val = 97 + r % 26 := rfl
  unfold Code.isDigit; rw [h]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

theorem regCode_isLetter (r : Nat) : (regCode r).isLetter = true := by
  have h : (regCode r).val = 97 + r % 26 := rfl
  unfold Code.isLetter; rw [h]
  simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

theorem digitCode_isDigit (d : Nat) : (digitCode d).isDigit = true := by
  have h : (digitCode d).val = 48 + d % 10 := rfl
  unfold Code.isDigit; rw [h]
  simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

/-- An opcode character (not `%`) closes the instruction in progress and starts a new one. -/
theorem feed_opcode {s s0 : PState} (hs : s.close = some s0) (h0 : s0.mode = .idle) {c : Code}
    (hc : (opOf c).isSome) : feed s c = s0.opcode c := by
  have h37 : c.val ≠ 37 := by intro h; simp [opOf, h] at hc
  have hd : c.isDigit = false := by
    revert hc; simp only [opOf, Code.isDigit]; split <;> simp_all
  have hl : c.isLetter = false := by
    revert hc; simp only [opOf, Code.isLetter]; split <;> simp_all
  have h44 : c.val ≠ 44 := by intro h; simp [opOf, h] at hc
  unfold feed
  cases hm : s.mode with
  | idle =>
    simp only [PState.close, hm] at hs
    cases hs
    simp [h37]
  | ops op args tok =>
    simp only [hd, hl, h44, h37, Bool.false_eq_true, ↓reduceIte, hs, Option.bind_eq_bind,
      Option.bind_some]
  | data bits => simp [PState.close, hm] at hs

theorem feed_percent {s s0 : PState} (hs : s.close = some s0) (h0 : s0.mode = .idle) :
    feed s 37 = some { s0 with done := .halt :: s0.done, mode := .data [] } := by
  unfold feed
  cases hm : s.mode with
  | idle =>
    simp only [PState.close, hm] at hs
    cases hs
    simp
  | ops op args tok =>
    have h1 : (37 : Code).isDigit = false := by decide
    have h2 : (37 : Code).isLetter = false := by decide
    simp [hs, h1, h2]
  | data bits => simp [PState.close, hm] at hs

/-- The slot that the next operand of `op` fills, after `args`. -/
def slotAt (op : Op) (args : List Arg) : Slot := (op.slots[args.length]?).getD .reg

theorem feed_reg {d : List Instr} {N : Nat} {op : Op} {args : List Arg} {r : Nat}
    (hs : slotAt op args ≠ .label) (hr : r < N) (hN : N ≤ 26) :
    feed ⟨d, N, .ops op args .none⟩ (regCode r) = some ⟨d, N, .ops op args (.reg r)⟩ := by
  unfold feed
  simp only [regCode_isDigit, regCode_isLetter, regCode_val (by omega : r < 26)]
  simp only [slotAt] at hs
  simp [hs, hr]

theorem feed_reg_new {d : List Instr} {N : Nat} {op : Op} {args : List Arg}
    (hs : slotAt op args ≠ .label) (hN : N < 26) :
    feed ⟨d, N, .ops op args .none⟩ (regCode N) = some ⟨d, N + 1, .ops op args (.reg N)⟩ := by
  unfold feed
  simp only [regCode_isDigit, regCode_isLetter, regCode_val hN]
  simp only [slotAt] at hs
  simp [hs]

theorem feed_comma {d : List Instr} {N : Nat} {op : Op} {args : List Arg} {tok : Tok} {a : Arg}
    (ha : tok.finish = some a) (hl : args.length + 1 < op.slots.length) :
    feed ⟨d, N, .ops op args tok⟩ 44 = some ⟨d, N, .ops op (args ++ [a]) .none⟩ := by
  unfold feed
  have h1 : (44 : Code).isDigit = false := by decide
  have h2 : (44 : Code).isLetter = false := by decide
  simp only [h1, h2, ha, hl]
  simp

theorem decDigitsF_fuel : ∀ f g n, n ≤ f → n ≤ g → decDigitsF f n = decDigitsF g n
  | 0, 0, _, _, _ => rfl
  | 0, g + 1, n, h, _ => by
    have : n = 0 := by omega
    subst this; simp [decDigitsF]
  | f + 1, 0, n, _, h => by
    have : n = 0 := by omega
    subst this; simp [decDigitsF]
  | f + 1, g + 1, n, hf, hg => by
    simp only [decDigitsF]
    split
    · rfl
    · rw [decDigitsF_fuel f g (n / 10) (by omega) (by omega)]

theorem decDigits_eq (n : Nat) :
    decDigits n = if n < 10 then [n] else decDigits (n / 10) ++ [n % 10] := by
  unfold decDigits
  cases n with
  | zero => rfl
  | succ m =>
    simp only [decDigitsF]
    split
    · rfl
    · rw [decDigitsF_fuel m ((m + 1) / 10) ((m + 1) / 10) (by omega) le_rfl]

theorem renderNat_digits {d : List Instr} {N : Nat} {op : Op} {args : List Arg} (n : Nat)
    (hs : slotAt op args ≠ .reg) (hc : slotAt op args = .regOrConst → n ≤ 127) :
    feedText ⟨d, N, .ops op args .none⟩ (renderNat n) =
      some ⟨d, N, .ops op args (.num n (n == 0))⟩ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    unfold renderNat
    rw [decDigits_eq]
    split
    · next hn =>
      simp only [List.map_cons, List.map_nil, feedText_cons, feedText_nil]
      unfold feed
      simp only [digitCode_isDigit, digitCode_val hn]
      simp only [slotAt] at hs
      simp [hs]
    · next hn =>
      have h10 : n / 10 < n := by omega
      have := ih (n / 10) h10 (fun h => by have := hc h; omega)
      unfold renderNat at this
      rw [List.map_append, feedText_append, this]
      have hz : (n / 10 == 0) = false := by simp; omega
      have hd : n % 10 < 10 := Nat.mod_lt _ (by omega)
      simp only [hz, Option.bind_some, List.map_cons, List.map_nil, feedText_cons, feedText_nil]
      unfold feed
      simp only [digitCode_isDigit, digitCode_val hd]
      have h48 : 48 + n % 10 - 48 = n % 10 := by omega
      have hn' : 10 * (n / 10) + n % 10 = n := by omega
      have hnz : (n == 0) = false := by simp; omega
      simp only [h48, hn', hnz]
      simp only [slotAt] at hs hc
      by_cases hrc : (op.slots[args.length]?).getD .reg = .regOrConst
      · have := hc hrc; simp [hrc]; omega
      · simp [hrc]

def Operand.tok : Operand → Tok
  | .reg r => .reg r
  | .const k => .num k (k == 0)

def Operand.arg : Operand → Arg
  | .reg r => .reg r
  | .const k => .num k

@[simp] theorem Operand.tok_finish (x : Operand) : x.tok.finish = some x.arg := by
  cases x <;> rfl

@[simp] theorem Operand.arg_toOperand (x : Operand) : x.arg.toOperand = x := by
  cases x <;> rfl

theorem feed_operand {d : List Instr} {N : Nat} {op : Op} {args : List Arg} (x : Operand)
    (hs : slotAt op args = .regOrConst) (hx : x.ok N) (hN : N ≤ 26) :
    feedText ⟨d, N, .ops op args .none⟩ x.render = some ⟨d, N, .ops op args x.tok⟩ := by
  cases x with
  | reg r =>
    simp only [Operand.ok, decide_eq_true_eq] at hx
    simp only [Operand.render, feedText_cons, feedText_nil]
    rw [feed_reg (op := op) (args := args) (by rw [hs]; decide) hx hN]
    rfl
  | const k =>
    simp only [Operand.ok, decide_eq_true_eq] at hx
    exact renderNat_digits k (by simp [hs]) (fun _ => by omega)

/-- Opening an instruction with opcode `c`. -/
theorem feed_open {done : List Instr} {N : Nat} {s : PState} (hs : Ready done N s) {c : Code}
    {op : Op} (hc : opOf c = some (some op)) :
    feed s c = some ⟨done, N, .ops op [] .none⟩ := by
  rw [feed_opcode hs rfl (by simp [hc])]
  simp [PState.opcode, hc]

theorem feedText_instr {done : List Instr} {N : Nat} {s : PState} (hs : Ready done N s)
    (hN : N ≤ 26) (i : Instr) (hi : i.ok N) :
    ∃ s', feedText s i.render = some s' ∧ Ready (i :: done) N s' := by
  cases i with
  | goto l =>
    refine ⟨⟨done, N, .ops .goto [] (.num l (l == 0))⟩, ?_, rfl⟩
    simp only [Instr.render, feedText_cons, feed_open hs (rfl : opOf 63 = _), Option.bind_some]
    exact renderNat_digits l (by decide) (fun h => absurd h (by decide))
  | jump r l =>
    simp only [Instr.ok, decide_eq_true_eq] at hi
    refine ⟨⟨done, N, .ops .jump [.reg r] (.num l (l == 0))⟩, ?_, rfl⟩
    simp only [Instr.render, List.cons_append, List.nil_append, feedText_cons,
      feed_open hs (rfl : opOf 94 = _), Option.bind_some,
      feed_reg (op := .jump) (args := []) (by decide) hi hN,
      feed_comma (op := .jump) (args := []) (rfl : Tok.finish (.reg r) = _) (by decide)]
    exact renderNat_digits l (by simp [slotAt, Op.slots]) (by simp [slotAt, Op.slots])
  | goback r =>
    simp only [Instr.ok, decide_eq_true_eq] at hi
    refine ⟨⟨done, N, .ops .goback [] (.reg r)⟩, ?_, rfl⟩
    simp only [Instr.render, feedText_cons, feed_open hs (rfl : opOf 64 = _), Option.bind_some,
      feed_reg (op := .goback) (args := []) (by decide) hi hN, feedText_nil]
  | right r =>
    simp only [Instr.ok, decide_eq_true_eq] at hi
    refine ⟨⟨done, N, .ops .right [] (.reg r)⟩, ?_, rfl⟩
    simp only [Instr.render, feedText_cons, feed_open hs (rfl : opOf 41 = _), Option.bind_some,
      feed_reg (op := .right) (args := []) (by decide) hi hN, feedText_nil]
  | read r =>
    simp only [Instr.ok, decide_eq_true_eq] at hi
    refine ⟨⟨done, N, .ops .read [] (.reg r)⟩, ?_, rfl⟩
    simp only [Instr.render, feedText_cons, feed_open hs (rfl : opOf 33 = _), Option.bind_some,
      feed_reg (op := .read) (args := []) (by decide) hi hN, feedText_nil]
  | eq r x l =>
    simp only [Instr.ok, Bool.and_eq_true, decide_eq_true_eq] at hi
    refine ⟨⟨done, N, .ops .eq [.reg r, x.arg] (.num l (l == 0))⟩, ?_,
      by simp [Ready, PState.close, Op.build, Tok.finish]⟩
    simp only [Instr.render, List.cons_append, List.nil_append, feedText_cons,
      feed_open hs (rfl : opOf 61 = _), Option.bind_some,
      feed_reg (op := .eq) (args := []) (by decide) hi.1 hN,
      feed_comma (op := .eq) (args := []) (rfl : Tok.finish (.reg r) = _) (by decide)]
    rw [feedText_append, feed_operand x (by simp [slotAt, Op.slots]) hi.2 hN, Option.bind_some,
      feedText_cons, feed_comma (Operand.tok_finish x) (by simp [Op.slots]), Option.bind_some]
    exact renderNat_digits l (by simp [slotAt, Op.slots]) (by simp [slotAt, Op.slots])
  | neq r x l =>
    simp only [Instr.ok, Bool.and_eq_true, decide_eq_true_eq] at hi
    refine ⟨⟨done, N, .ops .neq [.reg r, x.arg] (.num l (l == 0))⟩, ?_,
      by simp [Ready, PState.close, Op.build, Tok.finish]⟩
    simp only [Instr.render, List.cons_append, List.nil_append, feedText_cons,
      feed_open hs (rfl : opOf 35 = _), Option.bind_some,
      feed_reg (op := .neq) (args := []) (by decide) hi.1 hN,
      feed_comma (op := .neq) (args := []) (rfl : Tok.finish (.reg r) = _) (by decide)]
    rw [feedText_append, feed_operand x (by simp [slotAt, Op.slots]) hi.2 hN, Option.bind_some,
      feedText_cons, feed_comma (Operand.tok_finish x) (by simp [Op.slots]), Option.bind_some]
    exact renderNat_digits l (by simp [slotAt, Op.slots]) (by simp [slotAt, Op.slots])
  | left r x =>
    simp only [Instr.ok, Bool.and_eq_true, decide_eq_true_eq] at hi
    refine ⟨⟨done, N, .ops .left [.reg r] x.tok⟩, ?_, by simp [Ready, PState.close, Op.build]⟩
    simp only [Instr.render, List.cons_append, List.nil_append, feedText_cons,
      feed_open hs (rfl : opOf 40 = _), Option.bind_some,
      feed_reg (op := .left) (args := []) (by decide) hi.1 hN,
      feed_comma (op := .left) (args := []) (rfl : Tok.finish (.reg r) = _) (by decide)]
    exact feed_operand x (by simp [slotAt, Op.slots]) hi.2 hN
  | set r x =>
    simp only [Instr.ok, Bool.and_eq_true, decide_eq_true_eq] at hi
    refine ⟨⟨done, N, .ops .set [.reg r] x.tok⟩, ?_, by simp [Ready, PState.close, Op.build]⟩
    simp only [Instr.render, List.cons_append, List.nil_append, feedText_cons,
      feed_open hs (rfl : opOf 38 = _), Option.bind_some,
      feed_reg (op := .set) (args := []) (by decide) hi.1 hN,
      feed_comma (op := .set) (args := []) (rfl : Tok.finish (.reg r) = _) (by decide)]
    exact feed_operand x (by simp [slotAt, Op.slots]) hi.2 hN
  | dump =>
    refine ⟨⟨.dump :: done, N, .idle⟩, ?_, rfl⟩
    simp only [Instr.render, feedText_cons, feedText_nil]
    rw [feed_opcode hs rfl (by decide)]
    rfl
  | halt => simp [Instr.ok] at hi

theorem feedText_set_new {done : List Instr} {k : Nat} {s : PState} (hs : Ready done k s)
    (hk : k < 26) :
    ∃ s', feedText s (Instr.set k (.const 0)).render = some s' ∧
      Ready (.set k (.const 0) :: done) (k + 1) s' := by
  refine ⟨⟨done, k + 1, .ops .set [.reg k] (.num 0 true)⟩, ?_, rfl⟩
  simp only [Instr.render, List.cons_append, List.nil_append, feedText_cons,
    feed_open hs (rfl : opOf 38 = _), Option.bind_some,
    feed_reg_new (op := .set) (args := []) (by decide) hk,
    feed_comma (op := .set) (args := []) (rfl : Tok.finish (.reg k) = _) (by decide)]
  exact renderNat_digits 0 (by simp [slotAt, Op.slots]) (fun _ => by omega)

theorem feedText_prologue (k : Nat) (hk : k ≤ 26) :
    ∃ s, feedText PState.init ((prologue k).flatMap Instr.render) = some s ∧
      Ready (prologue k).reverse k s := by
  induction k with
  | zero => exact ⟨PState.init, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨s, hs, hr⟩ := ih (by omega)
    obtain ⟨s', hs', hr'⟩ := feedText_set_new hr (by omega)
    refine ⟨s', ?_, ?_⟩
    · simp only [prologue, List.range_succ, List.map_append, List.flatMap_append,
        feedText_append] at hs ⊢
      simp [hs, hs']
    · simpa [prologue, List.range_succ] using hr'

theorem feedText_instrs {N : Nat} (hN : N ≤ 26) (is : List Instr) (hi : ∀ i ∈ is, i.ok N)
    {done : List Instr} {s : PState} (hs : Ready done N s) :
    ∃ s', feedText s (is.flatMap Instr.render) = some s' ∧ Ready (is.reverse ++ done) N s' := by
  induction is generalizing done s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons i is ih =>
    obtain ⟨s1, h1, r1⟩ := feedText_instr hs hN i (hi i (by simp))
    obtain ⟨s2, h2, r2⟩ := ih (fun j hj => hi j (by simp [hj])) r1
    refine ⟨s2, ?_, by simpa using r2⟩
    rw [List.flatMap_cons, feedText_append, h1, Option.bind_some, h2]

theorem feedText_halt {done : List Instr} {N : Nat} {s : PState} (hs : Ready done N s) :
    feedText s Instr.halt.render = some ⟨.halt :: done, N, .data []⟩ := by
  simp only [Instr.render, feedText_cons, feedText_nil, feed_percent hs rfl, Option.bind_some]

/-! ## Reading bits -/

def accBits (acc : Nat) (bits : List Bool) : Nat := bits.foldl (fun a b => 2 * a + b.toNat) acc

theorem Code.accBits_toBits : ∀ c : Code, accBits 0 c.toBits = c.val := by decide

theorem Code.toBits_length (c : Code) : c.toBits.length = 7 := by simp [Code.toBits]

theorem length_toBits (t : Text) : t.toBits.length = 7 * t.length := by
  simp [Text.toBits, List.length_flatMap, Code.toBits_length, List.sum_replicate, mul_comm]

theorem foldlM_lazy_partial (bits : List Bool) :
    ∀ s : BState, s.InProgram → s.n + bits.length < 7 →
      bits.foldlM BState.feedBitLazy s = some ⟨s.ps, s.n + bits.length, accBits s.acc bits⟩ := by
  induction bits with
  | nil => intro s _ _; rfl
  | cons b bits ih =>
    intro s hs hl
    simp only [List.length_cons] at hl
    simp only [List.foldlM_cons, BState.feedBitLazy_prog hs b, show s.n + 1 < 7 by omega,
      ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
    rw [ih ⟨s.ps, s.n + 1, 2 * s.acc + b.toNat⟩ hs (by simp; omega)]
    simp [accBits, Nat.add_assoc, Nat.add_comm 1]

theorem foldlM_lazy_code (ps : PState) (hps : ∀ bits, ps.mode ≠ .data bits) (c : Code) :
    c.toBits.foldlM BState.feedBitLazy ⟨ps, 0, 0⟩ = (feed ps c).map (⟨·, 0, 0⟩) := by
  have hne : c.toBits ≠ [] := by simp [← List.length_pos_iff, Code.toBits_length]
  have hsplit := List.dropLast_append_getLast hne
  have hlen : c.toBits.dropLast.length = 6 := by simp [Code.toBits_length]
  rw [← hsplit, List.foldlM_append,
    foldlM_lazy_partial _ ⟨ps, 0, 0⟩ hps (by simp [hlen])]
  simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, hlen,
    Nat.zero_add]
  rw [BState.feedBitLazy_prog (s := ⟨ps, 6, _⟩) hps]
  have hacc : 2 * accBits 0 c.toBits.dropLast + (c.toBits.getLast hne).toNat = c.val := by
    rw [← Code.accBits_toBits c]
    conv => rhs; rw [← hsplit]
    simp [accBits, List.foldl_append]
  simp only [show ¬ (6 + 1 < 7) by omega, ↓reduceIte, hacc, c.isLt, ↓reduceDIte]
  cases feed ps c <;> rfl

theorem feed_data {s : PState} {bits : List Bool} (h : s.mode = .data bits) (c : Code) :
    feed s c = none := by
  unfold feed; rw [h]

theorem foldlM_lazy_text (t : Text) : ∀ ps ps' : PState, feedText ps t = some ps' →
    (∀ bits, ps.mode ≠ .data bits) →
    t.toBits.foldlM BState.feedBitLazy ⟨ps, 0, 0⟩ = some ⟨ps', 0, 0⟩ := by
  induction t with
  | nil => intro ps ps' h _; cases h; rfl
  | cons c t ih =>
    intro ps ps' h hps
    rw [feedText_cons] at h
    cases h1 : feed ps c with
    | none => simp [h1] at h
    | some ps1 =>
      rw [h1, Option.bind_some] at h
      simp only [Text.toBits, List.flatMap_cons, List.foldlM_append] at ⊢
      rw [foldlM_lazy_code ps hps c, h1]
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      by_cases hd : ∃ bits, ps1.mode = .data bits
      · obtain ⟨bits, hb⟩ := hd
        cases t with
        | nil => cases h; rfl
        | cons c' t' => simp [feedText_cons, feed_data hb] at h
      · exact ih ps1 ps' h (fun bits hb => hd ⟨bits, hb⟩)

theorem foldlM_lazy_data (s : BState) (bits : List Bool) (hs : s.ps.mode = .data bits) :
    ∀ v : Word, v.foldlM BState.feedBitLazy s =
      some { s with ps := { s.ps with mode := .data (bits ++ v) } } := by
  intro v
  induction v generalizing s bits with
  | nil => cases s with | mk ps n acc => cases ps; simp_all
  | cons b v ih =>
    simp only [List.foldlM_cons]
    have hf : s.feedBitLazy b =
        some { s with ps := { s.ps with mode := .data (bits ++ [b]) } } := by
      unfold BState.feedBitLazy; rw [hs]
    rw [hf]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ih _ (bits ++ [b]) rfl]
    simp

/-! ## The round trip -/

theorem applyStatic_zeros (n : Nat) (rs : List Nat) :
    applyStatic (Array.replicate n 0) (rs.map fun r => .set r (.const 0)) =
      Array.replicate n 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simpa [applyStatic, Operand.eval] using ih

theorem takeWhile_isSet {body : List Instr} (h : (body.head?.map isSet).getD false = false) :
    body.takeWhile isSet = [] ∧ body.dropWhile isSet = body := by
  cases body with
  | nil => simp
  | cons i is => simp at h; simp [h]

theorem buildProgram_render (n : Nat) (body : List Instr)
    (hh : (body.head?.map isSet).getD false = false)
    (hl : body.all (Instr.labelsOk body.length)) :
    buildProgram ((prologue n ++ body).reverse) n =
      some ⟨Array.replicate n 0, body.toArray⟩ := by
  have hpro : ∀ a ∈ prologue n, isSet a = true := by simp [prologue, isSet]
  obtain ⟨ht, hd⟩ := takeWhile_isSet hh
  simp only [buildProgram, List.reverse_reverse, List.takeWhile_append_of_pos hpro, ht,
    List.append_nil, List.dropWhile_append_of_pos hpro, hd, hl, ↓reduceIte]
  rw [prologue, applyStatic_zeros]

/-- `decode` reads a well-formed program back from its text, followed by any data. -/
theorem decode_render (P : Program) (hP : P.WF = true) (d : List Bool) :
    decode (P.render.toBits ++ d) = some (P, d) := by
  simp only [Program.WF, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hP
  obtain ⟨⟨⟨⟨⟨hinit, hN⟩, hlast⟩, hhead⟩, hok⟩, hlab⟩ := hP
  obtain ⟨is, his⟩ := List.getLast?_eq_some_iff.mp hlast
  rw [his, List.dropLast_concat] at hok
  obtain ⟨s1, h1, r1⟩ := feedText_prologue P.init.size hN
  obtain ⟨s2, h2, r2⟩ := feedText_instrs hN is (by simpa using hok) r1
  have h3 := feedText_halt r2
  have htext : feedText PState.init P.render =
      some ⟨(prologue P.init.size ++ P.body.toList).reverse, P.init.size, .data []⟩ := by
    rw [Program.render, his, ← List.append_assoc]
    simp only [List.flatMap_append, feedText_append, h1, h2, Option.bind_some, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, h3]
    simp
  rw [decode_eq_decodeLazy, decodeLazy, List.foldlM_append,
    show BState.init = ⟨PState.init, 0, 0⟩ from rfl,
    foldlM_lazy_text _ _ _ htext (by simp [PState.init])]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [foldlM_lazy_data _ [] rfl d]
  have hb := buildProgram_render P.init.size P.body.toList (by simpa using hhead)
    (by simpa using hlab)
  simp only [Option.bind_some, BState.finish, PState.finish, List.nil_append, hb,
    Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
  cases P
  simp only at hinit ⊢
  rw [← hinit]

end Chaitin
