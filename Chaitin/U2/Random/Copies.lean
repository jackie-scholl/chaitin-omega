import Chaitin.U2.ParseFacts
import Chaitin.U2.Random.Primcodable

/-!
# U2's semantics with eliminators

Copies of U2's `exec`, `Op.build`, `PState.close`, `feed` and `BState.feedBit` written with the
eliminators of `Chaitin.U2.Random.Primcodable` (and list lookups for `Op.build`) in place of
`match`, so that each is visibly primitive recursive. Each `*_eq` lemma states that the copy is
the core function, by cases and `rfl`; a change to the semantics in `Syntax.lean` or
`Machine.lean` breaks it. `BState.feedProg` (`Chaitin.U2.ParseFacts`, linked by
`feedBit_prog`) is the program-text branch of `BState.feedBit`.
-/

namespace Chaitin.U2

/-- `exec` with eliminators in place of `match`. -/
def execS (P : Program) (i : Instr) (c : Config) : Result :=
  i.elim
    (fun r x t => if c.get r = c.val x then
        (if c.get t < P.body.size then .next { c with pc := c.get t } else .fatal)
      else .next c.adv)
    (fun r x => .next (c.put r (c.val x)).adv)
    (fun r x => .next (c.put r (c.get r + c.val x)).adv)
    (fun r => List.casesOn (motive := fun _ => Result) c.input .eof fun b bs =>
      .next { (c.put r b.toNat).adv with input := bs })
    (if c.input = [] then .halt else .fatal)

theorem exec_eq : exec = execS := by
  funext P i c
  cases i with
  | read r => obtain ⟨_, _, _ | _⟩ := c <;> rfl
  | _ => rfl

def argReg (a : Arg) : Option ℕ := a.elim some fun _ => none


/-- `Op.build` with list lookups in place of list patterns. -/
def buildS : Op → List Arg → Option Instr
  | .eq, l => if l.length = 3 then
      (l[0]?.bind argReg).bind fun r => l[1]?.bind fun x =>
        (l[2]?.bind argReg).map fun t => .eq r x t else none
  | .set, l => if l.length = 2 then (l[0]?.bind argReg).bind fun r => l[1]?.map (.set r) else none
  | .add, l => if l.length = 2 then (l[0]?.bind argReg).bind fun r => l[1]?.map (.add r) else none
  | .read, l => if l.length = 1 then (l[0]?.bind argReg).map .read else none

theorem build_eq : Op.build = buildS := by
  funext o l
  cases o <;> rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;>
    (try cases a) <;> (try cases b) <;> (try cases c) <;>
    rfl

/-- `close` with eliminators. -/
def closeS (s : PState) : Option PState :=
  s.mode.elim none
    (fun op args tok => (finishTok s.nregs tok).bind fun p =>
      (op.build (args ++ [p.1])).bind fun i => some ⟨i :: s.done, p.2, .idle⟩)
    (fun _ => none)

theorem close_eq : PState.close = closeS := by
  funext s
  rcases s with ⟨d, n, _ | ⟨op, args, tok⟩ | b⟩
  · rfl
  · cases tok <;> rfl
  · rfl

/-- `feed` with eliminators. -/
def feedS (s : PState) (c : Code) : Option PState :=
  s.mode.elim (s.start c)
    (fun op args tok =>
      if c.val < 8 then
        (tok.elim (some (c.val + 1)) (fun v => some (8 * v + c.val + 1)) fun _ _ => none).bind
          fun v => if v ≤ s.nregs + 1 then some ⟨s.done, s.nregs, .ops op args (.name v)⟩
            else none
      else if c.val = 14 ∨ c.val = 15 then
        if !(op.slots[args.length]?).getD false then none
        else tok.elim (some ⟨s.done, s.nregs, .ops op args (.num (c.val - 14) (c.val - 14 == 0))⟩)
          (fun _ => none)
          (fun n z => if z then none
            else some ⟨s.done, s.nregs, .ops op args (.num (2 * n + (c.val - 14)) false)⟩)
      else if c.val = 9 then
        (finishTok s.nregs tok).bind fun p =>
          if args.length + 1 < op.slots.length then
            some ⟨s.done, p.2, .ops op (args ++ [p.1]) .none⟩
          else none
      else (PState.close ⟨s.done, s.nregs, .ops op args tok⟩).bind fun s' => s'.start c)
    (fun _ => none)

theorem feed_eq : feed = feedS := by
  funext s c
  rcases s with ⟨d, n, _ | ⟨op, args, tok⟩ | b⟩
  · rfl
  · cases tok <;> rfl
  · rfl

/-- `feedBit` with eliminators. -/
def feedBitS (s : BState) (b : Bool) : Option BState :=
  s.ps.mode.elim (s.feedProg b) (fun _ _ _ => s.feedProg b)
    (fun bits => some ⟨⟨s.ps.done, s.ps.nregs, .data (bits ++ [b])⟩, s.n, s.acc⟩)

theorem feedBit_eq : BState.feedBit = feedBitS := by
  funext s b
  rcases s with ⟨⟨d, n, _ | ⟨op, args, tok⟩ | bits⟩, k, acc⟩ <;> rfl

end Chaitin.U2
