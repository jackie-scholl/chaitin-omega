import Chaitin.U2.Random.Primcodable

/-!
# U2's semantics with eliminators

Copies of U2's functions written with the eliminators of `Chaitin.U2.Random.Primcodable` in
place of `match`, with list lookups in place of list patterns (`buildS`), `decode₂` in place of
a dependent `if` (`feedProgS`), a plain fold in place of `foldlM` (`parseS`) and an iteration in
place of recursion (`runS`), so that the `primrec` tactic can show each primitive recursive. Each
`*_eq` lemma states that the copy is the original function, so a change to the semantics in
`Syntax.lean` or `Machine.lean` breaks it.
-/

namespace Chaitin.U2

/-! ## The machine -/

/-- `Config.val` with an eliminator. -/
def valS (c : Config) (x : Arg) : ℕ := x.elim c.get fun k => k

theorem val_eq : Config.val = valS := by
  funext c x
  cases x <;> rfl

/-- `exec` with eliminators. -/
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

/-- `step` with an eliminator. -/
def stepS (P : Program) (c : Config) : Result :=
  Option.casesOn (motive := fun _ => Result) P.body[c.pc]? .fatal fun i => exec P i c

theorem step_eq : step = stepS := by
  funext P c
  simp only [step, stepS]
  cases P.body[c.pc]? <;> rfl

/-- One step on results: `halt`, `fatal` and `eof` are fixed points. -/
def runF (P : Program) (r : Result) : Result := r.elim (step P) .halt .fatal .eof

/-- `run` as an iteration of `runF`. -/
def runS (P : Program) (n : ℕ) (c : Config) : Result := (runF P)^[n] (.next c)

theorem run_eq : run = runS := by
  funext P n c
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [runS, Function.iterate_succ_apply, show runF P (.next c) = step P c from rfl]
    simp only [run]
    cases h : step P c with
    | next c' => exact ih c'
    | halt => exact (Function.iterate_fixed (f := runF P) rfl n).symm
    | fatal => exact (Function.iterate_fixed (f := runF P) rfl n).symm
    | eof => exact (Function.iterate_fixed (f := runF P) rfl n).symm

/-- `Program.start` with a list in place of `Array.replicate`. -/
def startS (P : Program) (d : List Bool) : Config :=
  ⟨0, ((List.range P.nregs).map fun _ => 0).toArray, d⟩

theorem start_eq : Program.start = startS := by
  funext P d
  simp only [Program.start, startS]
  congr 1
  apply Array.toList_inj.1
  simp [List.map_const']

/-! ## The parser -/

/-- `finishTok` with an eliminator. -/
def finishTokS (n : ℕ) (t : Tok) : Option (Arg × ℕ) :=
  t.elim none (fun v => some (.reg (v - 1), if v = n + 1 then n + 1 else n))
    fun k _ => some (.const k, n)

theorem finishTok_eq : finishTok = finishTokS := by
  funext n t
  cases t <;> rfl

/-- The register of a register argument; `none` for a constant. -/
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

/-- `viable` with a division in place of a shift. -/
def viableS (s : PState) (n acc : ℕ) : Bool :=
  (List.finRange 16).any fun c => c.val / 2 ^ (4 - n) == acc && (feed s c).isSome

theorem viable_eq : viable = viableS := by
  funext s n acc
  simp [viable, viableS, Nat.shiftRight_eq_div_pow]

theorem decode₂_code {n : ℕ} (h : n < 16) : Encodable.decode₂ Code n = some ⟨n, h⟩ :=
  Encodable.mem_decode₂.2 rfl

theorem decode₂_code_none {n : ℕ} (h : ¬ n < 16) : Encodable.decode₂ Code n = none := by
  rcases hc : Encodable.decode₂ Code n with _ | c
  · rfl
  · have := Encodable.mem_decode₂.1 hc
    exact absurd (this ▸ c.isLt) h

/-- `BState.feedProg` with `decode₂` in place of the dependent `if`. -/
def feedProgS (s : BState) (b : Bool) : Option BState :=
  if s.n + 1 < 4 then
    (if viable s.ps (s.n + 1) (2 * s.acc + b.toNat) then
      some ⟨s.ps, s.n + 1, 2 * s.acc + b.toNat⟩ else none)
  else (Encodable.decode₂ Code (2 * s.acc + b.toNat)).bind fun c => (feed s.ps c).map (⟨·, 0, 0⟩)

theorem feedProg_eq : BState.feedProg = feedProgS := by
  funext s b
  simp only [BState.feedProg, feedProgS]
  by_cases h1 : s.n + 1 < 4
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h3 : 2 * s.acc + b.toNat < 16
    · simp only [h3, ↓reduceDIte, decode₂_code h3]; rfl
    · simp only [h3, ↓reduceDIte, decode₂_code_none h3]; rfl

/-- `feedBit` with eliminators. -/
def feedBitS (s : BState) (b : Bool) : Option BState :=
  s.ps.mode.elim (s.feedProg b) (fun _ _ _ => s.feedProg b)
    (fun bits => some ⟨⟨s.ps.done, s.ps.nregs, .data (bits ++ [b])⟩, s.n, s.acc⟩)

theorem feedBit_eq : BState.feedBit = feedBitS := by
  funext s b
  rcases s with ⟨⟨d, n, _ | ⟨op, args, tok⟩ | bits⟩, k, acc⟩ <;> rfl

/-- `parse` as a plain fold. -/
def parseS (w : Word) : Option BState :=
  w.foldl (fun o b => o.bind fun s => s.feedBit b) (some BState.init)

theorem parse_eq : parse = parseS := by
  funext w
  rw [parseS, Chaitin.foldlM_option]; rfl

/-- `PState.finish` with an eliminator. -/
def finishS (s : PState) : Option (Program × List Bool) :=
  s.mode.elim none (fun _ _ _ => none) fun bits => some (⟨s.done.reverse.toArray, s.nregs⟩, bits)

theorem finish_eq : PState.finish = finishS := by
  funext s
  rcases s with ⟨d, n, _ | _ | bits⟩ <;> rfl

end Chaitin.U2
