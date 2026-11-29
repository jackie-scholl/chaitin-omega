import Chaitin.U2.Random.MachinePrimrec
import Chaitin.U2.Universal.Render

/-!
# U2's `decode` is primitive recursive

Each parser function is rewritten with eliminators (`build_eq`, `close_eq`, `feed_eq`,
`feedBit_eq`) and shown primitive recursive. Functions of a symbol (`Code = Fin 16`) or an
opcode are primitive recursive because their domain is finite.
-/

namespace Chaitin.U2

open Chaitin

/-! ## Finishing a token and building an instruction -/

theorem finishTok_primrec : Primrec₂ finishTok := by
  have hn : Primrec fun q : (ℕ × Tok) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have h := tok_elim_primrec (t := fun p : ℕ × Tok => p.2) (none := fun _ => none)
    (name := fun p v => some (Arg.reg (v - 1), if v = p.1 + 1 then p.1 + 1 else p.1))
    (num := fun p k _ => some (Arg.const k, p.1)) Primrec.snd (Primrec.const none)
    (Primrec.option_some.comp (Primrec.pair (arg_reg_primrec.comp (Primrec.nat_sub.comp
      Primrec.snd (Primrec.const 1))) (Primrec.ite (Primrec.eq.comp Primrec.snd
        (Primrec.succ.comp hn)) (Primrec.succ.comp hn) hn))).to₂
    (Primrec.option_some.comp (Primrec.pair (arg_const_primrec.comp (Primrec.fst.comp
      Primrec.snd)) (Primrec.fst.comp Primrec.fst))).to₂
  refine h.of_eq fun p => ?_
  obtain ⟨n, t⟩ := p
  cases t <;> rfl

def argReg (a : Arg) : Option ℕ := a.elim some fun _ => none

theorem argReg_primrec : Primrec argReg :=
  arg_elim_primrec Primrec.id (Primrec.option_some.comp Primrec.snd).to₂ (Primrec.const none).to₂

/-- `Op.build` with list lookups in place of list patterns. -/
def buildS : Op → List Arg → Option Instr
  | .eq, l => if l.length = 3 then
      (l[0]?.bind argReg).bind fun r => l[1]?.bind fun x =>
        (l[2]?.bind argReg).map fun t => .eq r x t else none
  | .set, l => if l.length = 2 then (l[0]?.bind argReg).bind fun r => l[1]?.map (.set r) else none
  | .add, l => if l.length = 2 then (l[0]?.bind argReg).bind fun r => l[1]?.map (.add r) else none
  | .read, l => if l.length = 1 then (l[0]?.bind argReg).map .read else none

theorem build_eq (o : Op) (l : List Arg) : o.build l = buildS o l := by
  cases o <;> rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;>
    (try cases a) <;> (try cases b) <;> (try cases c) <;>
    rfl

section Build

private theorem hget (i : ℕ) : Primrec fun p : (Op × List Arg) => p.2[i]? :=
  Primrec.list_getElem?.comp Primrec.snd (Primrec.const i)

private theorem hlen (k : ℕ) : PrimrecPred fun p : (Op × List Arg) => p.2.length = k :=
  Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const k)

private theorem hreg (i : ℕ) : Primrec fun p : (Op × List Arg) => p.2[i]?.bind argReg :=
  Primrec.option_bind (hget i) (argReg_primrec.comp Primrec.snd).to₂

/-- The `set` and `add` cases of `buildS`. -/
private theorem buildS_two_primrec {f : ℕ → Arg → Instr} (hf : Primrec₂ f) :
    Primrec fun p : Op × List Arg => if p.2.length = 2 then
      (p.2[0]?.bind argReg).bind fun r => p.2[1]?.map (f r) else none :=
  Primrec.ite (hlen 2) (Primrec.option_bind (hreg 0) (Primrec.option_map
    ((hget 1).comp Primrec.fst) (hf.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)
    (Primrec.const none)

end Build

theorem buildS_primrec : Primrec fun p : Op × List Arg => buildS p.1 p.2 := by
  refine Primrec.finite_cases (F := fun o p => buildS o p.2) Primrec.fst fun o => ?_
  cases o
  · have ht : Primrec fun q : ((Op × List Arg) × ℕ) × Arg => q.1.1.2[2]?.bind argReg :=
      (hreg 2).comp (Primrec.fst.comp Primrec.fst)
    exact Primrec.ite (hlen 3) (Primrec.option_bind (hreg 0)
      (Primrec.option_bind ((hget 1).comp Primrec.fst) (Primrec.option_map ht
        (instr_eq_primrec.comp (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂).to₂).to₂)
      (Primrec.const none)
  · exact buildS_two_primrec instr_set_primrec
  · exact buildS_two_primrec instr_add_primrec
  · exact Primrec.ite (hlen 1) (Primrec.option_map (hreg 0)
      (instr_read_primrec.comp Primrec.snd).to₂) (Primrec.const none)

theorem build_primrec : Primrec₂ Op.build :=
  buildS_primrec.of_eq fun p => (build_eq p.1 p.2).symm

/-! ## Reading symbols -/

/-- `close` with eliminators. -/
def closeS (s : PState) : Option PState :=
  s.mode.elim none
    (fun op args tok => (finishTok s.nregs tok).bind fun p =>
      (op.build (args ++ [p.1])).bind fun i => some ⟨i :: s.done, p.2, .idle⟩)
    (fun _ => none)

theorem close_eq (s : PState) : s.close = closeS s := by
  rcases s with ⟨d, n, _ | ⟨op, args, tok⟩ | b⟩
  · rfl
  · cases tok <;> rfl
  · rfl

theorem close_primrec : Primrec PState.close := by
  refine Primrec.of_eq (f := closeS) ?_ fun s => (close_eq s).symm
  unfold closeS
  refine mode_elim_primrec pstate_mode_primrec (Primrec.const none) ?_ (Primrec.const none).to₂
  refine Primrec.option_bind (finishTok_primrec.comp (pstate_nregs_primrec.comp Primrec.fst)
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) ?_
  refine Primrec.option_bind (build_primrec.comp
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      Primrec.fst))) (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.const [])))) ?_
  exact Primrec.option_some.comp (pstate_mk_primrec
    (Primrec.list_cons.comp Primrec.snd (pstate_done_primrec.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const _))

theorem pstart_primrec : Primrec₂ PState.start := by
  unfold PState.start
  refine Primrec.ite (Primrec.eq.comp (Primrec.fin_val.comp Primrec.snd) (Primrec.const 13))
    (Primrec.option_some.comp (pstate_mk_primrec (Primrec.list_cons.comp (Primrec.const _)
      (pstate_done_primrec.comp Primrec.fst)) (pstate_nregs_primrec.comp Primrec.fst)
      (Primrec.const _))) ?_
  exact Primrec.option_map ((Primrec.dom_finite opOf).comp Primrec.snd)
    (pstate_mk_primrec (pstate_done_primrec.comp (Primrec.fst.comp Primrec.fst))
      (pstate_nregs_primrec.comp (Primrec.fst.comp Primrec.fst))
      (mode_ops_primrec.comp (Primrec.pair Primrec.snd (Primrec.const ([], .none))))).to₂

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

theorem feed_eq (s : PState) (c : Code) : feed s c = feedS s c := by
  rcases s with ⟨d, n, _ | ⟨op, args, tok⟩ | b⟩
  · rfl
  · cases tok <;> rfl
  · rfl

/-- The context of the `ops` branch of `feedS`. -/
private abbrev FCtx := (PState × Code) × (Op × List Arg × Tok)

section Feed

variable {β : Type*} [Primcodable β]

private theorem fsome {f : FCtx × β → List Instr} {g : FCtx × β → ℕ} {o : FCtx × β → Op}
    {a : FCtx × β → List Arg} {t : FCtx × β → Tok} (hf : Primrec f) (hg : Primrec g)
    (ho : Primrec o) (ha : Primrec a) (ht : Primrec t) :
    Primrec fun q => some (PState.mk (f q) (g q) (.ops (o q) (a q) (t q))) :=
  Primrec.option_some.comp (pstate_mk_primrec hf hg (mode_ops_primrec.comp
    (Primrec.pair ho (Primrec.pair ha ht))))

end Feed

theorem feed_primrec : Primrec₂ feed := by
  refine Primrec.of_eq (f := fun p : PState × Code => feedS p.1 p.2) ?_
    fun p => (feed_eq p.1 p.2).symm
  unfold feedS
  refine mode_elim_primrec (pstate_mode_primrec.comp Primrec.fst) pstart_primrec ?_
    (Primrec.const none).to₂
  have qS : Primrec fun q : FCtx => q.1.1 := Primrec.fst.comp Primrec.fst
  have qC : Primrec fun q : FCtx => q.1.2 := Primrec.snd.comp Primrec.fst
  have qO : Primrec fun q : FCtx => q.2.1 := Primrec.fst.comp Primrec.snd
  have qA : Primrec fun q : FCtx => q.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have qT : Primrec fun q : FCtx => q.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have qv : Primrec fun q : FCtx => q.1.2.val := Primrec.fin_val.comp qC
  refine Primrec.ite (Primrec.nat_lt.comp qv (Primrec.const 8)) ?_ ?_
  · refine Primrec.option_bind (tok_elim_primrec qT (Primrec.option_some.comp
      (Primrec.succ.comp qv)) (Primrec.option_some.comp (Primrec.succ.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 8) Primrec.snd) (qv.comp Primrec.fst)))).to₂
      (Primrec.const none).to₂) ?_
    exact Primrec.ite (Primrec.nat_le.comp Primrec.snd (Primrec.succ.comp
        (pstate_nregs_primrec.comp (qS.comp Primrec.fst))))
      (fsome (pstate_done_primrec.comp (qS.comp .fst)) (pstate_nregs_primrec.comp (qS.comp .fst))
        (qO.comp .fst) (qA.comp .fst) (tok_name_primrec.comp Primrec.snd))
      (Primrec.const none)
  refine Primrec.ite (PrimrecPred.or (Primrec.eq.comp qv (Primrec.const 14))
    (Primrec.eq.comp qv (Primrec.const 15))) ?_ ?_
  · have qd : Primrec fun q : FCtx => q.1.2.val - 14 := Primrec.nat_sub.comp qv (Primrec.const 14)
    refine Primrec.ite (Primrec.eq.comp (Primrec.not.comp (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp ((Primrec.dom_finite Op.slots).comp qO)
        (Primrec.list_length.comp qA)) (Primrec.const false))) (Primrec.const true))
      (Primrec.const none) ?_
    refine tok_elim_primrec qT ?_ (Primrec.const none).to₂ ?_
    · exact fsome (f := fun q => q.1.1.1.done) (pstate_done_primrec.comp (qS.comp .fst))
        (pstate_nregs_primrec.comp (qS.comp .fst)) (qO.comp .fst) (qA.comp .fst)
        (tok_num_primrec.comp (qd.comp .fst) (Primrec.beq.comp (qd.comp .fst) (Primrec.const 0)))
        |>.comp (Primrec.pair Primrec.id (Primrec.const ()))
    · refine Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true))
        (Primrec.const none) ?_
      exact fsome (pstate_done_primrec.comp (qS.comp .fst))
        (pstate_nregs_primrec.comp (qS.comp .fst)) (qO.comp .fst) (qA.comp .fst)
        (tok_num_primrec.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.fst.comp Primrec.snd)) (qd.comp .fst)) (Primrec.const false))
  refine Primrec.ite (Primrec.eq.comp qv (Primrec.const 9)) ?_ ?_
  · refine Primrec.option_bind (finishTok_primrec.comp (pstate_nregs_primrec.comp qS) qT) ?_
    exact Primrec.ite (Primrec.nat_lt.comp
        (Primrec.succ.comp (Primrec.list_length.comp (qA.comp .fst)))
        (Primrec.list_length.comp ((Primrec.dom_finite Op.slots).comp (qO.comp .fst))))
      (fsome (pstate_done_primrec.comp (qS.comp .fst)) (Primrec.snd.comp Primrec.snd)
        (qO.comp .fst) (Primrec.list_append.comp (qA.comp .fst)
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const [])))
        (Primrec.const _))
      (Primrec.const none)
  · exact Primrec.option_bind (close_primrec.comp (pstate_mk_primrec
      (pstate_done_primrec.comp qS) (pstate_nregs_primrec.comp qS)
      (mode_ops_primrec.comp (Primrec.pair qO (Primrec.pair qA qT)))))
      (pstart_primrec.comp Primrec.snd (qC.comp Primrec.fst)).to₂

/-! ## Reading bits -/

theorem viable_primrec : Primrec fun p : PState × ℕ × ℕ => viable p.1 p.2.1 p.2.2 := by
  have h : Primrec₂ fun (p : PState × ℕ × ℕ) (c : Code) =>
      (c.val / 2 ^ (4 - p.2.1) == p.2.2 && (feed p.1 c).isSome) :=
    Primrec.and.comp (Primrec.beq.comp (Primrec.nat_div.comp (Primrec.fin_val.comp Primrec.snd)
      (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_sub.comp (Primrec.const 4)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.option_isSome.comp (feed_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
  exact (Primrec.list_any (Primrec.const (List.finRange 16)) h).of_eq fun p => by
    simp [viable, Nat.shiftRight_eq_div_pow]

theorem encode_code (c : Code) : Encodable.encode c = c.val := rfl

theorem decode₂_code {n : ℕ} (h : n < 16) : Encodable.decode₂ Code n = some ⟨n, h⟩ :=
  Encodable.mem_decode₂.2 rfl

theorem decode₂_code_none {n : ℕ} (h : ¬ n < 16) : Encodable.decode₂ Code n = none := by
  rcases hc : Encodable.decode₂ Code n with _ | c
  · rfl
  · have := Encodable.mem_decode₂.1 hc
    rw [encode_code] at this
    exact absurd (this ▸ c.isLt) h

theorem feedProg_primrec : Primrec₂ BState.feedProg := by
  have hacc : Primrec fun p : BState × Bool => 2 * p.1.acc + p.2.toNat :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (bstate_acc_primrec.comp Primrec.fst)) ((Primrec.dom_bool Bool.toNat).comp Primrec.snd)
  have hn : Primrec fun p : BState × Bool => p.1.n + 1 :=
    Primrec.succ.comp (bstate_n_primrec.comp Primrec.fst)
  have hps : Primrec fun p : BState × Bool => p.1.ps := bstate_ps_primrec.comp Primrec.fst
  refine Primrec.of_eq (f := fun p : BState × Bool => if p.1.n + 1 < 4 then
      (if viable p.1.ps (p.1.n + 1) (2 * p.1.acc + p.2.toNat) then
        some ⟨p.1.ps, p.1.n + 1, 2 * p.1.acc + p.2.toNat⟩ else none)
    else (Encodable.decode₂ Code (2 * p.1.acc + p.2.toNat)).bind fun c =>
      (feed p.1.ps c).map (⟨·, 0, 0⟩)) ?_ fun p => ?_
  · refine Primrec.ite (Primrec.nat_lt.comp hn (Primrec.const 4)) ?_ ?_
    · exact Primrec.ite (Primrec.eq.comp (viable_primrec.comp (Primrec.pair hps
          (Primrec.pair hn hacc))) (Primrec.const true))
        (Primrec.option_some.comp (bstate_mk_primrec hps hn hacc))
        (Primrec.const none)
    · refine Primrec.option_bind (Primrec.decode₂.comp hacc) ?_
      exact Primrec.option_map (feed_primrec.comp (hps.comp Primrec.fst) Primrec.snd)
        (bstate_mk_primrec Primrec.snd (Primrec.const 0) (Primrec.const 0)).to₂
  · obtain ⟨s, b⟩ := p
    simp only [BState.feedProg]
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

theorem feedBit_eq (s : BState) (b : Bool) : s.feedBit b = feedBitS s b := by
  rcases s with ⟨⟨d, n, _ | ⟨op, args, tok⟩ | bits⟩, k, acc⟩ <;> rfl

theorem feedBit_primrec : Primrec₂ BState.feedBit := by
  refine Primrec.of_eq (f := fun p : BState × Bool => feedBitS p.1 p.2) ?_
    fun p => (feedBit_eq p.1 p.2).symm
  unfold feedBitS
  refine mode_elim_primrec (pstate_mode_primrec.comp (bstate_ps_primrec.comp Primrec.fst))
    feedProg_primrec (feedProg_primrec.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)).to₂ ?_
  have hs : Primrec fun q : (BState × Bool) × List Bool => q.1.1 := Primrec.fst.comp Primrec.fst
  exact Primrec.option_some.comp (bstate_mk_primrec (pstate_mk_primrec
    (pstate_done_primrec.comp (bstate_ps_primrec.comp hs))
    (pstate_nregs_primrec.comp (bstate_ps_primrec.comp hs))
    (mode_data_primrec.comp (Primrec.list_append.comp Primrec.snd (Primrec.list_cons.comp
      (Primrec.snd.comp Primrec.fst) (Primrec.const [])))))
    (bstate_n_primrec.comp hs) (bstate_acc_primrec.comp hs))

theorem parse_primrec : Primrec parse := by
  refine (Primrec.list_foldl Primrec.id (Primrec.const (some BState.init))
    (Primrec.option_bind (Primrec.fst.comp Primrec.snd)
      (feedBit_primrec.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp
        Primrec.fst))).to₂).to₂).of_eq fun w => ?_
  rw [Chaitin.foldlM_option]; rfl

/-! ## The program -/

theorem decode_primrec : Primrec decode := by
  refine Primrec.option_bind parse_primrec ?_
  refine Primrec₂.of_eq (f := fun (_ : Word) (s : BState) => s.ps.mode.elim none
    (fun _ _ _ => none) fun bits => some (Program.mk s.ps.done.reverse.toArray s.ps.nregs, bits))
    ?_ fun w s => ?_
  · have hs : Primrec fun q : (Word × BState) × List Bool => q.1.2.ps :=
      bstate_ps_primrec.comp (Primrec.snd.comp Primrec.fst)
    refine mode_elim_primrec (pstate_mode_primrec.comp (bstate_ps_primrec.comp Primrec.snd))
      (Primrec.const none) (Primrec.const none).to₂ ?_
    exact Primrec.option_some.comp (Primrec.pair (program_mk_primrec
      (Primrec.list_toArray.comp (Primrec.list_reverse.comp (pstate_done_primrec.comp hs)))
      (pstate_nregs_primrec.comp hs)) Primrec.snd)
  · rcases s with ⟨⟨d, n, _ | _ | bits⟩, k, acc⟩ <;> rfl

end Chaitin.U2
