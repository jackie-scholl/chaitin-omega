import Chaitin.Random.MachinePrimrec

/-!
# `decode` is primitive recursive

The parser's types get `Primcodable` instances as in `Chaitin.Random.Primcodable`, and each
parser function is rewritten with eliminators (`feed_eq`, `build_eq`, …) and shown primitive
recursive. Functions of a character (`Code = Fin 128`) or an opcode are primitive recursive
because their domain is finite.
-/

namespace Chaitin

variable {α σ : Type*} [Primcodable α] [Primcodable σ]

/-! ## Finite types -/

def opList : List Op := [.goto, .jump, .goback, .eq, .neq, .right, .left, .set, .read]

def opEquiv : Op ≃ Fin 9 where
  toFun o := ⟨opList.idxOf o, by cases o <;> decide⟩
  invFun i := opList.getD i.val .goto
  left_inv o := by cases o <;> rfl
  right_inv i := by revert i; decide

instance : Primcodable Op := Primcodable.ofEquiv _ opEquiv
instance : Fintype Op := Fintype.ofEquiv (Fin 9) opEquiv.symm
instance : Inhabited Op := ⟨.goto⟩

def slotEquiv : Slot ≃ Fin 3 where
  toFun | .reg => 0 | .label => 1 | .regOrConst => 2
  invFun i := [Slot.reg, .label, .regOrConst].getD i.val .reg
  left_inv o := by cases o <;> rfl
  right_inv i := by revert i; decide

instance : Primcodable Slot := Primcodable.ofEquiv _ slotEquiv
instance : Fintype Slot := Fintype.ofEquiv (Fin 3) slotEquiv.symm

/-! ## Operands as parsed -/

def argEquiv : Arg ≃ ℕ ⊕ ℕ where
  toFun | .reg r => .inl r | .num n => .inr n
  invFun | .inl r => .reg r | .inr n => .num n
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Primcodable Arg := Primcodable.ofEquiv _ argEquiv

def Arg.elim {τ : Sort*} (f g : ℕ → τ) : Arg → τ
  | .reg r => f r
  | .num n => g n

theorem Primrec.arg_elim {x : α → Arg} {f g : α → ℕ → σ} (hx : Primrec x)
    (hf : Primrec₂ f) (hg : Primrec₂ g) : Primrec fun a => (x a).elim (f a) (g a) :=
  ((sum_elim₂ hf hg).comp Primrec.id ((Primrec.of_equiv (e := argEquiv)).comp hx)).of_eq
    fun a => by cases x a <;> rfl

theorem Primrec.arg_reg : Primrec Arg.reg :=
  (Primrec.of_equiv_symm (e := argEquiv)).comp Primrec.sumInl

theorem Primrec.arg_num : Primrec Arg.num :=
  (Primrec.of_equiv_symm (e := argEquiv)).comp Primrec.sumInr

theorem Primrec.arg_toOperand : Primrec Arg.toOperand :=
  (Primrec.arg_elim Primrec.id (Primrec.operand_reg.comp Primrec.snd).to₂
    (Primrec.operand_const.comp Primrec.snd).to₂).of_eq fun a => by cases a <;> rfl

def tokEquiv : Tok ≃ Unit ⊕ (ℕ × Bool) ⊕ ℕ where
  toFun | .none => .inl () | .num n z => .inr (.inl (n, z)) | .reg r => .inr (.inr r)
  invFun | .inl _ => .none | .inr (.inl (n, z)) => .num n z | .inr (.inr r) => .reg r
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

instance : Primcodable Tok := Primcodable.ofEquiv _ tokEquiv

def Tok.elim {τ : Sort*} (none : τ) (num : ℕ → Bool → τ) (reg : ℕ → τ) : Tok → τ
  | .none => none
  | .num n z => num n z
  | .reg r => reg r

theorem Primrec.tok_elim {t : α → Tok} {none : α → σ} {num : α → ℕ → Bool → σ}
    {reg : α → ℕ → σ} (ht : Primrec t) (hnone : Primrec none)
    (hnum : Primrec₂ fun a (p : ℕ × Bool) => num a p.1 p.2) (hreg : Primrec₂ reg) :
    Primrec fun a => (t a).elim (none a) (num a) (reg a) := by
  have hu : Primrec₂ fun a (_ : Unit) => none a := (hnone.comp Primrec.fst).to₂
  refine ((sum_elim₂ hu (sum_elim₂ hnum hreg)).comp Primrec.id
    ((Primrec.of_equiv (e := tokEquiv)).comp ht)).of_eq fun a => ?_
  cases t a <;> rfl

theorem Primrec.tok_none : Primrec fun (_ : α) => Tok.none := Primrec.const _

theorem Primrec.tok_num : Primrec₂ Tok.num :=
  ((Primrec.of_equiv_symm (e := tokEquiv)).comp (Primrec.sumInr.comp Primrec.sumInl)).of_eq
    fun _ => rfl

theorem Primrec.tok_reg : Primrec Tok.reg :=
  (Primrec.of_equiv_symm (e := tokEquiv)).comp (Primrec.sumInr.comp Primrec.sumInr)

/-! ## Parser states -/

def modeEquiv : Mode ≃ Unit ⊕ (Op × List Arg × Tok) ⊕ List Bool where
  toFun | .idle => .inl () | .ops o a t => .inr (.inl (o, a, t)) | .data b => .inr (.inr b)
  invFun | .inl _ => .idle | .inr (.inl (o, a, t)) => .ops o a t | .inr (.inr b) => .data b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

instance : Primcodable Mode := Primcodable.ofEquiv _ modeEquiv

def Mode.elim {τ : Sort*} (idle : τ) (ops : Op → List Arg → Tok → τ) (data : List Bool → τ) :
    Mode → τ
  | .idle => idle
  | .ops o a t => ops o a t
  | .data b => data b

theorem Primrec.mode_elim {m : α → Mode} {idle : α → σ} {ops : α → Op → List Arg → Tok → σ}
    {data : α → List Bool → σ} (hm : Primrec m) (hidle : Primrec idle)
    (hops : Primrec₂ fun a (p : Op × List Arg × Tok) => ops a p.1 p.2.1 p.2.2)
    (hdata : Primrec₂ data) :
    Primrec fun a => (m a).elim (idle a) (ops a) (data a) := by
  have hu : Primrec₂ fun a (_ : Unit) => idle a := (hidle.comp Primrec.fst).to₂
  refine ((sum_elim₂ hu (sum_elim₂ hops hdata)).comp Primrec.id
    ((Primrec.of_equiv (e := modeEquiv)).comp hm)).of_eq fun a => ?_
  cases m a <;> rfl

theorem Primrec.mode_ops : Primrec fun p : Op × List Arg × Tok => Mode.ops p.1 p.2.1 p.2.2 :=
  ((Primrec.of_equiv_symm (e := modeEquiv)).comp (Primrec.sumInr.comp Primrec.sumInl)).of_eq
    fun _ => rfl

theorem Primrec.mode_data : Primrec Mode.data :=
  (Primrec.of_equiv_symm (e := modeEquiv)).comp (Primrec.sumInr.comp Primrec.sumInr)

def pstateEquiv : PState ≃ List Instr × ℕ × Mode :=
  ⟨fun s => (s.done, s.nregs, s.mode), fun p => ⟨p.1, p.2.1, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Primcodable PState := Primcodable.ofEquiv _ pstateEquiv

theorem Primrec.pstate_done : Primrec PState.done :=
  Primrec.fst.comp (Primrec.of_equiv (e := pstateEquiv))

theorem Primrec.pstate_nregs : Primrec PState.nregs :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := pstateEquiv)))

theorem Primrec.pstate_mode : Primrec PState.mode :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := pstateEquiv)))

theorem Primrec.pstate_mk {f : α → List Instr} {g : α → ℕ} {h : α → Mode} (hf : Primrec f)
    (hg : Primrec g) (hh : Primrec h) : Primrec fun a => PState.mk (f a) (g a) (h a) :=
  (Primrec.of_equiv_symm (e := pstateEquiv)).comp (Primrec.pair hf (Primrec.pair hg hh))

def bstateEquiv : BState ≃ PState × ℕ × ℕ :=
  ⟨fun s => (s.ps, s.n, s.acc), fun p => ⟨p.1, p.2.1, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Primcodable BState := Primcodable.ofEquiv _ bstateEquiv

theorem Primrec.bstate_ps : Primrec BState.ps :=
  Primrec.fst.comp (Primrec.of_equiv (e := bstateEquiv))

theorem Primrec.bstate_n : Primrec BState.n :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := bstateEquiv)))

theorem Primrec.bstate_acc : Primrec BState.acc :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := bstateEquiv)))

theorem Primrec.bstate_mk {f : α → PState} {g h : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) (hh : Primrec h) : Primrec fun a => BState.mk (f a) (g a) (h a) :=
  (Primrec.of_equiv_symm (e := bstateEquiv)).comp (Primrec.pair hf (Primrec.pair hg hh))

/-! ## Instruction constructors -/

theorem Primrec.instr_goto : Primrec Instr.goto :=
  (Primrec.instr_ofS.comp Primrec.sumInl).of_eq fun _ => rfl

theorem Primrec.instr_jump : Primrec₂ Instr.jump :=
  (Primrec.instr_ofS.comp (Primrec.sumInr.comp Primrec.sumInl)).of_eq fun _ => rfl

theorem Primrec.instr_goback : Primrec Instr.goback :=
  (Primrec.instr_ofS.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl))).of_eq
    fun _ => rfl

theorem Primrec.instr_eq : Primrec fun p : ℕ × Operand × ℕ => Instr.eq p.1 p.2.1 p.2.2 :=
  (Primrec.instr_ofS.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
    Primrec.sumInl)))).of_eq fun _ => rfl

theorem Primrec.instr_neq : Primrec fun p : ℕ × Operand × ℕ => Instr.neq p.1 p.2.1 p.2.2 :=
  (Primrec.instr_ofS.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
    (Primrec.sumInr.comp Primrec.sumInl))))).of_eq fun _ => rfl

theorem Primrec.instr_right : Primrec Instr.right :=
  (Primrec.instr_ofS.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl)))))).of_eq fun _ => rfl

theorem Primrec.instr_left : Primrec₂ Instr.left :=
  (Primrec.instr_ofS.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
      Primrec.sumInl))))))).of_eq fun _ => rfl

theorem Primrec.instr_set : Primrec₂ Instr.set :=
  (Primrec.instr_ofS.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
      Primrec.sumInl)))))))).of_eq fun _ => rfl

theorem Primrec.instr_read : Primrec Instr.read :=
  (Primrec.instr_ofS.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
      (Primrec.sumInr.comp Primrec.sumInl))))))))).of_eq fun _ => rfl

/-! ## Building an instruction from its operands -/

def argReg (a : Arg) : Option ℕ := a.elim some fun _ => none
def argNum (a : Arg) : Option ℕ := a.elim (fun _ => none) some

theorem Primrec.argReg : Primrec argReg :=
  Primrec.arg_elim Primrec.id (Primrec.option_some.comp Primrec.snd).to₂ (Primrec.const none).to₂

theorem Primrec.argNum : Primrec argNum :=
  Primrec.arg_elim Primrec.id (Primrec.const none).to₂ (Primrec.option_some.comp Primrec.snd).to₂

/-- `Op.build` with list lookups in place of list patterns. -/
def buildS : Op → List Arg → Option Instr
  | .goto, l => if l.length = 1 then (l[0]?.bind argNum).map .goto else none
  | .jump, l => if l.length = 2 then
      (l[0]?.bind argReg).bind fun r => (l[1]?.bind argNum).map (.jump r) else none
  | .goback, l => if l.length = 1 then (l[0]?.bind argReg).map .goback else none
  | .eq, l => if l.length = 3 then
      (l[0]?.bind argReg).bind fun r => l[1]?.bind fun x =>
        (l[2]?.bind argNum).map fun n => .eq r x.toOperand n else none
  | .neq, l => if l.length = 3 then
      (l[0]?.bind argReg).bind fun r => l[1]?.bind fun x =>
        (l[2]?.bind argNum).map fun n => .neq r x.toOperand n else none
  | .right, l => if l.length = 1 then (l[0]?.bind argReg).map .right else none
  | .left, l => if l.length = 2 then
      (l[0]?.bind argReg).bind fun r => l[1]?.map fun x => .left r x.toOperand else none
  | .set, l => if l.length = 2 then
      (l[0]?.bind argReg).bind fun r => l[1]?.map fun x => .set r x.toOperand else none
  | .read, l => if l.length = 1 then (l[0]?.bind argReg).map .read else none

theorem build_eq (o : Op) (l : List Arg) : o.build l = buildS o l := by
  cases o <;> rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;>
    (try cases a) <;> (try cases b) <;> (try cases c) <;>
    rfl

section Build

variable {β : Type*} [Primcodable β]

private theorem hget (i : ℕ) : Primrec fun p : (Op × List Arg) => p.2[i]? :=
  Primrec.list_getElem?.comp Primrec.snd (Primrec.const i)

private theorem hlen (k : ℕ) : PrimrecPred fun p : (Op × List Arg) => p.2.length = k :=
  Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const k)

private theorem hgetβ (i : ℕ) : Primrec fun q : (Op × List Arg) × β => q.1.2[i]? :=
  (hget i).comp Primrec.fst

end Build

theorem buildS_primrec : Primrec fun p : Op × List Arg => buildS p.1 p.2 := by
  refine Primrec.finite_cases (F := fun o p => buildS o p.2) Primrec.fst fun o => ?_
  have reg := fun i => Primrec.option_bind (hget i) (Primrec.argReg.comp Primrec.snd).to₂
  have num := fun i => Primrec.option_bind (hget i) (Primrec.argNum.comp Primrec.snd).to₂
  have numβ := fun {β : Type} [Primcodable β] (i : ℕ) => Primrec.option_bind (hgetβ (β := β) i)
    (Primrec.argNum.comp Primrec.snd).to₂
  cases o
  · exact Primrec.ite (hlen 1) (Primrec.option_map (num 0)
      (Primrec.instr_goto.comp Primrec.snd).to₂) (Primrec.const none)
  · exact Primrec.ite (hlen 2) (Primrec.option_bind (reg 0) (Primrec.option_map (numβ 1)
      (Primrec.instr_jump.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)
      (Primrec.const none)
  · exact Primrec.ite (hlen 1) (Primrec.option_map (reg 0)
      (Primrec.instr_goback.comp Primrec.snd).to₂) (Primrec.const none)
  · have hn : Primrec fun q : ((Op × List Arg) × ℕ) × Arg => q.1.1.2[2]?.bind argNum :=
      ((hget 2).comp (Primrec.fst.comp Primrec.fst)).option_bind
        (Primrec.argNum.comp Primrec.snd).to₂
    have hm : Primrec₂ fun (q : ((Op × List Arg) × ℕ) × Arg) (n : ℕ) =>
        Instr.eq q.1.2 q.2.toOperand n :=
      Primrec.instr_eq.comp (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.arg_toOperand.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))
    exact Primrec.ite (hlen 3) (Primrec.option_bind (reg 0) (Primrec.option_bind
      (hgetβ 1) (Primrec.option_map hn hm).to₂).to₂) (Primrec.const none)
  · have hn : Primrec fun q : ((Op × List Arg) × ℕ) × Arg => q.1.1.2[2]?.bind argNum :=
      ((hget 2).comp (Primrec.fst.comp Primrec.fst)).option_bind
        (Primrec.argNum.comp Primrec.snd).to₂
    have hm : Primrec₂ fun (q : ((Op × List Arg) × ℕ) × Arg) (n : ℕ) =>
        Instr.neq q.1.2 q.2.toOperand n :=
      Primrec.instr_neq.comp (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.arg_toOperand.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))
    exact Primrec.ite (hlen 3) (Primrec.option_bind (reg 0) (Primrec.option_bind
      (hgetβ 1) (Primrec.option_map hn hm).to₂).to₂) (Primrec.const none)
  · exact Primrec.ite (hlen 1) (Primrec.option_map (reg 0)
      (Primrec.instr_right.comp Primrec.snd).to₂) (Primrec.const none)
  · exact Primrec.ite (hlen 2) (Primrec.option_bind (reg 0) (Primrec.option_map (hgetβ 1)
      (Primrec.instr_left.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.arg_toOperand.comp Primrec.snd)).to₂).to₂) (Primrec.const none)
  · exact Primrec.ite (hlen 2) (Primrec.option_bind (reg 0) (Primrec.option_map (hgetβ 1)
      (Primrec.instr_set.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.arg_toOperand.comp Primrec.snd)).to₂).to₂) (Primrec.const none)
  · exact Primrec.ite (hlen 1) (Primrec.option_map (reg 0)
      (Primrec.instr_read.comp Primrec.snd).to₂) (Primrec.const none)

theorem build_primrec : Primrec₂ Op.build :=
  buildS_primrec.of_eq fun p => (build_eq p.1 p.2).symm

/-! ## Reading characters -/

theorem tok_finish_primrec : Primrec Tok.finish :=
  (Primrec.tok_elim (num := fun _ n _ => some (Arg.num n)) Primrec.id (Primrec.const none)
    (Primrec.option_some.comp (Primrec.arg_num.comp (Primrec.fst.comp Primrec.snd))).to₂
    (Primrec.option_some.comp (Primrec.arg_reg.comp Primrec.snd)).to₂).of_eq
    fun t => by cases t <;> rfl

theorem Primrec.code {f : Code → σ} {g : α → Code} (hg : Primrec g) : Primrec fun a => f (g a) :=
  (Primrec.dom_finite f).comp hg

theorem Primrec.op {f : Op → σ} {g : α → Op} (hg : Primrec g) : Primrec fun a => f (g a) :=
  (Primrec.dom_finite f).comp hg

def opcodeS (s : PState) (c : Code) : Option PState :=
  Option.casesOn (motive := fun _ => Option PState) (opOf c) none fun o =>
    Option.casesOn (motive := fun _ => Option PState) o (some ⟨.dump :: s.done, s.nregs, s.mode⟩)
      fun op => some ⟨s.done, s.nregs, .ops op [] .none⟩

theorem opcode_eq (s : PState) (c : Code) : s.opcode c = opcodeS s c := by
  unfold PState.opcode opcodeS
  rcases opOf c with _ | _ | op <;> rfl

theorem opcode_primrec : Primrec₂ PState.opcode := by
  refine Primrec.of_eq (f := fun p : PState × Code => opcodeS p.1 p.2) ?_
    fun p => (opcode_eq p.1 p.2).symm
  unfold opcodeS
  refine Primrec.option_casesOn (Primrec.code Primrec.snd) (Primrec.const none) ?_
  refine Primrec.option_casesOn Primrec.snd ?_ ?_
  · exact Primrec.option_some.comp (Primrec.pstate_mk
      (Primrec.list_cons.comp (Primrec.const _) (Primrec.pstate_done.comp
        (Primrec.fst.comp Primrec.fst)))
      (Primrec.pstate_nregs.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pstate_mode.comp (Primrec.fst.comp Primrec.fst)))
  · exact Primrec.option_some.comp (Primrec.pstate_mk
      (Primrec.pstate_done.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.pstate_nregs.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.mode_ops.comp (Primrec.pair Primrec.snd (Primrec.const ([], .none)))))

def closeS (s : PState) : Option PState :=
  s.mode.elim (some s)
    (fun op args tok => tok.finish.bind fun a => (op.build (args ++ [a])).bind fun i =>
      some ⟨i :: s.done, s.nregs, .idle⟩)
    (fun _ => none)

theorem close_eq (s : PState) : s.close = closeS s := by
  rcases s with ⟨d, n, _ | ⟨op, args, tok⟩ | b⟩ <;> rfl

theorem close_primrec : Primrec PState.close := by
  refine Primrec.of_eq (f := closeS) ?_ fun s => (close_eq s).symm
  unfold closeS
  refine Primrec.mode_elim Primrec.pstate_mode (Primrec.option_some) ?_ (Primrec.const none).to₂
  refine Primrec.option_bind (tok_finish_primrec.comp (Primrec.snd.comp (Primrec.snd.comp
    Primrec.snd))) ?_
  refine Primrec.option_bind (build_primrec.comp
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      Primrec.fst))) (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))) ?_
  exact Primrec.option_some.comp (Primrec.pstate_mk
    (Primrec.list_cons.comp Primrec.snd (Primrec.pstate_done.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
    (Primrec.pstate_nregs.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.const _))

/-- `feed` with eliminators. -/
def feedS (s : PState) (c : Code) : Option PState :=
  s.mode.elim
    (if c.val = 37 then some ⟨.halt :: s.done, s.nregs, .data []⟩ else s.opcode c)
    (fun op args tok =>
      if c.isDigit then
        tok.elim
          (if (op.slots[args.length]?).getD .reg = .reg then none
            else some ⟨s.done, s.nregs, .ops op args (.num (c.val - 48) (c.val - 48 == 0))⟩)
          (fun n z => if z then none
            else if (op.slots[args.length]?).getD .reg = .regOrConst ∧
                127 < 10 * n + (c.val - 48) then none
            else some ⟨s.done, s.nregs, .ops op args (.num (10 * n + (c.val - 48)) false)⟩)
          (fun _ => none)
      else if c.isLetter then
        tok.elim
          (if (op.slots[args.length]?).getD .reg = .label then none
            else if c.val - 97 < s.nregs then
              some ⟨s.done, s.nregs, .ops op args (.reg (c.val - 97))⟩
            else if c.val - 97 = s.nregs then
              some ⟨s.done, s.nregs + 1, .ops op args (.reg (c.val - 97))⟩
            else none)
          (fun _ _ => none) (fun _ => none)
      else if c.val = 44 then
        Option.casesOn (motive := fun _ => Option PState) tok.finish none fun a =>
          if args.length + 1 < op.slots.length then
            some ⟨s.done, s.nregs, .ops op (args ++ [a]) .none⟩
          else none
      else
        (PState.close ⟨s.done, s.nregs, .ops op args tok⟩).bind fun s' =>
          if c.val = 37 then some ⟨.halt :: s'.done, s'.nregs, .data []⟩ else s'.opcode c)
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

private theorem fS : Primrec fun q : FCtx × β => q.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
private theorem fC : Primrec fun q : FCtx × β => q.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
private theorem fO : Primrec fun q : FCtx × β => q.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
private theorem fA : Primrec fun q : FCtx × β => q.1.2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
private theorem fT : Primrec fun q : FCtx × β => q.1.2.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
private theorem fslot : Primrec fun q : FCtx × β => (q.1.2.1.slots[q.1.2.2.1.length]?).getD .reg :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.op (f := Op.slots) fO)
    (Primrec.list_length.comp fA)) (Primrec.const _)
private theorem fsome {f : FCtx × β → List Instr} {g : FCtx × β → ℕ} {o : FCtx × β → Op}
    {a : FCtx × β → List Arg} {t : FCtx × β → Tok} (hf : Primrec f) (hg : Primrec g)
    (ho : Primrec o) (ha : Primrec a) (ht : Primrec t) :
    Primrec fun q => some (PState.mk (f q) (g q) (.ops (o q) (a q) (t q))) :=
  Primrec.option_some.comp (Primrec.pstate_mk hf hg (Primrec.mode_ops.comp
    (Primrec.pair ho (Primrec.pair ha ht))))

end Feed

theorem feed_primrec : Primrec₂ feed := by
  refine Primrec.of_eq (f := fun p : PState × Code => feedS p.1 p.2) ?_
    fun p => (feed_eq p.1 p.2).symm
  unfold feedS
  have c37 : PrimrecPred fun p : PState × Code => p.2.val = 37 :=
    Primrec.eq.comp (Primrec.code (f := fun c : Code => c.val) Primrec.snd) (Primrec.const 37)
  refine Primrec.mode_elim (Primrec.pstate_mode.comp Primrec.fst) ?_ ?_ (Primrec.const none).to₂
  · exact Primrec.ite c37 (Primrec.option_some.comp (Primrec.pstate_mk
      (Primrec.list_cons.comp (Primrec.const _) (Primrec.pstate_done.comp Primrec.fst))
      (Primrec.pstate_nregs.comp Primrec.fst) (Primrec.const _))) opcode_primrec
  -- the `ops` branch, in the context `q : FCtx`
  have qS : Primrec fun q : FCtx => q.1.1 := Primrec.fst.comp Primrec.fst
  have qC : Primrec fun q : FCtx => q.1.2 := Primrec.snd.comp Primrec.fst
  have qO : Primrec fun q : FCtx => q.2.1 := Primrec.fst.comp Primrec.snd
  have qA : Primrec fun q : FCtx => q.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have qT : Primrec fun q : FCtx => q.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have qslot : Primrec fun q : FCtx => (q.2.1.slots[q.2.2.1.length]?).getD .reg :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.op (f := Op.slots) qO)
      (Primrec.list_length.comp qA)) (Primrec.const _)
  refine Primrec.ite (Primrec.eq.comp (Primrec.code (f := Code.isDigit) qC) (Primrec.const true)) ?_ ?_
  · refine Primrec.tok_elim qT ?_ ?_ (Primrec.const none).to₂
    · exact Primrec.ite (Primrec.eq.comp qslot (Primrec.const _)) (Primrec.const none)
        (Primrec.option_some.comp (Primrec.pstate_mk (Primrec.pstate_done.comp qS)
          (Primrec.pstate_nregs.comp qS) (Primrec.mode_ops.comp (Primrec.pair qO
            (Primrec.pair qA (Primrec.code (f := fun c : Code => Tok.num (c.val - 48) (c.val - 48 == 0)) qC))))))
    · refine Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true))
        (Primrec.const none) (Primrec.ite (PrimrecPred.and
          (Primrec.eq.comp fslot (Primrec.const _))
          (Primrec.nat_lt.comp (Primrec.const 127) (Primrec.nat_add.comp
            (Primrec.nat_mul.comp (Primrec.const 10) (Primrec.fst.comp Primrec.snd))
            (Primrec.code (f := fun c : Code => c.val - 48) fC)))) (Primrec.const none) ?_)
      exact fsome (Primrec.pstate_done.comp fS) (Primrec.pstate_nregs.comp fS) fO fA
        (Primrec.tok_num.comp (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.const 10) (Primrec.fst.comp Primrec.snd))
          (Primrec.code (f := fun c : Code => c.val - 48) fC)) (Primrec.const false))
  refine Primrec.ite (Primrec.eq.comp (Primrec.code (f := Code.isLetter) qC) (Primrec.const true)) ?_ ?_
  · refine Primrec.tok_elim qT ?_ (Primrec.const none).to₂ (Primrec.const none).to₂
    refine Primrec.ite (Primrec.eq.comp qslot (Primrec.const _)) (Primrec.const none) ?_
    refine Primrec.ite (Primrec.nat_lt.comp (Primrec.code (f := fun c : Code => c.val - 97) qC)
      (Primrec.pstate_nregs.comp qS)) ?_ ?_
    · exact Primrec.option_some.comp (Primrec.pstate_mk (Primrec.pstate_done.comp qS)
        (Primrec.pstate_nregs.comp qS) (Primrec.mode_ops.comp (Primrec.pair qO
          (Primrec.pair qA (Primrec.tok_reg.comp (Primrec.code (f := fun c : Code => c.val - 97) qC))))))
    · exact Primrec.ite (Primrec.eq.comp (Primrec.code (f := fun c : Code => c.val - 97) qC) (Primrec.pstate_nregs.comp qS))
        (Primrec.option_some.comp (Primrec.pstate_mk (Primrec.pstate_done.comp qS)
          (Primrec.succ.comp (Primrec.pstate_nregs.comp qS)) (Primrec.mode_ops.comp
            (Primrec.pair qO (Primrec.pair qA (Primrec.tok_reg.comp (Primrec.code (f := fun c : Code => c.val - 97) qC)))))))
        (Primrec.const none)
  refine Primrec.ite (Primrec.eq.comp (Primrec.code (f := fun c : Code => c.val) qC) (Primrec.const 44)) ?_ ?_
  · refine Primrec.option_casesOn (tok_finish_primrec.comp qT) (Primrec.const none) ?_
    exact Primrec.ite (Primrec.nat_lt.comp (Primrec.succ.comp (Primrec.list_length.comp fA))
        (Primrec.list_length.comp (Primrec.op (f := Op.slots) fO)))
      (fsome (Primrec.pstate_done.comp fS) (Primrec.pstate_nregs.comp fS) fO
        (Primrec.list_append.comp fA (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
        (Primrec.const _))
      (Primrec.const none)
  · refine Primrec.option_bind (close_primrec.comp (Primrec.pstate_mk
      (Primrec.pstate_done.comp qS) (Primrec.pstate_nregs.comp qS)
      (Primrec.mode_ops.comp (Primrec.pair qO (Primrec.pair qA qT))))) ?_
    exact Primrec.ite (Primrec.eq.comp (Primrec.code (f := fun c : Code => c.val) (Primrec.snd.comp (Primrec.fst.comp
        Primrec.fst))) (Primrec.const 37))
      (Primrec.option_some.comp (Primrec.pstate_mk
        (Primrec.list_cons.comp (Primrec.const _) (Primrec.pstate_done.comp Primrec.snd))
        (Primrec.pstate_nregs.comp Primrec.snd) (Primrec.const _)))
      (opcode_primrec.comp Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))

/-! ## Reading bits -/

theorem pow_primrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem viable_primrec : Primrec₂ viable := by
  have h : Primrec₂ fun (p : ℕ × ℕ) (c : Code) => c.val / 2 ^ (7 - p.1) == p.2 :=
    Primrec.beq.comp (Primrec.nat_div.comp (Primrec.code (f := fun c : Code => c.val)
      Primrec.snd) (pow_primrec.comp (Primrec.const 2) (Primrec.nat_sub.comp (Primrec.const 7)
        (Primrec.fst.comp Primrec.fst)))) (Primrec.snd.comp Primrec.fst)
  exact (Primrec.list_any (Primrec.const alphabet) h).of_eq fun p => by
    simp [viable, Nat.shiftRight_eq_div_pow]

theorem encode_code (c : Code) : Encodable.encode c = c.val := rfl

theorem decode₂_code {n : ℕ} (h : n < 128) : Encodable.decode₂ Code n = some ⟨n, h⟩ :=
  Encodable.mem_decode₂.2 rfl

theorem decode₂_code_none {n : ℕ} (h : ¬ n < 128) : Encodable.decode₂ Code n = none := by
  rcases hc : Encodable.decode₂ Code n with _ | c
  · rfl
  · have := Encodable.mem_decode₂.1 hc
    rw [encode_code] at this
    exact absurd (this ▸ c.isLt) h

/-- `feedBit` in program mode. -/
def feedBitProg (s : BState) (b : Bool) : Option BState :=
  if s.n + 1 < 7 then
    (if viable (s.n + 1) (2 * s.acc + b.toNat) then some ⟨s.ps, s.n + 1, 2 * s.acc + b.toNat⟩
      else none)
  else (Encodable.decode₂ Code (2 * s.acc + b.toNat)).bind fun c => (feed s.ps c).map (⟨·, 0, 0⟩)

def feedBitS (s : BState) (b : Bool) : Option BState :=
  s.ps.mode.elim (feedBitProg s b) (fun _ _ _ => feedBitProg s b)
    (fun bits => some ⟨⟨s.ps.done, s.ps.nregs, .data (bits ++ [b])⟩, s.n, s.acc⟩)

theorem feedBit_eq (s : BState) (b : Bool) : s.feedBit b = feedBitS s b := by
  have hprog : (let acc := 2 * s.acc + b.toNat
      if s.n + 1 < 7 then if viable (s.n + 1) acc then some ⟨s.ps, s.n + 1, acc⟩ else none
      else if h : acc < 128 then (feed s.ps ⟨acc, h⟩).map (⟨·, 0, 0⟩) else none) =
      feedBitProg s b := by
    simp only [feedBitProg]
    by_cases h1 : s.n + 1 < 7
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      by_cases h3 : 2 * s.acc + b.toNat < 128
      · simp only [h3, ↓reduceDIte]; rw [decode₂_code h3]; rfl
      · simp only [h3, ↓reduceDIte]; rw [decode₂_code_none h3]; rfl
  rcases s with ⟨⟨d, n, _ | ⟨op, args, tok⟩ | bits⟩, k, acc⟩
  · exact hprog
  · exact hprog
  · rfl

theorem feedBitProg_primrec : Primrec₂ feedBitProg := by
  unfold feedBitProg
  have hacc : Primrec fun p : BState × Bool => 2 * p.1.acc + p.2.toNat :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.bstate_acc.comp Primrec.fst)) ((Primrec.dom_bool Bool.toNat).comp Primrec.snd)
  have hn : Primrec fun p : BState × Bool => p.1.n + 1 :=
    Primrec.succ.comp (Primrec.bstate_n.comp Primrec.fst)
  refine Primrec.ite (Primrec.nat_lt.comp hn (Primrec.const 7)) ?_ ?_
  · exact Primrec.ite (Primrec.eq.comp (viable_primrec.comp hn hacc) (Primrec.const true))
      (Primrec.option_some.comp (Primrec.bstate_mk (Primrec.bstate_ps.comp Primrec.fst) hn hacc))
      (Primrec.const none)
  · refine Primrec.option_bind (Primrec.decode₂.comp hacc) ?_
    exact Primrec.option_map (feed_primrec.comp (Primrec.bstate_ps.comp (Primrec.fst.comp
      Primrec.fst)) Primrec.snd) (Primrec.bstate_mk Primrec.snd (Primrec.const 0)
        (Primrec.const 0)).to₂

theorem feedBit_primrec : Primrec₂ BState.feedBit := by
  refine Primrec.of_eq (f := fun p : BState × Bool => feedBitS p.1 p.2) ?_
    fun p => (feedBit_eq p.1 p.2).symm
  unfold feedBitS
  refine Primrec.mode_elim (Primrec.pstate_mode.comp (Primrec.bstate_ps.comp Primrec.fst))
    feedBitProg_primrec (feedBitProg_primrec.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)).to₂ ?_
  have hs : Primrec fun q : (BState × Bool) × List Bool => q.1.1 := Primrec.fst.comp Primrec.fst
  exact Primrec.option_some.comp (Primrec.bstate_mk (Primrec.pstate_mk
    (Primrec.pstate_done.comp (Primrec.bstate_ps.comp hs))
    (Primrec.pstate_nregs.comp (Primrec.bstate_ps.comp hs))
    (Primrec.mode_data.comp (Primrec.list_append.comp Primrec.snd (Primrec.list_cons.comp
      (Primrec.snd.comp Primrec.fst) (Primrec.const [])))))
    (Primrec.bstate_n.comp hs) (Primrec.bstate_acc.comp hs))

theorem foldlM_option {β γ : Type*} (f : β → γ → Option β) :
    ∀ (l : List γ) (o : Option β),
      l.foldl (fun o b => o.bind fun s => f s b) o = o.bind fun s => l.foldlM f s := by
  intro l
  induction l with
  | nil => intro o; cases o <;> rfl
  | cons b l ih =>
    intro o
    cases o with
    | none => simp only [List.foldl_cons, Option.bind_none]; rw [ih]; rfl
    | some s =>
      simp only [List.foldl_cons, Option.bind_some, List.foldlM_cons]
      rw [ih]; rfl

theorem parse_primrec : Primrec parse := by
  refine (Primrec.list_foldl Primrec.id (Primrec.const (some BState.init))
    (Primrec.option_bind (Primrec.fst.comp Primrec.snd)
      (feedBit_primrec.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp
        Primrec.fst))).to₂).to₂).of_eq fun w => ?_
  rw [foldlM_option]; rfl

/-! ## Building the program -/

theorem isSet_primrec : Primrec isSet :=
  (Primrec.instr_elim (goto := fun _ _ => false) (jump := fun _ _ _ => false)
    (goback := fun _ _ => false) (eq := fun _ _ _ _ => false) (neq := fun _ _ _ _ => false)
    (right := fun _ _ => false) (left := fun _ _ _ => false) (set := fun _ _ _ => true)
    (read := fun _ _ => false) (dump := fun _ => false) (halt := fun _ => false) Primrec.id
    (Primrec.const _).to₂ (Primrec.const _).to₂ (Primrec.const _).to₂ (Primrec.const _).to₂
    (Primrec.const _).to₂ (Primrec.const _).to₂ (Primrec.const _).to₂ (Primrec.const _).to₂
    (Primrec.const _).to₂ (Primrec.const _) (Primrec.const _)).of_eq fun i => by cases i <;> rfl

theorem labelsOk_primrec : Primrec₂ Instr.labelsOk := by
  refine (Primrec.instr_elim (goto := fun (p : ℕ × Instr) l => decide (l < p.1))
    (jump := fun p _ l => decide (l < p.1)) (goback := fun _ _ => true)
    (eq := fun p _ _ l => decide (l < p.1)) (neq := fun p _ _ l => decide (l < p.1))
    (right := fun _ _ => true) (left := fun _ _ _ => true) (set := fun _ _ _ => true)
    (read := fun _ _ => true) (dump := fun _ => true) (halt := fun _ => true) Primrec.snd
    ?_ ?_ (Primrec.const _).to₂ ?_ ?_ (Primrec.const _).to₂ (Primrec.const _).to₂
    (Primrec.const _).to₂ (Primrec.const _).to₂ (Primrec.const _) (Primrec.const _)).of_eq
    fun (p : ℕ × Instr) => by rcases p with ⟨n, i⟩; cases i <;> rfl
  · exact (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).decide
  · exact (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)).decide
  · exact (Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.fst)).decide
  · exact (Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.fst)).decide

/-- One step of `applyStatic`. -/
def staticStep (regs : Array ℕ) (i : Instr) : Array ℕ :=
  i.elim (fun _ => regs) (fun _ _ => regs) (fun _ => regs) (fun _ _ _ => regs)
    (fun _ _ _ => regs) (fun _ => regs) (fun _ _ => regs)
    (fun r x => regs.setIfInBounds r (x.eval regs)) (fun _ => regs) regs regs

theorem applyStatic_eq : ∀ (is : List Instr) (regs : Array ℕ),
    applyStatic regs is = is.foldl staticStep regs := by
  intro is
  induction is with
  | nil => intro regs; rfl
  | cons i is ih =>
    intro regs
    cases i <;> simp only [applyStatic, List.foldl_cons, ih] <;> rfl

theorem staticStep_primrec : Primrec₂ staticStep := by
  unfold staticStep
  refine Primrec.instr_elim Primrec.snd (Primrec.fst.comp Primrec.fst).to₂
    (Primrec.fst.comp Primrec.fst).to₂ (Primrec.fst.comp Primrec.fst).to₂
    (Primrec.fst.comp Primrec.fst).to₂ (Primrec.fst.comp Primrec.fst).to₂
    (Primrec.fst.comp Primrec.fst).to₂ (Primrec.fst.comp Primrec.fst).to₂ ?_
    (Primrec.fst.comp Primrec.fst).to₂ Primrec.fst Primrec.fst
  exact Primrec.array_setIfInBounds.comp (Primrec.fst.comp Primrec.fst) (Primrec.pair
    (Primrec.fst.comp Primrec.snd) (Primrec.operand_eval.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd)))

theorem buildProgram_primrec : Primrec₂ buildProgram := by
  unfold buildProgram
  have hrev : Primrec fun p : List Instr × ℕ => p.1.reverse := Primrec.list_reverse.comp Primrec.fst
  have hbody := (Primrec.list_dropWhile isSet_primrec).comp hrev
  refine Primrec.ite (Primrec.eq.comp (Primrec.list_all hbody
    (labelsOk_primrec.comp (Primrec.list_length.comp (hbody.comp Primrec.fst))
      Primrec.snd).to₂) (Primrec.const true)) ?_ (Primrec.const none)
  refine Primrec.option_some.comp (Primrec.program_mk ?_ (Primrec.list_toArray.comp hbody))
  refine (Primrec.list_foldl ((Primrec.list_takeWhile isSet_primrec).comp hrev)
    (Primrec.list_toArray.comp (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
      (Primrec.const 0).to₂)) (staticStep_primrec.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun p => ?_
  rw [applyStatic_eq]
  congr 1
  apply Array.toList_inj.1
  simp [List.map_const']

theorem decode_primrec : Primrec decode := by
  refine Primrec.option_bind parse_primrec ?_
  refine Primrec₂.of_eq (f := fun (_ : Word) (s : BState) => s.ps.mode.elim none (fun _ _ _ => none)
    fun bits => (buildProgram s.ps.done s.ps.nregs).map (·, bits)) ?_ fun w s => ?_
  · refine Primrec.mode_elim (Primrec.pstate_mode.comp (Primrec.bstate_ps.comp Primrec.snd))
      (Primrec.const none) (Primrec.const none).to₂ ?_
    exact Primrec.option_map (buildProgram_primrec.comp
      (Primrec.pstate_done.comp (Primrec.bstate_ps.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.pstate_nregs.comp (Primrec.bstate_ps.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
  · rcases s with ⟨⟨d, n, _ | _ | bits⟩, k, acc⟩ <;> rfl

end Chaitin
