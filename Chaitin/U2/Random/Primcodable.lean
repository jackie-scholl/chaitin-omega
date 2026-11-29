import Chaitin.Computability.Primrec
import Chaitin.U2.Machine

/-!
# `Primcodable` structure on the types of U2

As for `U` (`Chaitin.Random.Primcodable`): each type gets its `Primcodable` instance from an
equivalence with sums and products of `ℕ`, lists and finite types, and each type with data gets
a non-dependent eliminator `T.elim` with a lemma `Primrec.T_elim`. The lemmas live in
`Chaitin.U2.Primrec`, so that inside `Chaitin.U2` the name `Primrec.config_get` means the one
for U2's configurations.
-/

namespace Chaitin.U2

open Chaitin

variable {α σ : Type*} [Primcodable α] [Primcodable σ]

/-! ## Operands -/

def argEquiv : Arg ≃ ℕ ⊕ ℕ where
  toFun | .reg r => .inl r | .const k => .inr k
  invFun | .inl r => .reg r | .inr k => .const k
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Primcodable Arg := Primcodable.ofEquiv _ argEquiv

def Arg.elim {τ : Sort*} (f g : ℕ → τ) : Arg → τ
  | .reg r => f r
  | .const k => g k

theorem Primrec.arg_elim {x : α → Arg} {f g : α → ℕ → σ} (hx : Primrec x)
    (hf : Primrec₂ f) (hg : Primrec₂ g) : Primrec fun a => (x a).elim (f a) (g a) :=
  ((sum_elim₂ hf hg).comp _root_.Primrec.id ((_root_.Primrec.of_equiv (e := argEquiv)).comp hx)).of_eq
    fun a => by cases x a <;> rfl

theorem Primrec.arg_reg : _root_.Primrec Arg.reg :=
  (_root_.Primrec.of_equiv_symm (e := argEquiv)).comp _root_.Primrec.sumInl

theorem Primrec.arg_const : _root_.Primrec Arg.const :=
  (_root_.Primrec.of_equiv_symm (e := argEquiv)).comp _root_.Primrec.sumInr

/-! ## Instructions -/

abbrev InstrS := (ℕ × Arg × ℕ) ⊕ (ℕ × Arg) ⊕ (ℕ × Arg) ⊕ ℕ ⊕ Unit

def instrEquiv : Instr ≃ InstrS where
  toFun
    | .eq r x t => .inl (r, x, t)
    | .set r x => .inr (.inl (r, x))
    | .add r x => .inr (.inr (.inl (r, x)))
    | .read r => .inr (.inr (.inr (.inl r)))
    | .halt => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl (r, x, t) => .eq r x t
    | .inr (.inl (r, x)) => .set r x
    | .inr (.inr (.inl (r, x))) => .add r x
    | .inr (.inr (.inr (.inl r))) => .read r
    | .inr (.inr (.inr (.inr _))) => .halt
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ | _ <;> rfl

instance : Primcodable Instr := Primcodable.ofEquiv _ instrEquiv

/-- A non-dependent eliminator for `Instr`. -/
def Instr.elim {τ : Sort*} (eq : ℕ → Arg → ℕ → τ) (set add : ℕ → Arg → τ) (read : ℕ → τ)
    (halt : τ) : Instr → τ
  | .eq r x t => eq r x t
  | .set r x => set r x
  | .add r x => add r x
  | .read r => read r
  | .halt => halt

theorem Primrec.instr_elim {i : α → Instr} {eq : α → ℕ → Arg → ℕ → σ}
    {set add : α → ℕ → Arg → σ} {read : α → ℕ → σ} {halt : α → σ} (hi : _root_.Primrec i)
    (heq : Primrec₂ fun a (p : ℕ × Arg × ℕ) => eq a p.1 p.2.1 p.2.2)
    (hset : Primrec₂ fun a (p : ℕ × Arg) => set a p.1 p.2)
    (hadd : Primrec₂ fun a (p : ℕ × Arg) => add a p.1 p.2)
    (hread : Primrec₂ read) (hhalt : _root_.Primrec halt) :
    _root_.Primrec fun a => (i a).elim (eq a) (set a) (add a) (read a) (halt a) := by
  have hu : Primrec₂ fun a (_ : Unit) => halt a := (hhalt.comp _root_.Primrec.fst).to₂
  have h := sum_elim₂ heq <| sum_elim₂ hset <| sum_elim₂ hadd <| sum_elim₂ hread hu
  refine (h.comp _root_.Primrec.id ((_root_.Primrec.of_equiv (e := instrEquiv)).comp hi)).of_eq
    fun a => ?_
  cases i a <;> rfl

theorem Primrec.instr_ofS : _root_.Primrec instrEquiv.symm := _root_.Primrec.of_equiv_symm

theorem Primrec.instr_eq :
    _root_.Primrec fun p : ℕ × Arg × ℕ => Instr.eq p.1 p.2.1 p.2.2 :=
  (Primrec.instr_ofS.comp _root_.Primrec.sumInl).of_eq fun _ => rfl

theorem Primrec.instr_set : Primrec₂ Instr.set :=
  (Primrec.instr_ofS.comp (_root_.Primrec.sumInr.comp _root_.Primrec.sumInl)).of_eq fun _ => rfl

theorem Primrec.instr_add : Primrec₂ Instr.add :=
  (Primrec.instr_ofS.comp (_root_.Primrec.sumInr.comp (_root_.Primrec.sumInr.comp
    _root_.Primrec.sumInl))).of_eq fun _ => rfl

theorem Primrec.instr_read : _root_.Primrec Instr.read :=
  (Primrec.instr_ofS.comp (_root_.Primrec.sumInr.comp (_root_.Primrec.sumInr.comp
    (_root_.Primrec.sumInr.comp _root_.Primrec.sumInl)))).of_eq fun _ => rfl

/-! ## Programs, configurations and results -/

def programEquiv : Program ≃ Array Instr × ℕ :=
  ⟨fun P => (P.body, P.nregs), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Primcodable Program := Primcodable.ofEquiv _ programEquiv

theorem Primrec.program_body : _root_.Primrec Program.body :=
  _root_.Primrec.fst.comp (_root_.Primrec.of_equiv (e := programEquiv))

theorem Primrec.program_nregs : _root_.Primrec Program.nregs :=
  _root_.Primrec.snd.comp (_root_.Primrec.of_equiv (e := programEquiv))

theorem Primrec.program_mk {f : α → Array Instr} {g : α → ℕ} (hf : _root_.Primrec f)
    (hg : _root_.Primrec g) : _root_.Primrec fun a => Program.mk (f a) (g a) :=
  (_root_.Primrec.of_equiv_symm (e := programEquiv)).comp (_root_.Primrec.pair hf hg)

def configEquiv : Config ≃ ℕ × Array ℕ × List Bool :=
  ⟨fun c => (c.pc, c.regs, c.input), fun p => ⟨p.1, p.2.1, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Primcodable Config := Primcodable.ofEquiv _ configEquiv

theorem Primrec.config_pc : _root_.Primrec Config.pc :=
  _root_.Primrec.fst.comp (_root_.Primrec.of_equiv (e := configEquiv))

theorem Primrec.config_regs : _root_.Primrec Config.regs :=
  _root_.Primrec.fst.comp (_root_.Primrec.snd.comp (_root_.Primrec.of_equiv (e := configEquiv)))

theorem Primrec.config_input : _root_.Primrec Config.input :=
  _root_.Primrec.snd.comp (_root_.Primrec.snd.comp (_root_.Primrec.of_equiv (e := configEquiv)))

theorem Primrec.config_mk {f : α → ℕ} {g : α → Array ℕ} {h : α → List Bool}
    (hf : _root_.Primrec f) (hg : _root_.Primrec g) (hh : _root_.Primrec h) :
    _root_.Primrec fun a => Config.mk (f a) (g a) (h a) :=
  (_root_.Primrec.of_equiv_symm (e := configEquiv)).comp
    (_root_.Primrec.pair hf (_root_.Primrec.pair hg hh))

def resultEquiv : Result ≃ Config ⊕ Bool ⊕ Unit where
  toFun
    | .next c => .inl c
    | .halt => .inr (.inl true)
    | .fatal => .inr (.inl false)
    | .eof => .inr (.inr ())
  invFun
    | .inl c => .next c
    | .inr (.inl b) => if b then .halt else .fatal
    | .inr (.inr _) => .eof
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with c | b | u <;> [rfl; cases b <;> rfl; rfl]

instance : Primcodable Result := Primcodable.ofEquiv _ resultEquiv

def Result.elim {τ : Sort*} (next : Config → τ) (halt fatal eof : τ) : Result → τ
  | .next c => next c
  | .halt => halt
  | .fatal => fatal
  | .eof => eof

theorem Primrec.result_elim {r : α → Result} {next : α → Config → σ} {halt fatal eof : α → σ}
    (hr : _root_.Primrec r) (hnext : Primrec₂ next) (hhalt : _root_.Primrec halt)
    (hfatal : _root_.Primrec fatal) (heof : _root_.Primrec eof) :
    _root_.Primrec fun a => (r a).elim (next a) (halt a) (fatal a) (eof a) := by
  have hb : Primrec₂ fun a (b : Bool) => bif b then halt a else fatal a :=
    _root_.Primrec.cond _root_.Primrec.snd (hhalt.comp _root_.Primrec.fst)
      (hfatal.comp _root_.Primrec.fst)
  have he : Primrec₂ fun a (_ : Unit) => eof a := (heof.comp _root_.Primrec.fst).to₂
  have h := sum_elim₂ hnext (sum_elim₂ hb he)
  refine (h.comp _root_.Primrec.id ((_root_.Primrec.of_equiv (e := resultEquiv)).comp hr)).of_eq
    fun a => ?_
  cases r a <;> rfl

theorem Primrec.result_next : _root_.Primrec Result.next :=
  (_root_.Primrec.of_equiv_symm (e := resultEquiv)).comp _root_.Primrec.sumInl

/-! ## The parser's types -/

def opList : List Op := [.eq, .set, .add, .read]

def opEquiv : Op ≃ Fin 4 where
  toFun o := ⟨opList.idxOf o, by cases o <;> decide⟩
  invFun i := opList.getD i.val .eq
  left_inv o := by cases o <;> rfl
  right_inv i := by revert i; decide

instance : Primcodable Op := Primcodable.ofEquiv _ opEquiv
instance : Fintype Op := Fintype.ofEquiv (Fin 4) opEquiv.symm
instance : Inhabited Op := ⟨.eq⟩

def tokEquiv : Tok ≃ Unit ⊕ ℕ ⊕ (ℕ × Bool) where
  toFun | .none => .inl () | .name v => .inr (.inl v) | .num n z => .inr (.inr (n, z))
  invFun | .inl _ => .none | .inr (.inl v) => .name v | .inr (.inr (n, z)) => .num n z
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

instance : Primcodable Tok := Primcodable.ofEquiv _ tokEquiv

def Tok.elim {τ : Sort*} (none : τ) (name : ℕ → τ) (num : ℕ → Bool → τ) : Tok → τ
  | .none => none
  | .name v => name v
  | .num n z => num n z

theorem Primrec.tok_elim {t : α → Tok} {none : α → σ} {name : α → ℕ → σ}
    {num : α → ℕ → Bool → σ} (ht : _root_.Primrec t) (hnone : _root_.Primrec none)
    (hname : Primrec₂ name) (hnum : Primrec₂ fun a (p : ℕ × Bool) => num a p.1 p.2) :
    _root_.Primrec fun a => (t a).elim (none a) (name a) (num a) := by
  have hu : Primrec₂ fun a (_ : Unit) => none a := (hnone.comp _root_.Primrec.fst).to₂
  refine ((sum_elim₂ hu (sum_elim₂ hname hnum)).comp _root_.Primrec.id
    ((_root_.Primrec.of_equiv (e := tokEquiv)).comp ht)).of_eq fun a => ?_
  cases t a <;> rfl

theorem Primrec.tok_name : _root_.Primrec Tok.name :=
  ((_root_.Primrec.of_equiv_symm (e := tokEquiv)).comp
    (_root_.Primrec.sumInr.comp _root_.Primrec.sumInl)).of_eq fun _ => rfl

theorem Primrec.tok_num : Primrec₂ Tok.num :=
  ((_root_.Primrec.of_equiv_symm (e := tokEquiv)).comp
    (_root_.Primrec.sumInr.comp _root_.Primrec.sumInr)).of_eq fun _ => rfl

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

theorem Primrec.mode_elim {m : α → Mode} {idle : α → σ}
    {ops : α → Op → List Arg → Tok → σ} {data : α → List Bool → σ} (hm : _root_.Primrec m)
    (hidle : _root_.Primrec idle)
    (hops : Primrec₂ fun a (p : Op × List Arg × Tok) => ops a p.1 p.2.1 p.2.2)
    (hdata : Primrec₂ data) :
    _root_.Primrec fun a => (m a).elim (idle a) (ops a) (data a) := by
  have hu : Primrec₂ fun a (_ : Unit) => idle a := (hidle.comp _root_.Primrec.fst).to₂
  refine ((sum_elim₂ hu (sum_elim₂ hops hdata)).comp _root_.Primrec.id
    ((_root_.Primrec.of_equiv (e := modeEquiv)).comp hm)).of_eq fun a => ?_
  cases m a <;> rfl

theorem Primrec.mode_ops :
    _root_.Primrec fun p : Op × List Arg × Tok => Mode.ops p.1 p.2.1 p.2.2 :=
  ((_root_.Primrec.of_equiv_symm (e := modeEquiv)).comp
    (_root_.Primrec.sumInr.comp _root_.Primrec.sumInl)).of_eq fun _ => rfl

theorem Primrec.mode_data : _root_.Primrec Mode.data :=
  (_root_.Primrec.of_equiv_symm (e := modeEquiv)).comp
    (_root_.Primrec.sumInr.comp _root_.Primrec.sumInr)

def pstateEquiv : PState ≃ List Instr × ℕ × Mode :=
  ⟨fun s => (s.done, s.nregs, s.mode), fun p => ⟨p.1, p.2.1, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Primcodable PState := Primcodable.ofEquiv _ pstateEquiv

theorem Primrec.pstate_done : _root_.Primrec PState.done :=
  _root_.Primrec.fst.comp (_root_.Primrec.of_equiv (e := pstateEquiv))

theorem Primrec.pstate_nregs : _root_.Primrec PState.nregs :=
  _root_.Primrec.fst.comp (_root_.Primrec.snd.comp (_root_.Primrec.of_equiv (e := pstateEquiv)))

theorem Primrec.pstate_mode : _root_.Primrec PState.mode :=
  _root_.Primrec.snd.comp (_root_.Primrec.snd.comp (_root_.Primrec.of_equiv (e := pstateEquiv)))

theorem Primrec.pstate_mk {f : α → List Instr} {g : α → ℕ} {h : α → Mode}
    (hf : _root_.Primrec f) (hg : _root_.Primrec g) (hh : _root_.Primrec h) :
    _root_.Primrec fun a => PState.mk (f a) (g a) (h a) :=
  (_root_.Primrec.of_equiv_symm (e := pstateEquiv)).comp
    (_root_.Primrec.pair hf (_root_.Primrec.pair hg hh))

def bstateEquiv : BState ≃ PState × ℕ × ℕ :=
  ⟨fun s => (s.ps, s.n, s.acc), fun p => ⟨p.1, p.2.1, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Primcodable BState := Primcodable.ofEquiv _ bstateEquiv

theorem Primrec.bstate_ps : _root_.Primrec BState.ps :=
  _root_.Primrec.fst.comp (_root_.Primrec.of_equiv (e := bstateEquiv))

theorem Primrec.bstate_n : _root_.Primrec BState.n :=
  _root_.Primrec.fst.comp (_root_.Primrec.snd.comp (_root_.Primrec.of_equiv (e := bstateEquiv)))

theorem Primrec.bstate_acc : _root_.Primrec BState.acc :=
  _root_.Primrec.snd.comp (_root_.Primrec.snd.comp (_root_.Primrec.of_equiv (e := bstateEquiv)))

theorem Primrec.bstate_mk {f : α → PState} {g h : α → ℕ} (hf : _root_.Primrec f)
    (hg : _root_.Primrec g) (hh : _root_.Primrec h) :
    _root_.Primrec fun a => BState.mk (f a) (g a) (h a) :=
  (_root_.Primrec.of_equiv_symm (e := bstateEquiv)).comp
    (_root_.Primrec.pair hf (_root_.Primrec.pair hg hh))

end Chaitin.U2
