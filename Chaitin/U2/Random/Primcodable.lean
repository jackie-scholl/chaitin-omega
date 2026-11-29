import Chaitin.Computability.Primrec
import Chaitin.U2.Machine

/-!
# `Primcodable` structure on the types of U2

Each type gets its `Primcodable` instance from an equivalence with sums and products of `ℕ`,
lists and finite types. Each type with data gets a non-dependent eliminator `T.elim`, with a
lemma `t_elim_primrec`, and lemmas for its constructors and fields (`config_regs_primrec`,
`pstate_mk_primrec`, …).
-/

namespace Chaitin.U2

open Chaitin

variable {α σ : Type*} [Primcodable α] [Primcodable σ]

/-- An eliminator of a type encoded through `e`: `G` is `F` after `e`. -/
theorem elim_primrec {T S : Type*} [Primcodable S] (e : T ≃ S) {t : α → T}
    (ht : letI := Primcodable.ofEquiv S e; Primrec t) {F : α → S → σ} (hF : Primrec₂ F)
    {G : α → T → σ} (hG : ∀ a x, G a x = F a (e x)) : Primrec fun a => G a (t a) :=
  letI := Primcodable.ofEquiv S e
  (hF.comp Primrec.id ((Primrec.of_equiv (e := e)).comp ht)).of_eq fun a => (hG a (t a)).symm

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

theorem arg_elim_primrec {x : α → Arg} {f g : α → ℕ → σ} (hx : Primrec x)
    (hf : Primrec₂ f) (hg : Primrec₂ g) : Primrec fun a => (x a).elim (f a) (g a) :=
  elim_primrec argEquiv hx (sum_elim₂ hf hg) fun _ x => by cases x <;> rfl

theorem arg_reg_primrec : Primrec Arg.reg :=
  (Primrec.of_equiv_symm (e := argEquiv)).comp Primrec.sumInl

theorem arg_const_primrec : Primrec Arg.const :=
  (Primrec.of_equiv_symm (e := argEquiv)).comp Primrec.sumInr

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

theorem instr_elim_primrec {i : α → Instr} {eq : α → ℕ → Arg → ℕ → σ}
    {set add : α → ℕ → Arg → σ} {read : α → ℕ → σ} {halt : α → σ} (hi : Primrec i)
    (heq : Primrec₂ fun a (p : ℕ × Arg × ℕ) => eq a p.1 p.2.1 p.2.2)
    (hset : Primrec₂ fun a (p : ℕ × Arg) => set a p.1 p.2)
    (hadd : Primrec₂ fun a (p : ℕ × Arg) => add a p.1 p.2)
    (hread : Primrec₂ read) (hhalt : Primrec halt) :
    Primrec fun a => (i a).elim (eq a) (set a) (add a) (read a) (halt a) := by
  have hu : Primrec₂ fun a (_ : Unit) => halt a := (hhalt.comp Primrec.fst).to₂
  exact elim_primrec instrEquiv hi
    (sum_elim₂ heq <| sum_elim₂ hset <| sum_elim₂ hadd <| sum_elim₂ hread hu)
    fun _ x => by cases x <;> rfl

theorem instr_ofS_primrec : Primrec instrEquiv.symm := Primrec.of_equiv_symm

theorem instr_eq_primrec :
    Primrec fun p : ℕ × Arg × ℕ => Instr.eq p.1 p.2.1 p.2.2 :=
  (instr_ofS_primrec.comp Primrec.sumInl).of_eq fun _ => rfl

theorem instr_set_primrec : Primrec₂ Instr.set :=
  (instr_ofS_primrec.comp (Primrec.sumInr.comp Primrec.sumInl)).of_eq fun _ => rfl

theorem instr_add_primrec : Primrec₂ Instr.add :=
  (instr_ofS_primrec.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
    Primrec.sumInl))).of_eq fun _ => rfl

theorem instr_read_primrec : Primrec Instr.read :=
  (instr_ofS_primrec.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
    (Primrec.sumInr.comp Primrec.sumInl)))).of_eq fun _ => rfl

/-! ## Programs, configurations and results -/

def programEquiv : Program ≃ Array Instr × ℕ :=
  ⟨fun P => (P.body, P.nregs), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Primcodable Program := Primcodable.ofEquiv _ programEquiv

theorem program_body_primrec : Primrec Program.body :=
  Primrec.fst.comp (Primrec.of_equiv (e := programEquiv))

theorem program_nregs_primrec : Primrec Program.nregs :=
  Primrec.snd.comp (Primrec.of_equiv (e := programEquiv))

theorem program_mk_primrec {f : α → Array Instr} {g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => Program.mk (f a) (g a) :=
  (Primrec.of_equiv_symm (e := programEquiv)).comp (Primrec.pair hf hg)

def configEquiv : Config ≃ ℕ × Array ℕ × List Bool :=
  ⟨fun c => (c.pc, c.regs, c.input), fun p => ⟨p.1, p.2.1, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Primcodable Config := Primcodable.ofEquiv _ configEquiv

theorem config_pc_primrec : Primrec Config.pc :=
  Primrec.fst.comp (Primrec.of_equiv (e := configEquiv))

theorem config_regs_primrec : Primrec Config.regs :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := configEquiv)))

theorem config_input_primrec : Primrec Config.input :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := configEquiv)))

theorem config_mk_primrec {f : α → ℕ} {g : α → Array ℕ} {h : α → List Bool}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => Config.mk (f a) (g a) (h a) :=
  (Primrec.of_equiv_symm (e := configEquiv)).comp
    (Primrec.pair hf (Primrec.pair hg hh))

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

theorem result_elim_primrec {r : α → Result} {next : α → Config → σ} {halt fatal eof : α → σ}
    (hr : Primrec r) (hnext : Primrec₂ next) (hhalt : Primrec halt)
    (hfatal : Primrec fatal) (heof : Primrec eof) :
    Primrec fun a => (r a).elim (next a) (halt a) (fatal a) (eof a) := by
  have hb : Primrec₂ fun a (b : Bool) => bif b then halt a else fatal a :=
    Primrec.cond Primrec.snd (hhalt.comp Primrec.fst) (hfatal.comp Primrec.fst)
  have he : Primrec₂ fun a (_ : Unit) => eof a := (heof.comp Primrec.fst).to₂
  exact elim_primrec resultEquiv hr (sum_elim₂ hnext (sum_elim₂ hb he))
    fun _ x => by cases x <;> rfl

theorem result_next_primrec : Primrec Result.next :=
  (Primrec.of_equiv_symm (e := resultEquiv)).comp Primrec.sumInl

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

theorem tok_elim_primrec {t : α → Tok} {none : α → σ} {name : α → ℕ → σ}
    {num : α → ℕ → Bool → σ} (ht : Primrec t) (hnone : Primrec none)
    (hname : Primrec₂ name) (hnum : Primrec₂ fun a (p : ℕ × Bool) => num a p.1 p.2) :
    Primrec fun a => (t a).elim (none a) (name a) (num a) := by
  have hu : Primrec₂ fun a (_ : Unit) => none a := (hnone.comp Primrec.fst).to₂
  exact elim_primrec tokEquiv ht (sum_elim₂ hu (sum_elim₂ hname hnum))
    fun _ x => by cases x <;> rfl

theorem tok_name_primrec : Primrec Tok.name :=
  ((Primrec.of_equiv_symm (e := tokEquiv)).comp
    (Primrec.sumInr.comp Primrec.sumInl)).of_eq fun _ => rfl

theorem tok_num_primrec : Primrec₂ Tok.num :=
  ((Primrec.of_equiv_symm (e := tokEquiv)).comp
    (Primrec.sumInr.comp Primrec.sumInr)).of_eq fun _ => rfl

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

theorem mode_elim_primrec {m : α → Mode} {idle : α → σ}
    {ops : α → Op → List Arg → Tok → σ} {data : α → List Bool → σ} (hm : Primrec m)
    (hidle : Primrec idle)
    (hops : Primrec₂ fun a (p : Op × List Arg × Tok) => ops a p.1 p.2.1 p.2.2)
    (hdata : Primrec₂ data) :
    Primrec fun a => (m a).elim (idle a) (ops a) (data a) := by
  have hu : Primrec₂ fun a (_ : Unit) => idle a := (hidle.comp Primrec.fst).to₂
  exact elim_primrec modeEquiv hm (sum_elim₂ hu (sum_elim₂ hops hdata))
    fun _ x => by cases x <;> rfl

theorem mode_ops_primrec :
    Primrec fun p : Op × List Arg × Tok => Mode.ops p.1 p.2.1 p.2.2 :=
  ((Primrec.of_equiv_symm (e := modeEquiv)).comp
    (Primrec.sumInr.comp Primrec.sumInl)).of_eq fun _ => rfl

theorem mode_data_primrec : Primrec Mode.data :=
  (Primrec.of_equiv_symm (e := modeEquiv)).comp
    (Primrec.sumInr.comp Primrec.sumInr)

def pstateEquiv : PState ≃ List Instr × ℕ × Mode :=
  ⟨fun s => (s.done, s.nregs, s.mode), fun p => ⟨p.1, p.2.1, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Primcodable PState := Primcodable.ofEquiv _ pstateEquiv

theorem pstate_done_primrec : Primrec PState.done :=
  Primrec.fst.comp (Primrec.of_equiv (e := pstateEquiv))

theorem pstate_nregs_primrec : Primrec PState.nregs :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := pstateEquiv)))

theorem pstate_mode_primrec : Primrec PState.mode :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := pstateEquiv)))

theorem pstate_mk_primrec {f : α → List Instr} {g : α → ℕ} {h : α → Mode}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => PState.mk (f a) (g a) (h a) :=
  (Primrec.of_equiv_symm (e := pstateEquiv)).comp
    (Primrec.pair hf (Primrec.pair hg hh))

def bstateEquiv : BState ≃ PState × ℕ × ℕ :=
  ⟨fun s => (s.ps, s.n, s.acc), fun p => ⟨p.1, p.2.1, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Primcodable BState := Primcodable.ofEquiv _ bstateEquiv

theorem bstate_ps_primrec : Primrec BState.ps :=
  Primrec.fst.comp (Primrec.of_equiv (e := bstateEquiv))

theorem bstate_n_primrec : Primrec BState.n :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := bstateEquiv)))

theorem bstate_acc_primrec : Primrec BState.acc :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := bstateEquiv)))

theorem bstate_mk_primrec {f : α → PState} {g h : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => BState.mk (f a) (g a) (h a) :=
  (Primrec.of_equiv_symm (e := bstateEquiv)).comp
    (Primrec.pair hf (Primrec.pair hg hh))

end Chaitin.U2
