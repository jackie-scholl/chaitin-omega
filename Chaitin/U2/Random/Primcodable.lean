import Chaitin.Computability.Primrec
import Chaitin.U2.Machine

/-!
# `Primcodable` structure on the types of U2

Each type gets its `Primcodable` instance from an equivalence with sums and products of `ℕ`,
lists and finite types. Each type with data gets a non-dependent eliminator `T.elim`, with a
lemma `t_elim_primrec`, and lemmas for its constructors and fields (`config_regs_primrec`,
`pstate_mk_primrec`, …). All of them are `fun_prop` rules, in the compositional form of
`Chaitin.Computability.Primrec`, so the `primrec` tactic can use them.
-/

namespace Chaitin.U2

open Chaitin

variable {α σ : Type*} [Primcodable α] [Primcodable σ]

/-- An eliminator of a type encoded through `e`: `G` is `F` after `e`. -/
theorem elim_primrec {T S : Type*} [Primcodable T] [Primcodable S] {e : T → S} (he : Primrec e)
    {t : α → T} (ht : Primrec t) {F : α → S → σ} (hF : Primrec₂ F)
    {G : α → T → σ} (hG : ∀ a x, G a x = F a (e x)) : Primrec fun a => G a (t a) :=
  (hF.comp Primrec.id (he.comp ht)).of_eq fun a => (hG a (t a)).symm

/-! ## Operands -/

/-- A register as `inl`, a constant as `inr`. -/
def argEquiv : Arg ≃ ℕ ⊕ ℕ where
  toFun | .reg r => .inl r | .const k => .inr k
  invFun | .inl r => .reg r | .inr k => .const k
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Primcodable Arg := Primcodable.ofEquiv _ argEquiv

/-- A non-dependent eliminator for `Arg`. -/
def Arg.elim {τ : Sort*} (f g : ℕ → τ) : Arg → τ
  | .reg r => f r
  | .const k => g k

@[fun_prop]
theorem arg_elim_primrec {x : α → Arg} {f g : α → ℕ → σ} (hx : Primrec x)
    (hf : Primrec fun q : α × ℕ => f q.1 q.2) (hg : Primrec fun q : α × ℕ => g q.1 q.2) :
    Primrec fun a => (x a).elim (f a) (g a) :=
  elim_primrec .of_equiv hx (sum_elim₂ hf hg) fun _ x => by cases x <;> rfl

@[fun_prop]
theorem arg_reg_primrec : Primrec Arg.reg :=
  (Primrec.of_equiv_symm (e := argEquiv)).comp Primrec.sumInl

@[fun_prop]
theorem arg_const_primrec : Primrec Arg.const :=
  (Primrec.of_equiv_symm (e := argEquiv)).comp Primrec.sumInr

/-! ## Instructions -/

/-- The sum of the fields of `Instr`'s constructors `eq`, `set`, `add`, `read` and `halt`. -/
abbrev InstrS := (ℕ × Arg × ℕ) ⊕ (ℕ × Arg) ⊕ (ℕ × Arg) ⊕ ℕ ⊕ Unit

/-- Each instruction as its constructor's summand of `InstrS`. -/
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

@[fun_prop]
theorem instr_elim_primrec {i : α → Instr} {eq : α → ℕ → Arg → ℕ → σ}
    {set add : α → ℕ → Arg → σ} {read : α → ℕ → σ} {halt : α → σ} (hi : Primrec i)
    (heq : Primrec fun q : α × ℕ × Arg × ℕ => eq q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hset : Primrec fun q : α × ℕ × Arg => set q.1 q.2.1 q.2.2)
    (hadd : Primrec fun q : α × ℕ × Arg => add q.1 q.2.1 q.2.2)
    (hread : Primrec fun q : α × ℕ => read q.1 q.2) (hhalt : Primrec halt) :
    Primrec fun a => (i a).elim (eq a) (set a) (add a) (read a) (halt a) := by
  have hu : Primrec₂ fun a (_ : Unit) => halt a := (hhalt.comp Primrec.fst).to₂
  exact elim_primrec .of_equiv hi
    (sum_elim₂ (g := fun a (p : ℕ × Arg × ℕ) => eq a p.1 p.2.1 p.2.2) heq <|
      sum_elim₂ (g := fun a (p : ℕ × Arg) => set a p.1 p.2) hset <|
      sum_elim₂ (g := fun a (p : ℕ × Arg) => add a p.1 p.2) hadd <| sum_elim₂ hread hu)
    fun _ x => by cases x <;> rfl

theorem instr_ofS_primrec : Primrec instrEquiv.symm := Primrec.of_equiv_symm

@[fun_prop]
theorem instr_eq_primrec {r t : α → ℕ} {x : α → Arg} (hr : Primrec r) (hx : Primrec x)
    (ht : Primrec t) : Primrec fun a => Instr.eq (r a) (x a) (t a) :=
  (instr_ofS_primrec.comp (Primrec.sumInl.comp (hr.pair (hx.pair ht)))).of_eq fun _ => rfl

@[fun_prop]
theorem instr_set_primrec {r : α → ℕ} {x : α → Arg} (hr : Primrec r) (hx : Primrec x) :
    Primrec fun a => Instr.set (r a) (x a) :=
  (instr_ofS_primrec.comp (Primrec.sumInr.comp (Primrec.sumInl.comp (hr.pair hx)))).of_eq
    fun _ => rfl

@[fun_prop]
theorem instr_add_primrec {r : α → ℕ} {x : α → Arg} (hr : Primrec r) (hx : Primrec x) :
    Primrec fun a => Instr.add (r a) (x a) :=
  (instr_ofS_primrec.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
    (Primrec.sumInl.comp (hr.pair hx))))).of_eq fun _ => rfl

@[fun_prop]
theorem instr_read_primrec : Primrec Instr.read :=
  (instr_ofS_primrec.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
    (Primrec.sumInr.comp Primrec.sumInl)))).of_eq fun _ => rfl

/-! ## Programs, configurations and results -/

/-- A program as its body and its number of registers. -/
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

/-- A configuration as its `pc`, registers and unread input. -/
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

/-- `next c` as `inl c`, `halt` and `fatal` as `true` and `false`, `eof` as `()`. -/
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

/-- A non-dependent eliminator for `Result`. -/
def Result.elim {τ : Sort*} (next : Config → τ) (halt fatal eof : τ) : Result → τ
  | .next c => next c
  | .halt => halt
  | .fatal => fatal
  | .eof => eof

@[fun_prop]
theorem result_elim_primrec {r : α → Result} {next : α → Config → σ} {halt fatal eof : α → σ}
    (hr : Primrec r) (hnext : Primrec fun q : α × Config => next q.1 q.2) (hhalt : Primrec halt)
    (hfatal : Primrec fatal) (heof : Primrec eof) :
    Primrec fun a => (r a).elim (next a) (halt a) (fatal a) (eof a) := by
  have hb : Primrec₂ fun a (b : Bool) => bif b then halt a else fatal a :=
    Primrec.cond Primrec.snd (hhalt.comp Primrec.fst) (hfatal.comp Primrec.fst)
  have he : Primrec₂ fun a (_ : Unit) => eof a := (heof.comp Primrec.fst).to₂
  exact elim_primrec .of_equiv hr (sum_elim₂ hnext (sum_elim₂ hb he))
    fun _ x => by cases x <;> rfl

theorem result_next_primrec : Primrec Result.next :=
  (Primrec.of_equiv_symm (e := resultEquiv)).comp Primrec.sumInl

/-! ## The parser's types -/

/-- An operation as its index in `allOps`. -/
def opEquiv : Op ≃ Fin 4 where
  toFun o := ⟨allOps.idxOf o, by cases o <;> decide⟩
  invFun i := allOps.getD i.val .eq
  left_inv o := by cases o <;> rfl
  right_inv i := by revert i; decide

instance : Primcodable Op := Primcodable.ofEquiv _ opEquiv
instance : Fintype Op := Fintype.ofEquiv (Fin 4) opEquiv.symm
instance : Inhabited Op := ⟨.eq⟩

/-- A token as `()` for `none`, its value for `name`, its fields for `num`. -/
def tokEquiv : Tok ≃ Unit ⊕ ℕ ⊕ (ℕ × Bool) where
  toFun | .none => .inl () | .name v => .inr (.inl v) | .num n z => .inr (.inr (n, z))
  invFun | .inl _ => .none | .inr (.inl v) => .name v | .inr (.inr (n, z)) => .num n z
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

instance : Primcodable Tok := Primcodable.ofEquiv _ tokEquiv

/-- A non-dependent eliminator for `Tok`. -/
def Tok.elim {τ : Sort*} (none : τ) (name : ℕ → τ) (num : ℕ → Bool → τ) : Tok → τ
  | .none => none
  | .name v => name v
  | .num n z => num n z

@[fun_prop]
theorem tok_elim_primrec {t : α → Tok} {none : α → σ} {name : α → ℕ → σ}
    {num : α → ℕ → Bool → σ} (ht : Primrec t) (hnone : Primrec none)
    (hname : Primrec fun q : α × ℕ => name q.1 q.2)
    (hnum : Primrec fun q : α × ℕ × Bool => num q.1 q.2.1 q.2.2) :
    Primrec fun a => (t a).elim (none a) (name a) (num a) := by
  have hu : Primrec₂ fun a (_ : Unit) => none a := (hnone.comp Primrec.fst).to₂
  exact elim_primrec .of_equiv ht
    (sum_elim₂ hu (sum_elim₂ hname (h := fun a (p : ℕ × Bool) => num a p.1 p.2) hnum))
    fun _ x => by cases x <;> rfl

theorem tok_name_primrec : Primrec Tok.name :=
  ((Primrec.of_equiv_symm (e := tokEquiv)).comp
    (Primrec.sumInr.comp Primrec.sumInl)).of_eq fun _ => rfl

@[fun_prop]
theorem tok_num_primrec {n : α → ℕ} {z : α → Bool} (hn : Primrec n) (hz : Primrec z) :
    Primrec fun a => Tok.num (n a) (z a) :=
  ((Primrec.of_equiv_symm (e := tokEquiv)).comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp (hn.pair hz)))).of_eq fun _ => rfl

/-- A parser mode as `()` for `idle`, or the fields of `ops` or `data`. -/
def modeEquiv : Mode ≃ Unit ⊕ (Op × List Arg × Tok) ⊕ List Bool where
  toFun | .idle => .inl () | .ops o a t => .inr (.inl (o, a, t)) | .data b => .inr (.inr b)
  invFun | .inl _ => .idle | .inr (.inl (o, a, t)) => .ops o a t | .inr (.inr b) => .data b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

instance : Primcodable Mode := Primcodable.ofEquiv _ modeEquiv

/-- A non-dependent eliminator for `Mode`. -/
def Mode.elim {τ : Sort*} (idle : τ) (ops : Op → List Arg → Tok → τ) (data : List Bool → τ) :
    Mode → τ
  | .idle => idle
  | .ops o a t => ops o a t
  | .data b => data b

@[fun_prop]
theorem mode_elim_primrec {m : α → Mode} {idle : α → σ}
    {ops : α → Op → List Arg → Tok → σ} {data : α → List Bool → σ} (hm : Primrec m)
    (hidle : Primrec idle)
    (hops : Primrec fun q : α × Op × List Arg × Tok => ops q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hdata : Primrec fun q : α × List Bool => data q.1 q.2) :
    Primrec fun a => (m a).elim (idle a) (ops a) (data a) := by
  have hu : Primrec₂ fun a (_ : Unit) => idle a := (hidle.comp Primrec.fst).to₂
  exact elim_primrec .of_equiv hm
    (sum_elim₂ hu (sum_elim₂ (g := fun a (p : Op × List Arg × Tok) => ops a p.1 p.2.1 p.2.2) hops
      hdata))
    fun _ x => by cases x <;> rfl

@[fun_prop]
theorem mode_ops_primrec {o : α → Op} {l : α → List Arg} {t : α → Tok} (ho : Primrec o)
    (hl : Primrec l) (ht : Primrec t) : Primrec fun a => Mode.ops (o a) (l a) (t a) :=
  ((Primrec.of_equiv_symm (e := modeEquiv)).comp
    (Primrec.sumInr.comp (Primrec.sumInl.comp (ho.pair (hl.pair ht))))).of_eq fun _ => rfl

theorem mode_data_primrec : Primrec Mode.data :=
  (Primrec.of_equiv_symm (e := modeEquiv)).comp
    (Primrec.sumInr.comp Primrec.sumInr)

/-- A parser state as its fields. -/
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

/-- A bit-level parser state as its fields. -/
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

theorem op_slots_primrec : Primrec Op.slots := Primrec.dom_finite _

theorem opOf_primrec : Primrec opOf := Primrec.dom_finite _

attribute [fun_prop] program_body_primrec program_nregs_primrec program_mk_primrec
  config_pc_primrec config_regs_primrec config_input_primrec config_mk_primrec
  result_next_primrec tok_name_primrec mode_data_primrec op_slots_primrec opOf_primrec
  pstate_done_primrec pstate_nregs_primrec pstate_mode_primrec pstate_mk_primrec
  bstate_ps_primrec bstate_n_primrec bstate_acc_primrec bstate_mk_primrec

end Chaitin.U2
