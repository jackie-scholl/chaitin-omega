import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Array
import Chaitin.Machine

/-!
# `Primcodable` structure on the syntax and machine types

Each type gets its `Primcodable` instance from an equivalence with sums and products of `ℕ`,
lists and finite types. For each type with data, `T.elim` is a non-dependent eliminator, and
`Primrec.T_elim` says that eliminating a primitive recursive value with primitive recursive
branches is primitive recursive. Constructors and projections get their own lemmas.
`Primrec.finite_cases` handles a primitive recursive choice among finitely many cases.
-/

/-! ## Arrays and powers, independent of this project -/

section Upstream

variable {β : Type*} [Primcodable β]

instance : Primcodable (Array β) := Primcodable.ofEquiv _ (Equiv.arrayEquivList β)

theorem Primrec.array_toList : Primrec (@Array.toList β) :=
  Primrec.of_equiv (e := Equiv.arrayEquivList β)

theorem Primrec.list_toArray : Primrec (@List.toArray β) :=
  Primrec.of_equiv_symm (e := Equiv.arrayEquivList β)

theorem Primrec.array_getD (d : β) : Primrec₂ fun (a : Array β) (i : ℕ) => a.getD i d :=
  ((Primrec.list_getD d).comp (Primrec.array_toList.comp Primrec.fst) Primrec.snd).of_eq
    fun p => by simp [List.getD_eq_getElem?_getD]

theorem Primrec.array_getElem? : Primrec₂ fun (a : Array β) (i : ℕ) => a[i]? :=
  (Primrec.list_getElem?.comp (Primrec.array_toList.comp Primrec.fst) Primrec.snd).of_eq
    fun p => by simp

theorem Primrec.array_size : Primrec (@Array.size β) :=
  (Primrec.list_length.comp Primrec.array_toList).of_eq fun _ => rfl

theorem Primrec.array_setIfInBounds :
    Primrec₂ fun (a : Array β) (p : ℕ × β) => a.setIfInBounds p.1 p.2 :=
  (Primrec.list_toArray.comp (Primrec.list_set.comp (Primrec.array_toList.comp Primrec.fst)
    Primrec.snd)).of_eq fun p => by
      apply Array.toList_inj.1
      simp

theorem Primrec.nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

end Upstream

namespace Chaitin

open Primrec

variable {α σ : Type*} [Primcodable α] [Primcodable σ]

/-- One level of a case split on a sum, keeping the context `α`. -/
theorem sum_elim₂ {β γ : Type*} [Primcodable β] [Primcodable γ] {g : α → β → σ}
    {h : α → γ → σ} (hg : Primrec₂ g) (hh : Primrec₂ h) :
    Primrec₂ fun a (x : β ⊕ γ) => Sum.elim (g a) (h a) x :=
  (Primrec.sumCasesOn (g := fun p y => g p.1 y) (h := fun p y => h p.1 y) Primrec.snd
    (hg.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (hh.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).of_eq fun p => by
      rcases p with ⟨a, x | x⟩ <;> rfl

/-! ## Finite case splits -/

theorem _root_.Primrec.finite_cases {β : Type*} [Primcodable β] [Fintype β] [DecidableEq β] [Inhabited β]
    {F : β → α → σ} {g : α → β} (hg : Primrec g) (hF : ∀ b, Primrec (F b)) :
    Primrec fun a => F (g a) a := by
  have key : ∀ L : List β,
      Primrec fun a => L.foldr (fun b acc => if g a = b then F b a else acc) (F default a) := by
    intro L
    induction L with
    | nil => exact hF default
    | cons b L ih => exact Primrec.ite (Primrec.eq.comp hg (Primrec.const b)) (hF b) ih
  refine (key Finset.univ.toList).of_eq fun a => ?_
  have : ∀ L : List β, g a ∈ L →
      L.foldr (fun b acc => if g a = b then F b a else acc) (F default a) = F (g a) a := by
    intro L
    induction L with
    | nil => simp
    | cons b L ih =>
      intro h
      simp only [List.foldr_cons]
      split_ifs with hb
      · rw [hb]
      · exact ih ((List.mem_cons.1 h).resolve_left hb)
  exact this _ (Finset.mem_toList.2 (Finset.mem_univ _))

/-! ## Operands -/

def operandEquiv : Operand ≃ ℕ ⊕ ℕ where
  toFun | .reg r => .inl r | .const k => .inr k
  invFun | .inl r => .reg r | .inr k => .const k
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Primcodable Operand := Primcodable.ofEquiv _ operandEquiv

def Operand.elim {τ : Sort*} (f g : ℕ → τ) : Operand → τ
  | .reg r => f r
  | .const k => g k

theorem _root_.Primrec.operand_elim {x : α → Operand} {f g : α → ℕ → σ} (hx : Primrec x)
    (hf : Primrec₂ f) (hg : Primrec₂ g) : Primrec fun a => (x a).elim (f a) (g a) :=
  (Primrec.sumCasesOn ((Primrec.of_equiv (e := operandEquiv)).comp hx) hf hg).of_eq
    fun a => by cases x a <;> rfl

theorem _root_.Primrec.operand_reg : Primrec Operand.reg :=
  (Primrec.of_equiv_symm (e := operandEquiv)).comp Primrec.sumInl

theorem _root_.Primrec.operand_const : Primrec Operand.const :=
  (Primrec.of_equiv_symm (e := operandEquiv)).comp Primrec.sumInr

/-! ## Instructions -/

abbrev InstrS := ℕ ⊕ (ℕ × ℕ) ⊕ ℕ ⊕ (ℕ × Operand × ℕ) ⊕ (ℕ × Operand × ℕ) ⊕ ℕ ⊕
  (ℕ × Operand) ⊕ (ℕ × Operand) ⊕ ℕ ⊕ Bool

def instrEquiv : Instr ≃ InstrS where
  toFun
    | .goto l => .inl l
    | .jump r l => .inr (.inl (r, l))
    | .goback r => .inr (.inr (.inl r))
    | .eq r x l => .inr (.inr (.inr (.inl (r, x, l))))
    | .neq r x l => .inr (.inr (.inr (.inr (.inl (r, x, l)))))
    | .right r => .inr (.inr (.inr (.inr (.inr (.inl r)))))
    | .left r x => .inr (.inr (.inr (.inr (.inr (.inr (.inl (r, x)))))))
    | .set r x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, x))))))))
    | .read r => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl r))))))))
    | .dump => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr false))))))))
    | .halt => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr true))))))))
  invFun
    | .inl l => .goto l
    | .inr (.inl (r, l)) => .jump r l
    | .inr (.inr (.inl r)) => .goback r
    | .inr (.inr (.inr (.inl (r, x, l)))) => .eq r x l
    | .inr (.inr (.inr (.inr (.inl (r, x, l))))) => .neq r x l
    | .inr (.inr (.inr (.inr (.inr (.inl r))))) => .right r
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (r, x))))))) => .left r x
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, x)))))))) => .set r x
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl r)))))))) => .read r
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr b)))))))) => if b then .halt else .dump
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | b <;> try rfl
    cases b <;> rfl

instance : Primcodable Instr := Primcodable.ofEquiv _ instrEquiv

/-- A non-dependent eliminator for `Instr`. -/
def Instr.elim {τ : Sort*} (goto : ℕ → τ) (jump : ℕ → ℕ → τ) (goback : ℕ → τ)
    (eq : ℕ → Operand → ℕ → τ) (neq : ℕ → Operand → ℕ → τ) (right : ℕ → τ)
    (left : ℕ → Operand → τ) (set : ℕ → Operand → τ) (read : ℕ → τ) (dump halt : τ) :
    Instr → τ
  | .goto l => goto l
  | .jump r l => jump r l
  | .goback r => goback r
  | .eq r x l => eq r x l
  | .neq r x l => neq r x l
  | .right r => right r
  | .left r x => left r x
  | .set r x => set r x
  | .read r => read r
  | .dump => dump
  | .halt => halt

theorem _root_.Primrec.instr_elim {i : α → Instr} {goto : α → ℕ → σ} {jump : α → ℕ → ℕ → σ}
    {goback : α → ℕ → σ} {eq neq : α → ℕ → Operand → ℕ → σ} {right : α → ℕ → σ}
    {left set : α → ℕ → Operand → σ} {read : α → ℕ → σ} {dump halt : α → σ}
    (hi : Primrec i) (hgoto : Primrec₂ goto) (hjump : Primrec₂ fun a (p : ℕ × ℕ) => jump a p.1 p.2)
    (hgoback : Primrec₂ goback)
    (heq : Primrec₂ fun a (p : ℕ × Operand × ℕ) => eq a p.1 p.2.1 p.2.2)
    (hneq : Primrec₂ fun a (p : ℕ × Operand × ℕ) => neq a p.1 p.2.1 p.2.2)
    (hright : Primrec₂ right)
    (hleft : Primrec₂ fun a (p : ℕ × Operand) => left a p.1 p.2)
    (hset : Primrec₂ fun a (p : ℕ × Operand) => set a p.1 p.2)
    (hread : Primrec₂ read) (hdump : Primrec dump) (hhalt : Primrec halt) :
    Primrec fun a => (i a).elim (goto a) (jump a) (goback a) (eq a) (neq a) (right a) (left a)
      (set a) (read a) (dump a) (halt a) := by
  have hb : Primrec₂ fun a (b : Bool) => bif b then halt a else dump a :=
    Primrec.cond Primrec.snd (hhalt.comp Primrec.fst) (hdump.comp Primrec.fst)
  have h := sum_elim₂ hgoto <| sum_elim₂ hjump <| sum_elim₂ hgoback <| sum_elim₂ heq <|
    sum_elim₂ hneq <| sum_elim₂ hright <| sum_elim₂ hleft <| sum_elim₂ hset <| sum_elim₂ hread hb
  refine (h.comp Primrec.id ((Primrec.of_equiv (e := instrEquiv)).comp hi)).of_eq fun a => ?_
  cases i a <;> rfl

theorem _root_.Primrec.instr_ofS : Primrec instrEquiv.symm := Primrec.of_equiv_symm

theorem _root_.Primrec.instr_goto : Primrec Instr.goto :=
  (Primrec.instr_ofS.comp Primrec.sumInl).of_eq fun _ => rfl

theorem _root_.Primrec.instr_jump : Primrec₂ Instr.jump :=
  (Primrec.instr_ofS.comp (Primrec.sumInr.comp Primrec.sumInl)).of_eq fun _ => rfl

theorem _root_.Primrec.instr_goback : Primrec Instr.goback :=
  (Primrec.instr_ofS.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl))).of_eq
    fun _ => rfl

theorem _root_.Primrec.instr_eq : Primrec fun p : ℕ × Operand × ℕ => Instr.eq p.1 p.2.1 p.2.2 :=
  (Primrec.instr_ofS.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
    Primrec.sumInl)))).of_eq fun _ => rfl

theorem _root_.Primrec.instr_neq : Primrec fun p : ℕ × Operand × ℕ => Instr.neq p.1 p.2.1 p.2.2 :=
  (Primrec.instr_ofS.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
    (Primrec.sumInr.comp Primrec.sumInl))))).of_eq fun _ => rfl

theorem _root_.Primrec.instr_right : Primrec Instr.right :=
  (Primrec.instr_ofS.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl)))))).of_eq fun _ => rfl

theorem _root_.Primrec.instr_left : Primrec₂ Instr.left :=
  (Primrec.instr_ofS.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
      Primrec.sumInl))))))).of_eq fun _ => rfl

theorem _root_.Primrec.instr_set : Primrec₂ Instr.set :=
  (Primrec.instr_ofS.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
      Primrec.sumInl)))))))).of_eq fun _ => rfl

theorem _root_.Primrec.instr_read : Primrec Instr.read :=
  (Primrec.instr_ofS.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
      (Primrec.sumInr.comp Primrec.sumInl))))))))).of_eq fun _ => rfl

/-! ## Programs, configurations and results -/

def programEquiv : Program ≃ Array ℕ × Array Instr :=
  ⟨fun P => (P.init, P.body), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Primcodable Program := Primcodable.ofEquiv _ programEquiv

theorem _root_.Primrec.program_init : Primrec Program.init :=
  Primrec.fst.comp (Primrec.of_equiv (e := programEquiv))

theorem _root_.Primrec.program_body : Primrec Program.body :=
  Primrec.snd.comp (Primrec.of_equiv (e := programEquiv))

theorem _root_.Primrec.program_mk {f : α → Array ℕ} {g : α → Array Instr} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => Program.mk (f a) (g a) :=
  (Primrec.of_equiv_symm (e := programEquiv)).comp (Primrec.pair hf hg)

def configEquiv : Config ≃ ℕ × Array ℕ × List Bool :=
  ⟨fun c => (c.pc, c.regs, c.input), fun p => ⟨p.1, p.2.1, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Primcodable Config := Primcodable.ofEquiv _ configEquiv

theorem _root_.Primrec.config_pc : Primrec Config.pc :=
  Primrec.fst.comp (Primrec.of_equiv (e := configEquiv))

theorem _root_.Primrec.config_regs : Primrec Config.regs :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := configEquiv)))

theorem _root_.Primrec.config_input : Primrec Config.input :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := configEquiv)))

theorem _root_.Primrec.config_mk {f : α → ℕ} {g : α → Array ℕ} {h : α → List Bool} (hf : Primrec f)
    (hg : Primrec g) (hh : Primrec h) : Primrec fun a => Config.mk (f a) (g a) (h a) :=
  (Primrec.of_equiv_symm (e := configEquiv)).comp (Primrec.pair hf (Primrec.pair hg hh))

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

theorem _root_.Primrec.result_elim {r : α → Result} {next : α → Config → σ} {halt fatal eof : α → σ}
    (hr : Primrec r) (hnext : Primrec₂ next) (hhalt : Primrec halt) (hfatal : Primrec fatal)
    (heof : Primrec eof) :
    Primrec fun a => (r a).elim (next a) (halt a) (fatal a) (eof a) := by
  have hb : Primrec₂ fun a (b : Bool) => bif b then halt a else fatal a :=
    Primrec.cond Primrec.snd (hhalt.comp Primrec.fst) (hfatal.comp Primrec.fst)
  have he : Primrec₂ fun a (_ : Unit) => eof a := (heof.comp Primrec.fst).to₂
  have h := sum_elim₂ hnext (sum_elim₂ hb he)
  refine (h.comp Primrec.id ((Primrec.of_equiv (e := resultEquiv)).comp hr)).of_eq fun a => ?_
  cases r a <;> rfl

theorem _root_.Primrec.result_next : Primrec Result.next :=
  (Primrec.of_equiv_symm (e := resultEquiv)).comp Primrec.sumInl

end Chaitin
