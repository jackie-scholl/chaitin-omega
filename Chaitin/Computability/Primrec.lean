module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Logic.Equiv.Array

/-!
# Primitive recursion helpers

Machine-independent facts used to show that a machine is effective: `Primcodable` arrays,
`sum_elim₂` (one level of a case split on a sum, keeping the context), `Primrec.finite_cases`
(a primitive recursive choice among finitely many cases), `foldlM_option` (a monadic fold in
`Option` as a plain fold), and the `primrec` tactic: `fun_prop` with `Primrec` rules, after
`cases_matchers` turns each `match` into `casesOn`.
-/

/-! Upstream candidates for Mathlib, at the root on purpose: drop them if Mathlib adds them. -/
@[expose] public section

section Upstream

variable {β : Type*} [Primcodable β]

instance primcodableArray : Primcodable (Array β) := Primcodable.ofEquiv _ (Equiv.arrayEquivList β)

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

/-! ## `fun_prop` rules

`Primrec` and `PrimrecPred` as `fun_prop` properties, with Mathlib's combinators restated in
compositional form (`Primrec fun a => f a + g a` from `Primrec f` and `Primrec g`). A
combinator that takes a function of two arguments takes it uncurried, as
`Primrec fun p : α × β => g p.1 p.2`, so that `fun_prop` can prove it. -/
section FunProp

attribute [fun_prop] Primrec PrimrecPred
attribute [fun_prop] Primrec.id Primrec.const Primrec.fst Primrec.snd Primrec.comp Primrec.pair
  Primrec.succ Primrec.nat_div2 Primrec.nat_bodd Primrec.not Primrec.fin_val Primrec.decode₂
  Primrec.option_some
  Primrec.option_isSome Primrec.list_length Primrec.list_reverse Primrec.list_range
  Primrec.list_toArray Primrec.array_size Primrec.list_sum Primrec.cond Primrec.encode
  Primrec.decode

universe u

namespace Primrec

variable {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]

@[fun_prop] theorem nat_add' {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a + g a := nat_add.comp hf hg

@[fun_prop] theorem nat_sub' {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a - g a := nat_sub.comp hf hg

@[fun_prop] theorem nat_mul' {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a * g a := nat_mul.comp hf hg

@[fun_prop] theorem nat_div' {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a / g a := nat_div.comp hf hg

@[fun_prop] theorem nat_mod' {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a % g a := nat_mod.comp hf hg

@[fun_prop] theorem nat_pow' {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a ^ g a := nat_pow.comp hf hg

@[fun_prop] theorem bool_toNat : Primrec Bool.toNat := dom_bool _

@[fun_prop] theorem and' {f g : α → Bool} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a && g a := Primrec.and.comp hf hg

@[fun_prop] theorem beq' [DecidableEq β] {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a == g a := Primrec.beq.comp hf hg

@[fun_prop] theorem eq' {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a => f a = g a := by
  classical exact Primrec.eq.comp hf hg

@[fun_prop] theorem decide' {p : α → Prop} [DecidablePred p] (hp : PrimrecPred p) :
    Primrec fun a => decide (p a) := hp.decide

@[fun_prop] theorem nat_lt' {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a => f a < g a := nat_lt.comp hf hg

@[fun_prop] theorem nat_le' {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a => f a ≤ g a := nat_le.comp hf hg

@[fun_prop] theorem or' {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun a => p a ∨ q a := hp.or hq

@[fun_prop] theorem ite' {c : α → Prop} [DecidablePred c] {f g : α → σ} (hc : PrimrecPred c)
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a => if c a then f a else g a :=
  Primrec.ite hc hf hg

@[fun_prop] theorem option_casesOn' {o : α → Option β} {f : α → σ} {g : α → β → σ}
    (ho : Primrec o) (hf : Primrec f) (hg : Primrec fun p : α × β => g p.1 p.2) :
    Primrec fun a => Option.casesOn (motive := fun _ => σ) (o a) (f a) (g a) :=
  option_casesOn ho hf hg

@[fun_prop] theorem option_bind' {f : α → Option β} {g : α → β → Option σ} (hf : Primrec f)
    (hg : Primrec fun p : α × β => g p.1 p.2) : Primrec fun a => (f a).bind (g a) :=
  option_bind hf hg

@[fun_prop] theorem option_map' {f : α → Option β} {g : α → β → σ} (hf : Primrec f)
    (hg : Primrec fun p : α × β => g p.1 p.2) : Primrec fun a => (f a).map (g a) :=
  option_map hf hg

@[fun_prop] theorem option_getD' {f : α → Option β} {g : α → β} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => (f a).getD (g a) := option_getD.comp hf hg

@[fun_prop] theorem list_casesOn_curried {f : α → List β} {g : α → σ} {h : α → β → List β → σ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec fun p : α × β × List β => h p.1 p.2.1 p.2.2) :
    Primrec fun a => List.casesOn (motive := fun _ => σ) (f a) (g a) (h a) :=
  list_casesOn (h := fun a p => h a p.1 p.2) hf hg hh

@[fun_prop] theorem list_cons' {f : α → β} {g : α → List β} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a :: g a := list_cons.comp hf hg

@[fun_prop] theorem list_append' {f g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a ++ g a := list_append.comp hf hg

@[fun_prop] theorem list_getElem?' {f : α → List β} {g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => (f a)[g a]? := list_getElem?.comp hf hg

@[fun_prop] theorem list_map' {f : α → List β} {g : α → β → σ} (hf : Primrec f)
    (hg : Primrec fun p : α × β => g p.1 p.2) : Primrec fun a => (f a).map (g a) :=
  list_map hf hg

@[fun_prop] theorem list_any' {f : α → List β} {p : α → β → Bool} (hf : Primrec f)
    (hp : Primrec fun q : α × β => p q.1 q.2) : Primrec fun a => (f a).any (p a) :=
  list_any hf hp

@[fun_prop] theorem list_all' {f : α → List β} {p : α → β → Bool} (hf : Primrec f)
    (hp : Primrec fun q : α × β => p q.1 q.2) : Primrec fun a => (f a).all (p a) :=
  list_all hf hp

@[fun_prop] theorem listFilterMap' {f : α → List β} {g : α → β → Option σ} (hf : Primrec f)
    (hg : Primrec fun p : α × β => g p.1 p.2) : Primrec fun a => (f a).filterMap (g a) :=
  listFilterMap hf hg

@[fun_prop] theorem list_flatMap' {f : α → List β} {g : α → β → List σ} (hf : Primrec f)
    (hg : Primrec fun p : α × β => g p.1 p.2) : Primrec fun a => (f a).flatMap (g a) :=
  list_flatMap hf hg

@[fun_prop] theorem list_take' {f : α → ℕ} {g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (g a).take (f a) := list_take.comp hf hg

@[fun_prop] theorem list_foldl_curried {f : α → List β} {g : α → σ} {h : α → σ → β → σ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec fun p : α × σ × β => h p.1 p.2.1 p.2.2) :
    Primrec fun a => (f a).foldl (h a) (g a) :=
  list_foldl (h := fun a p => h a p.1 p.2) hf hg hh

@[fun_prop] theorem nat_iterate' {f : α → ℕ} {g : α → β} {h : α → β → β} (hf : Primrec f)
    (hg : Primrec g) (hh : Primrec fun p : α × β => h p.1 p.2) :
    Primrec fun a => (h a)^[f a] (g a) :=
  nat_iterate hf hg hh

@[fun_prop] theorem array_getD' {f : α → Array β} {g : α → ℕ} (d : β) (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => (f a).getD (g a) d := (array_getD d).comp hf hg

@[fun_prop] theorem array_getElem?' {f : α → Array β} {g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => (f a)[g a]? := array_getElem?.comp hf hg

@[fun_prop] theorem array_setIfInBounds' {f : α → Array β} {g : α → ℕ} {h : α → β}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => (f a).setIfInBounds (g a) (h a) :=
  array_setIfInBounds.comp hf (hg.pair hh)

@[fun_prop] theorem option_bind_bind {β σ : Type u} [Primcodable β] [Primcodable σ]
    {f : α → Option β} {g : α → β → Option σ} (hf : Primrec f)
    (hg : Primrec fun p : α × β => g p.1 p.2) : Primrec fun a => f a >>= g a :=
  option_bind hf hg

@[fun_prop] theorem nat_shiftRight' {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a >>> g a :=
  (nat_div.comp hf (nat_pow.comp (const 2) hg)).of_eq fun _ => (Nat.shiftRight_eq_div_pow _ _).symm

@[fun_prop] theorem list_replicate' {n : α → ℕ} {v : α → β} (hn : Primrec n) (hv : Primrec v) :
    Primrec fun a => List.replicate (n a) (v a) := by
  refine (nat_iterate' (h := fun a l => v a :: l) hn (const []) (by fun_prop)).of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, List.replicate_succ]

@[fun_prop] theorem array_replicate' {n : α → ℕ} {v : α → β} (hn : Primrec n) (hv : Primrec v) :
    Primrec fun a => Array.replicate (n a) (v a) :=
  (list_toArray.comp (list_replicate' hn hv)).of_eq fun _ => List.toArray_replicate _ _

end Primrec

/-! ## `match` as `casesOn`

`fun_prop` has no rules for the auxiliary functions that `match` compiles to. `cases_matchers`
rewrites each `match` with a constant motive to `T.casesOn` on its discriminants (or to
projections, for a structure), for which a type can have a `fun_prop` rule. -/

namespace Chaitin.CasesMatchers

open Lean Meta

/-- The free variable that a stuck `casesOn` application waits on. -/
meta partial def stuckFVar? (t : Expr) : MetaM (Option Expr) := do
  let t ← whnf t
  if t.isFVar then return some t
  let .const n _ := t.getAppFn | return none
  let .recInfo rv ← getConstInfo n | return none
  let args := t.getAppArgs
  if h : rv.getMajorIdx < args.size then stuckFVar? args[rv.getMajorIdx] else return none

/-- What to split the `match` application `e` on: its first discriminant that is not a
constructor application, or else the variable of a nested pattern it is stuck on. -/
meta def splitTarget? (e : Expr) (info : Match.MatcherInfo) : MetaM (Option Expr) := do
  let args := e.getAppArgs
  for i in [0:info.numDiscrs] do
    let d := args[info.numParams + 1 + i]!
    unless ← isConstructorApp (← whnfR d) do return some d
  match ← reduceMatcher? e with
  | .stuck t => stuckFVar? t
  | _ => return none

/-- Split one `match` with a constant motive, reducing it in each case. -/
meta def matchToCasesOn : Simp.Simproc := fun e => do
  let .const declName _ := e.getAppFn | return .continue
  let some info ← getMatcherInfo? declName | return .continue
  let args := e.getAppArgs
  if args.size != info.numParams + 1 + info.numDiscrs + info.numAlts then return .continue
  let some σ ← lambdaBoundedTelescope args[info.numParams]! info.numDiscrs fun xs b =>
      pure <| if xs.size == info.numDiscrs && !xs.any (b.containsFVar ·.fvarId!) then some b
        else none
    | return .continue
  let some d ← splitTarget? e info | return .continue
  let ty ← whnf (← inferType d)
  let .const tName us := ty.getAppFn | return .continue
  let .inductInfo iv ← getConstInfo tName | return .continue
  if iv.numIndices != 0 then return .continue
  let params := ty.getAppArgs
  let eAbs ← kabstract e d
  let reduce (x : Expr) : MetaM Expr := do
    let e' := eAbs.instantiate1 x
    match ← reduceMatcher? e' with
    | .reduced v => pure v
    | _ => pure e'
  let ctorApp (c : Name) := mkAppN (.const c us) params
  if isStructure (← getEnv) tName then
    let c := iv.ctors[0]!
    let n := (← getConstInfoCtor c).numFields
    let rhs ← reduce (mkAppN (ctorApp c) ((List.range n).toArray.map (Expr.proj tName · d)))
    return .visit { expr := rhs }
  let casesOn (l : Level) := mkAppN (.const (mkCasesOnName tName) (l :: us)) params
  let mut minors := #[]
  let mut proofs := #[]
  for c in iv.ctors do
    let (minor, proof) ← forallTelescope (← inferType (ctorApp c)) fun fs _ => do
      let body ← reduce (mkAppN (ctorApp c) fs)
      pure (← mkLambdaFVars fs body, ← mkLambdaFVars fs (← mkEqRefl body))
    minors := minors.push minor
    proofs := proofs.push proof
  let lσ ← getLevel σ
  let rhsAt (x : Expr) : Expr := mkAppN (mkApp2 (casesOn lσ) (.lam `x ty σ .default) x) minors
  let motive ← withLocalDeclD `x ty fun x => do
    mkLambdaFVars #[x] (← mkEq (eAbs.instantiate1 x) (rhsAt x))
  return .visit { expr := rhsAt d, proof? := mkAppN (mkApp2 (casesOn .zero) motive d) proofs }

/-- Rewrite each `match` with a constant motive in the goal to `casesOn`. -/
elab (name := casesMatchers) "cases_matchers" : tactic => Elab.Tactic.liftMetaTactic1 fun g => do
  let ctx ← Simp.mkContext (config := { zeta := true }) (congrTheorems := ← getSimpCongrTheorems)
  let tgt ← instantiateMVars (← g.getType)
  let (r, _) ← Simp.main tgt ctx (methods := { post := matchToCasesOn })
  applySimpResultToTarget g tgt r

end Chaitin.CasesMatchers

/-- Prove `Primrec f` or `Primrec₂ f` with `fun_prop`, after `cases_matchers`. -/
macro "primrec" : tactic => `(tactic| ((try unfold Primrec₂); (try cases_matchers); fun_prop))

end FunProp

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

theorem _root_.Primrec.finite_cases {β : Type*} [Primcodable β] [Finite β]
    {F : β → α → σ} {g : α → β} (hg : Primrec g) (hF : ∀ b, Primrec (F b)) :
    Primrec fun a => F (g a) a := by
  classical
  have := Fintype.ofFinite β
  cases isEmpty_or_nonempty β with
  | inl _ =>
    have : IsEmpty α := ⟨fun a => isEmptyElim (g a)⟩
    exact Primrec.dom_finite _
  | inr _ => ?_
  inhabit β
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

@[fun_prop] theorem _root_.Primrec.list_foldlM_option {β γ : Type*} [Primcodable β] [Primcodable γ]
    {l : α → List γ} {g : α → β} {f : α → β → γ → Option β} (hl : Primrec l) (hg : Primrec g)
    (hf : Primrec fun p : α × β × γ => f p.1 p.2.1 p.2.2) :
    Primrec fun a => (l a).foldlM (f a) (g a) := by
  have : Primrec fun a => (l a).foldl (fun o b => o.bind fun s => f a s b) (some (g a)) := by
    primrec
  exact this.of_eq fun a => by rw [foldlM_option]; rfl

end Chaitin
