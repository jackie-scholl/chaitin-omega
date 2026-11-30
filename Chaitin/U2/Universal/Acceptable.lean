module

public import Chaitin.U2.Universal.Iff

/-!
# U2 is an acceptable numbering

The texts of U2 are an acceptable numbering of the partial computable functions (Rogers): there
are primitive recursive translations both ways between them and Mathlib's codes
`Nat.Partrec.Code`, preserving the function computed (`acceptable`).

* `exists_primrec_compiler`: one fixed text `σ` runs code number `e` written after it. A code is
  written as the text `numText e`, which spells `encIn e` with one symbol `1 b 1 b` per bit `b`
  and ends with `0000`, so `σ` is the text that `ait_universal` gives for the prefix-free machine
  `univC` reading `numText e` and then `encIn n`, and the compiler is
  `c ↦ σ ++ numText (encode c)`.
* `exists_primrec_decompiler`: `(t, n) ↦ evalNat t n` is partial computable (`Uf_partrec`), so
  Mathlib's `curry` of a code for it is the translation back.
-/

@[expose] public section

namespace Chaitin.U2.Universal

open InformationTheory (IsPrefixFree)

open Chaitin.U2

/-! ## Code numbers as texts -/

/-- A bit as the symbol with bits `1 b 1 b`. -/
def bitCode (b : Bool) : Code := if b then 15 else 10

/-- Code number `e` as a text: `encIn e` as symbols, then `0000`. -/
def numText (e : ℕ) : Text := (encIn e).map bitCode ++ [0]

/-- Each bit twice. -/
def dup (L : List Bool) : List Bool := L.flatMap fun b => [b, b]

theorem dup_injective : Function.Injective dup := by
  intro L
  induction L with
  | nil => intro L' h; cases L' <;> simp_all [dup]
  | cons b L ih =>
    intro L' h
    cases L' with
    | nil => simp [dup] at h
    | cons b' L' =>
      simp only [dup, List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
      exact congrArg₂ _ h.1 (ih h.2.2)

theorem toBits_append (t t' : Text) : (t ++ t').toBits = t.toBits ++ t'.toBits :=
  List.flatMap_append

theorem toBits_numText (e : ℕ) :
    (numText e).toBits = pairCode (dup (encIn e)) ++ [false, false, false] := by
  have h : ∀ L : List Bool, Text.toBits (L.map bitCode) = (dup L).flatMap fun b => [true, b] := by
    intro L
    induction L with
    | nil => rfl
    | cons b L ih =>
      simp only [List.map_cons, Text.toBits, List.flatMap_cons, dup, List.flatMap_append] at ih ⊢
      rw [ih]; cases b <;> rfl
  rw [numText, toBits_append, h, pairCode, List.append_assoc]; rfl

theorem bitCode_primrec : Primrec bitCode := Primrec.dom_bool _

theorem toBits_primrec : Primrec Text.toBits :=
  Primrec.list_flatMap Primrec.id ((Primrec.dom_finite Code.toBits).comp Primrec.snd).to₂

theorem numText_primrec : Primrec numText :=
  Primrec.list_append.comp
    (Primrec.list_map encIn_primrec (bitCode_primrec.comp Primrec.snd).to₂)
    (Primrec.const [0])

/-! ## The universal prefix-free machine -/

/-- Code number `e`, then the data for input `n`. -/
def codeWord (e n : ℕ) : Word := (numText e).toBits ++ encIn n

theorem codeWord_append_eq {e n e' n' : ℕ} {v : Word} (h : codeWord e n ++ v = codeWord e' n') :
    e = e' ∧ n = n' ∧ v = [] := by
  simp only [codeWord, toBits_numText, List.append_assoc] at h
  obtain ⟨he, h⟩ := pairCode_append_inj h
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
  obtain ⟨hn, hv⟩ := pairCode_append_inj (L := (Nat.bits n).reverse) (L' := (Nat.bits n').reverse)
    (u' := []) (by simpa [encIn] using h)
  exact ⟨encIn_injective (dup_injective he),
    encIn_injective (by simp only [encIn, hn]), hv⟩

theorem codeWord_primrec : Primrec₂ codeWord :=
  Primrec.list_append.comp (toBits_primrec.comp (numText_primrec.comp Primrec.fst))
    (encIn_primrec.comp Primrec.snd)

/-- Code number `e` run on input `n`, read from `codeWord e n`; undefined on other words. -/
noncomputable def univC (w : Word) : Part ℕ :=
  (rfindB (fun w k => decide (codeWord k.unpair.1 k.unpair.2 = w)) w).bind fun k =>
    (Denumerable.ofNat Nat.Partrec.Code k.unpair.1).eval k.unpair.2

theorem univC_codeWord (e n : ℕ) :
    univC (codeWord e n) = (Denumerable.ofNat Nat.Partrec.Code e).eval n := by
  have : rfindB (fun w k => decide (codeWord k.unpair.1 k.unpair.2 = w)) (codeWord e n) =
      Part.some (Nat.pair e n) := by
    refine Part.eq_some_iff.2 (mem_rfindB.2 ⟨by simp, fun k hk => ?_⟩)
    simp only [decide_eq_false_iff_not]
    intro h
    obtain ⟨h1, h2, -⟩ := codeWord_append_eq (v := []) (by simpa using h)
    exact Nat.ne_of_lt hk (by rw [← h1, ← h2, Nat.pair_unpair])
  rw [univC, this, Part.bind_some, Nat.unpair_pair]

theorem univC_dom {w : Word} (h : (univC w).Dom) : ∃ e n, w = codeWord e n := by
  obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 h
  obtain ⟨k, hk, -⟩ := Part.mem_bind_iff.1 hm
  exact ⟨_, _, (by simpa using rfindB_spec hk : codeWord _ _ = w).symm⟩

theorem univC_prefixFree : IsPrefixFree {w | (univC w).Dom} := by
  rw [isPrefixFree_iff]
  intro u v hu huv
  obtain ⟨e, n, rfl⟩ := univC_dom hu
  obtain ⟨e', n', h⟩ := univC_dom huv
  exact (codeWord_append_eq h).2.2

theorem univC_partrec : Partrec univC := by
  have hu : Primrec fun k : ℕ => k.unpair := Primrec.unpair
  have hb : Primrec₂ fun (w : Word) (k : ℕ) => decide (codeWord k.unpair.1 k.unpair.2 = w) :=
    (Primrec.eq.comp (codeWord_primrec.comp (Primrec.fst.comp (hu.comp Primrec.snd))
      (Primrec.snd.comp (hu.comp Primrec.snd))) Primrec.fst).decide
  exact (rfindB_partrec hb.to_comp).bind (Nat.Partrec.Code.eval_part.comp
    ((Computable.ofNat _).comp (Computable.fst.comp (hu.to_comp.comp Computable.snd)))
    (Computable.snd.comp (hu.to_comp.comp Computable.snd))).to₂

/-! ## The translations -/

/-- **A primitive recursive compiler.** There is a primitive recursive `comp` from Mathlib's codes
to U2 texts with `evalNat (comp c) = c.eval`. -/
theorem exists_primrec_compiler :
    ∃ comp : Nat.Partrec.Code → Text, Primrec comp ∧ ∀ c, evalNat (comp c) = c.eval := by
  obtain ⟨σ, hσ⟩ := ait_universal univC univC_partrec univC_prefixFree
  refine ⟨fun c => σ ++ numText (Encodable.encode c),
    Primrec.list_append.comp (Primrec.const σ) (numText_primrec.comp Primrec.encode),
    fun c => funext fun n => ?_⟩
  rw [evalNat, toBits_append, List.append_assoc, ← codeWord, hσ, univC_codeWord,
    Denumerable.ofNat_encode]

/-- **A primitive recursive decompiler.** There is a primitive recursive `dec` from U2 texts to
Mathlib's codes with `(dec t).eval = evalNat t`. -/
theorem exists_primrec_decompiler :
    ∃ dec : Text → Nat.Partrec.Code, Primrec dec ∧ ∀ t, (dec t).eval = evalNat t := by
  have hrun : Partrec₂ fun (t : Text) (n : ℕ) => evalNat t n :=
    Uf_partrec.comp (Primrec.list_append.comp (toBits_primrec.comp Primrec.fst)
      (encIn_primrec.comp Primrec.snd)).to_comp
  have hF : Partrec fun k : ℕ =>
      ((Encodable.decode (α := Text) k.unpair.1 : Option Text) : Part Text).bind fun t =>
        evalNat t k.unpair.2 :=
    (Computable.ofOption (Computable.decode.comp (Computable.fst.comp Computable.unpair))).bind
      (hrun.comp Computable.snd (Computable.snd.comp (Computable.unpair.comp Computable.fst))).to₂
  obtain ⟨c₀, hc₀⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hF)
  refine ⟨fun t => c₀.curry (Encodable.encode t),
    Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c₀) Primrec.encode,
    fun t => funext fun n => ?_⟩
  simp [Nat.Partrec.Code.eval_curry, hc₀]

/-- **U2 is an acceptable numbering**: primitive recursive translations both ways between U2 texts
and Mathlib's codes, preserving the function computed. -/
theorem acceptable :
    (∃ comp : Nat.Partrec.Code → Text, Primrec comp ∧ ∀ c, evalNat (comp c) = c.eval) ∧
      ∃ dec : Text → Nat.Partrec.Code, Primrec dec ∧ ∀ t, (dec t).eval = evalNat t :=
  ⟨exists_primrec_compiler, exists_primrec_decompiler⟩

end Chaitin.U2.Universal
