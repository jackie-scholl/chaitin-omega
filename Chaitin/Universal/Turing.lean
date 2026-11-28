import Chaitin.Universal.AIT

/-!
# `U` is Turing universal

The data for input `n` is `encIn n`: each binary digit of `n`, most significant first, after a
`1`, and then a `0`, so `2·(number of digits) + 1` bits.

A partial computable `g : ℕ →. ℕ` read from the data `encIn n` is a partial computable
function with a prefix-free domain, so `U_ait_universal` gives a program for it.
-/

namespace Chaitin.Universal

open Chaitin

/-- The data for input `n`: its binary digits, most significant first, each after a `1`, then
a `0`. -/
def encIn (n : ℕ) : Word := (Nat.bits n).reverse.flatMap (fun b => [true, b]) ++ [false]

/-- The words `encIn n` are `pairs` of the digits of `n`. -/
def pairs (L : Word) : Word := L.flatMap (fun b => [true, b]) ++ [false]

theorem pairs_append_inj : ∀ {L L' u u' : Word}, pairs L ++ u = pairs L' ++ u' → L = L' ∧ u = u'
  | [], [], _, _, h => by simpa [pairs] using h
  | [], _ :: _, _, _, h => by simp [pairs] at h
  | _ :: _, [], _, _, h => by simp [pairs] at h
  | b :: L, b' :: L', u, u', h => by
    simp only [pairs, List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
      List.cons.injEq, true_and] at h
    obtain ⟨rfl, h⟩ := h
    have := pairs_append_inj (L := L) (L' := L') (u := u) (u' := u') (by simpa [pairs] using h)
    exact ⟨by rw [this.1], this.2⟩

theorem encIn_eq (n : ℕ) : encIn n = pairs (Nat.bits n).reverse := by simp [encIn, pairs]

theorem encIn_computable : Computable encIn := by
  have hb : Computable fun n : ℕ => (Nat.bits n).reverse := by
    have : (fun n : ℕ => (Nat.bits n).reverse) = fun n => bif n == 0 then [] else true :: pre n := by
      funext n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rfl
      · simp [bits_reverse_pre n hn, Nat.ne_of_gt hn]
    rw [this]
    exact Computable.cond (Primrec.beq.comp Primrec.id (Primrec.const 0)).to_comp
      (Computable.const []) (Computable.list_cons.comp (Computable.const true) pre_computable)
  have hp : Primrec pairs :=
    Primrec.list_append.comp (Primrec.list_flatMap Primrec.id
      (Primrec.list_cons.comp (Primrec.const true)
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to₂)
      (Primrec.const [false])
  simpa [Function.comp_def, ← encIn_eq] using hp.to_comp.comp hb

theorem encIn_injective : Function.Injective encIn := by
  intro n m h
  rw [encIn_eq, encIn_eq] at h
  have h' := List.reverse_injective (pairs_append_inj (u := []) (u' := []) (by simpa using h)).1
  exact Nat.eq_of_testBit_eq fun i => by rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth, h']

/-- `g` read from the data `encIn n`; undefined on other words. -/
noncomputable def onEncIn (g : ℕ →. ℕ) (x : Word) : Part ℕ :=
  (Nat.rfind fun n => Part.some (decide (encIn n = x))).bind g

theorem onEncIn_encIn (g : ℕ →. ℕ) (n : ℕ) : onEncIn g (encIn n) = g n := by
  have : Nat.rfind (fun k => Part.some (decide (encIn k = encIn n))) = Part.some n := by
    refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨by simp, fun {k} hk => ?_⟩)
    simpa using fun h => (Nat.ne_of_lt hk) (encIn_injective h)
  rw [onEncIn, this]
  exact Part.bind_some _ _

theorem onEncIn_dom {g : ℕ →. ℕ} {x : Word} (h : (onEncIn g x).Dom) : ∃ n, x = encIn n := by
  obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 h
  obtain ⟨n, hn, -⟩ := Part.mem_bind_iff.1 hm
  exact ⟨n, (by simpa using (Nat.mem_rfind.1 hn).1 : encIn n = x).symm⟩

theorem onEncIn_partrec {g : ℕ →. ℕ} (hg : Partrec g) : Partrec (onEncIn g) := by
  have hp : Computable₂ fun (x : Word) (n : ℕ) => decide (encIn n = x) :=
    (Primrec.eq.decide.to_comp.comp (encIn_computable.comp Computable.snd) Computable.fst).to₂
  exact (Partrec.rfind hp.partrec₂).bind (hg.comp Computable.snd).to₂

theorem onEncIn_prefixFree (g : ℕ →. ℕ) : PrefixFree fun x => (onEncIn g x).Dom := by
  intro u v hu huv
  obtain ⟨n, rfl⟩ := onEncIn_dom hu
  obtain ⟨m, hm⟩ := onEncIn_dom huv
  rw [encIn_eq, encIn_eq] at hm
  exact (pairs_append_inj (hm.trans (List.append_nil _).symm)).2

/-- **`U` is Turing universal.** Every partial computable `g : ℕ →. ℕ` has a program text `t`
such that `U` halts on `t` followed by the data `encIn n` exactly when `g n` is defined, and
then register `a` holds `outVal (g n)`. -/
theorem U_turing_universal (g : ℕ →. ℕ) (hg : Partrec g) :
    ∃ t : Text, ∀ n : ℕ,
      (Halts (t.toBits ++ encIn n) ↔ (g n).Dom) ∧
      ∀ m ∈ g n, HaltsWith (t.toBits ++ encIn n) (outVal m) := by
  obtain ⟨σ, hσ⟩ := U_ait_universal _ (onEncIn_partrec hg) (onEncIn_prefixFree g)
  exact ⟨σ, fun n => by simpa [onEncIn_encIn] using hσ (encIn n)⟩

/-- Milestone 1 as an equation of partial functions. -/
theorem U_computes (g : ℕ →. ℕ) (hg : Partrec g) :
    ∃ t : Text, ∀ n : ℕ, Uf (t.toBits ++ encIn n) = g n := by
  obtain ⟨σ, hσ⟩ := U_ait_computes _ (onEncIn_partrec hg) (onEncIn_prefixFree g)
  exact ⟨σ, fun n => by rw [hσ, onEncIn_encIn]⟩

end Chaitin.Universal
