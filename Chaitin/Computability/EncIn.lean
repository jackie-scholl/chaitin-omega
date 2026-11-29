import Mathlib.Data.Nat.Bitwise
import Chaitin.Computability.Search

/-!
# Self-delimiting numbers

The data for input `n` is `encIn n`: each binary digit of `n`, most significant first, after a
`1`, and then a `0`, so `2·(number of digits) + 1` bits. These words are prefix-free, so a
partial computable `g : ℕ →. ℕ` read from the data `encIn n` (`onEncIn g`) is a partial
computable function with a prefix-free domain (`onEncIn_partrec`, `onEncIn_prefixFree`).
-/

namespace Chaitin

/-- Each bit of `L` after a `1`, then a `0`. -/
def pairs (L : List Bool) : List Bool := L.flatMap (fun b => [true, b]) ++ [false]

/-- The data for input `n`: its binary digits, most significant first, each after a `1`, then
a `0`. -/
def encIn (n : ℕ) : List Bool := pairs (Nat.bits n).reverse

theorem pairs_append_inj :
    ∀ {L L' u u' : List Bool}, pairs L ++ u = pairs L' ++ u' → L = L' ∧ u = u'
  | [], [], _, _, h => by simpa [pairs] using h
  | [], _ :: _, _, _, h => by simp [pairs] at h
  | _ :: _, [], _, _, h => by simp [pairs] at h
  | b :: L, b' :: L', u, u', h => by
    simp only [pairs, List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
      List.cons.injEq, true_and] at h
    obtain ⟨rfl, h⟩ := h
    have := pairs_append_inj (L := L) (L' := L') (u := u) (u' := u') (by simpa [pairs] using h)
    exact ⟨by rw [this.1], this.2⟩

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
  exact hp.to_comp.comp hb

theorem encIn_injective : Function.Injective encIn := by
  intro n m h
  have h' := List.reverse_injective (pairs_append_inj (u := []) (u' := []) (by simpa [encIn] using h)).1
  exact Nat.eq_of_testBit_eq fun i => by rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth, h']

/-- `g` read from the data `encIn n`; undefined on other words. -/
noncomputable def onEncIn (g : ℕ →. ℕ) (x : List Bool) : Part ℕ :=
  (Nat.rfind fun n => Part.some (decide (encIn n = x))).bind g

theorem onEncIn_encIn (g : ℕ →. ℕ) (n : ℕ) : onEncIn g (encIn n) = g n := by
  have : Nat.rfind (fun k => Part.some (decide (encIn k = encIn n))) = Part.some n := by
    refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨by simp, fun {k} hk => ?_⟩)
    simpa using fun h => (Nat.ne_of_lt hk) (encIn_injective h)
  rw [onEncIn, this]
  exact Part.bind_some _ _

theorem onEncIn_dom {g : ℕ →. ℕ} {x : List Bool} (h : (onEncIn g x).Dom) : ∃ n, x = encIn n := by
  obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 h
  obtain ⟨n, hn, -⟩ := Part.mem_bind_iff.1 hm
  exact ⟨n, (by simpa using (Nat.mem_rfind.1 hn).1 : encIn n = x).symm⟩

theorem onEncIn_partrec {g : ℕ →. ℕ} (hg : Partrec g) : Partrec (onEncIn g) := by
  have hp : Computable₂ fun (x : List Bool) (n : ℕ) => decide (encIn n = x) :=
    (Primrec.eq.decide.to_comp.comp (encIn_computable.comp Computable.snd) Computable.fst).to₂
  exact (Partrec.rfind hp.partrec₂).bind (hg.comp Computable.snd).to₂

theorem onEncIn_prefixFree (g : ℕ →. ℕ) : PrefixFree fun x => (onEncIn g x).Dom := by
  intro u v hu huv
  obtain ⟨n, rfl⟩ := onEncIn_dom hu
  obtain ⟨m, hm⟩ := onEncIn_dom huv
  exact (pairs_append_inj (hm.trans (List.append_nil _).symm)).2

/-- **Turing universality from universality for prefix-free machines.** If every partial
computable `C` with a prefix-free domain has a program `σ` with `Φ σ x (C x)` for all data `x`,
then every partial computable `g` has one with `Φ σ (encIn n) (g n)` for all `n`. -/
theorem turing_of_ait {T : Type*} {Φ : T → List Bool → Part ℕ → Prop}
    (h : ∀ C : List Bool →. ℕ, Partrec C → PrefixFree (fun x => (C x).Dom) →
      ∃ σ : T, ∀ x, Φ σ x (C x))
    {g : ℕ →. ℕ} (hg : Partrec g) : ∃ σ : T, ∀ n, Φ σ (encIn n) (g n) := by
  obtain ⟨σ, hσ⟩ := h _ (onEncIn_partrec hg) (onEncIn_prefixFree g)
  exact ⟨σ, fun n => onEncIn_encIn g n ▸ hσ (encIn n)⟩

end Chaitin
