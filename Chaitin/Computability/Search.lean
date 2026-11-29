import Mathlib.Computability.PartrecCode
import Chaitin.Computability.Kraft

/-!
# Searching the domain of a partial computable machine

For a partial computable `C : List Bool →. ℕ`, `search` finds, by dovetailing over
`Nat.Partrec.Code.evaln`, some extension `p ++ u` of a prefix `p` on which `C` halts, and returns
`u.length`. A prefix `p` is passed as the number `num p`: the binary digits `1`, then `p`, so
appending a bit `b` is `N ↦ 2N + b` and `pre` reads `p` back.

When the domain of `C` is prefix-free, the search on `p` returns `0` exactly when `C` halts on
`p` itself (`exists_domSearch`). This is the test that lets a universal machine read its input
one bit at a time and stop exactly at the end of a word in the domain of `C`.
-/

namespace Chaitin.Universal

open Encodable (encode encodek)

/-! ## Prefixes as numbers -/

/-- The prefix `p` as a number: the binary digits `1`, then `p`. -/
def num (p : List Bool) : ℕ := p.foldl (fun n b => 2 * n + b.toNat) 1

/-- The prefix that a number encodes: its binary digits after the leading `1`. -/
def pre (N : ℕ) : List Bool :=
  if N ≤ 1 then [] else pre N.div2 ++ [N.bodd]
decreasing_by rw [Nat.div2_val]; omega

theorem num_append (p : List Bool) (b : Bool) : num (p ++ [b]) = 2 * num p + b.toNat := by
  simp [num, List.foldl_append]

theorem one_le_num (p : List Bool) : 1 ≤ num p := by
  induction p using List.reverseRecOn with
  | nil => simp [num]
  | append_singleton p b ih => rw [num_append]; omega

theorem pre_bit (N : ℕ) (b : Bool) (hN : 1 ≤ N) : pre (2 * N + b.toNat) = pre N ++ [b] := by
  have h1 : ¬ 2 * N + b.toNat ≤ 1 := by cases b <;> simp <;> omega
  rw [pre]
  simp only [h1, ↓reduceIte]
  cases b
  · simp [Nat.div2_val, Nat.bodd_mul]
  · simp only [Bool.toNat_true, Nat.div2_val, Nat.bodd_add, Nat.bodd_mul]
    congr 2; omega

theorem pre_num (p : List Bool) : pre (num p) = p := by
  induction p using List.reverseRecOn with
  | nil => simp [num, pre]
  | append_singleton p b ih => rw [num_append, pre_bit _ _ (one_le_num p), ih]

theorem bits_reverse_pre : ∀ N, 1 ≤ N → (Nat.bits N).reverse = true :: pre N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    rcases Nat.lt_or_ge 1 N with h1 | h1
    · have hd : 1 ≤ N.div2 := by rw [Nat.div2_val]; omega
      have hb : N.bits = N.bodd :: N.div2.bits := by
        conv_lhs => rw [← Nat.bit_bodd_div2 N]
        exact Nat.bits_append_bit _ _ (by omega)
      rw [pre, hb, List.reverse_cons, ih _ (by rw [Nat.div2_val]; omega) hd]
      simp [show ¬ N ≤ 1 by omega]
    · obtain rfl : N = 1 := by omega
      simp [pre]

theorem pre_computable : Computable pre := by
  let g : Unit → List (List Bool) → Option (List Bool) := fun _ l =>
    some (if l.length ≤ 1 then [] else (l[l.length.div2]?.getD []) ++ [l.length.bodd])
  have hg : Computable₂ g := by
    refine (Primrec.option_some.comp (Primrec.ite ?_ (Primrec.const []) ?_)).to_comp
    · exact Primrec.nat_le.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 1)
    · refine Primrec.list_append.comp ?_ ?_
      · exact Primrec.option_getD.comp
          (Primrec.list_getElem?.comp Primrec.snd
            (Primrec.nat_div2.comp (Primrec.list_length.comp Primrec.snd)))
          (Primrec.const [])
      · exact Primrec.list_cons.comp
          (Primrec.nat_bodd.comp (Primrec.list_length.comp Primrec.snd)) (Primrec.const [])
  have h := Computable.nat_strong_rec (fun (_ : Unit) N => pre N) hg (fun _ n => by
    simp only [g, List.length_map, List.length_range, Option.some.injEq]
    rw [pre]
    split
    · rfl
    · have : n.div2 < n := by rw [Nat.div2_val]; omega
      simp [List.getElem?_map, List.getElem?_range this])
  exact h.comp (Computable.const ()) Computable.id

/-! ## The search -/

/-- Try the pair `(u, k)` coded by `n`: if code `c` halts on `encode (pre N ++ u)` within `k`
steps, return `u.length`. -/
def searchStep (c : Nat.Partrec.Code) (N n : ℕ) : Option ℕ :=
  (Encodable.decode (α := List Bool × ℕ) n).bind fun uk =>
    (Nat.Partrec.Code.evaln uk.2 c (encode (pre N ++ uk.1))).map fun _ => uk.1.length

/-- The first success of `searchStep` in the order of `n`. -/
def search (c : Nat.Partrec.Code) (N : ℕ) : Part ℕ := Nat.rfindOpt (searchStep c N)

theorem search_partrec (c : Nat.Partrec.Code) : Partrec (search c) := by
  have hev : Computable fun a : (ℕ × ℕ) × (List Bool × ℕ) =>
      Nat.Partrec.Code.evaln a.2.2 c (encode (pre a.1.1 ++ a.2.1)) := by
    have hin : Computable fun a : (ℕ × ℕ) × (List Bool × ℕ) =>
        ((a.2.2, c), encode (pre a.1.1 ++ a.2.1)) :=
      Computable.pair (Computable.pair (Computable.snd.comp Computable.snd) (Computable.const c))
        (Computable.encode.comp (Computable.list_append.comp
          (pre_computable.comp (Computable.fst.comp Computable.fst))
          (Computable.fst.comp Computable.snd)))
    exact Nat.Partrec.Code.primrec_evaln.to_comp.comp hin
  have hlen : Computable₂ fun (a : (ℕ × ℕ) × (List Bool × ℕ)) (_ : ℕ) => a.2.1.length :=
    (Computable.list_length.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))).to₂
  exact Partrec.rfindOpt (Computable.option_bind
    ((Computable.decode (α := List Bool × ℕ)).comp Computable.snd) (Computable.option_map hev hlen).to₂)

/-- `c` computes `C`, in the sense of `Partrec`. -/
def Computes (c : Nat.Partrec.Code) (C : List Bool →. ℕ) : Prop := ∀ q, Nat.Partrec.Code.eval c (encode q) = (C q).map encode

theorem exists_computes {C : List Bool →. ℕ} (hC : Partrec C) : ∃ c, Computes c C := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hC
  exact ⟨c, fun q => by rw [hc]; simp⟩

theorem Computes.dom_iff {c : Nat.Partrec.Code} {C : List Bool →. ℕ} (h : Computes c C) (q : List Bool) :
    (C q).Dom ↔ ∃ k x, x ∈ Nat.Partrec.Code.evaln k c (encode q) := by
  have : (C q).Dom ↔ (Nat.Partrec.Code.eval c (encode q)).Dom := by rw [h]; rfl
  rw [this, Part.dom_iff_mem]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 hx
    exact ⟨k, x, hk⟩
  · rintro ⟨k, x, hk⟩
    exact ⟨x, Nat.Partrec.Code.evaln_sound hk⟩

theorem mem_searchStep {c : Nat.Partrec.Code} {C : List Bool →. ℕ} (h : Computes c C) {N n m : ℕ}
    (hm : m ∈ searchStep c N n) : ∃ u, m = u.length ∧ (C (pre N ++ u)).Dom := by
  simp only [searchStep, Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
  obtain ⟨⟨u, k⟩, _, x, hx, rfl⟩ := hm
  exact ⟨u, rfl, (h.dom_iff _).2 ⟨k, x, hx⟩⟩

theorem search_dom {c : Nat.Partrec.Code} {C : List Bool →. ℕ} (h : Computes c C) (N : ℕ) :
    (search c N).Dom ↔ ∃ u, (C (pre N ++ u)).Dom := by
  rw [search, Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n, m, hm⟩
    obtain ⟨u, _, hu⟩ := mem_searchStep h hm
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    obtain ⟨k, x, hk⟩ := (h.dom_iff _).1 hu
    refine ⟨encode (u, k), u.length, ?_⟩
    simp only [searchStep, encodek, Option.mem_def, Option.bind_some, Option.map_eq_some_iff]
    exact ⟨x, hk, trivial⟩

theorem mem_search {c : Nat.Partrec.Code} {C : List Bool →. ℕ} (h : Computes c C) {N m : ℕ}
    (hm : m ∈ search c N) : ∃ u, m = u.length ∧ (C (pre N ++ u)).Dom := by
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hm
  exact mem_searchStep h hn

/-- `s` is a domain search for `C`: it is defined on `N` when some extension of `pre N` is in
the domain of `C`, and returns `0` exactly when `pre N` itself is. -/
structure DomSearch (C : List Bool →. ℕ) (s : ℕ →. ℕ) : Prop where
  dom : ∀ N, (s N).Dom ↔ ∃ u, (C (pre N ++ u)).Dom
  zero : ∀ N m, m ∈ s N → (m = 0 ↔ (C (pre N)).Dom)

/-- **The domain search.** A partial computable `C` with a prefix-free domain has a partial
computable domain search: it returns the length of some extension of `pre N` in the domain,
which is `0` only for `pre N` itself. -/
theorem exists_domSearch {C : List Bool →. ℕ} (hC : Partrec C) (hpf : PrefixFree fun x => (C x).Dom) :
    ∃ s : ℕ →. ℕ, Partrec s ∧ DomSearch C s := by
  obtain ⟨c, hc⟩ := exists_computes hC
  refine ⟨search c, search_partrec c, search_dom hc, fun N m hm => ?_⟩
  obtain ⟨u, rfl, hu⟩ := mem_search hc hm
  constructor
  · intro h0
    rw [List.length_eq_zero_iff] at h0
    simpa [h0] using hu
  · intro hp
    rw [hpf _ _ hp hu]
    rfl

end Chaitin.Universal
