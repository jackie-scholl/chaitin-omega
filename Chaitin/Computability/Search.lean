import Chaitin.Computability.Evaln
import Chaitin.Computability.Kraft

/-!
# Searching the domain of a partial computable machine

For a partial computable `C : List Bool →. ℕ`, `search` finds, by dovetailing over
`boundedEval`, some extension `p ++ u` of a prefix `p` on which `C` halts, and returns
`u.length`. A prefix `p` is passed as the number `num p = 2^|p| + val p`: the binary digits `1`,
then `p`, so appending a bit `b` is `N ↦ 2N + b` and `pre` reads `p` back.

When the domain of `C` is prefix-free, the search on `p` returns `0` exactly when `C` halts on
`p` itself (`exists_domSearch`). This is the test that lets a universal machine read its input
one bit at a time and stop exactly at the end of a word in the domain of `C`.
-/

namespace Chaitin

open Encodable (encode encodek)

/-! ## Words as numbers -/

/-- A word as a binary numeral, most significant bit first. -/
def val (w : List Bool) : ℕ := w.foldl (fun a b => 2 * a + b.toNat) 0

theorem foldl_val (w : List Bool) (a : ℕ) :
    w.foldl (fun a b => 2 * a + b.toNat) a = a * 2 ^ w.length + val w := by
  induction w generalizing a with
  | nil => simp [val]
  | cons b w ih =>
    simp only [List.foldl_cons, val, List.length_cons]
    rw [ih, ih (2 * 0 + b.toNat)]
    ring

theorem val_append (u v : List Bool) : val (u ++ v) = val u * 2 ^ v.length + val v := by
  rw [val, List.foldl_append, foldl_val]; rfl

theorem val_append_singleton (w : List Bool) (b : Bool) : val (w ++ [b]) = 2 * val w + b.toNat := by
  rw [val_append, List.length_singleton, pow_one, mul_comm]; simp [val]

theorem val_cons (b : Bool) (w : List Bool) : val (b :: w) = b.toNat * 2 ^ w.length + val w := by
  rw [show b :: w = [b] ++ w from rfl, val_append]; simp [val]

theorem val_lt (w : List Bool) : val w < 2 ^ w.length := by
  induction w with
  | nil => simp [val]
  | cons b w ih =>
    rw [val_cons, List.length_cons, pow_succ]
    cases b <;> grind

/-- The dyadic interval of `u` contains that of `u ++ v`. -/
theorem val_append_mem (u v : List Bool) :
    val u * 2 ^ v.length ≤ val (u ++ v) ∧ val (u ++ v) < (val u + 1) * 2 ^ v.length := by
  rw [val_append, add_one_mul]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (val_lt v) _⟩

/-- The prefix `p` as a number: the binary digits `1`, then `p`. -/
def num (p : List Bool) : ℕ := p.foldl (fun n b => 2 * n + b.toNat) 1

theorem num_eq (p : List Bool) : num p = 2 ^ p.length + val p := by
  rw [num, foldl_val, one_mul]

/-- The prefix that a number encodes: its binary digits after the leading `1`. -/
def pre (N : ℕ) : List Bool :=
  if N ≤ 1 then [] else pre N.div2 ++ [N.bodd]
decreasing_by rw [Nat.div2_val]; omega

theorem num_append (p : List Bool) (b : Bool) : num (p ++ [b]) = 2 * num p + b.toNat := by
  rw [num_eq, num_eq, val_append_singleton, List.length_append, List.length_singleton, pow_succ]
  ring

theorem one_le_num (p : List Bool) : 1 ≤ num p := by
  rw [num_eq]; exact le_add_right Nat.one_le_two_pow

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

variable {C : List Bool →. ℕ} (hC : Partrec C)

/-- Try the pair `(u, k)` coded by `n`: if `C` halts on `pre N ++ u` within `k` steps, return
`u.length`. -/
noncomputable def searchStep (N n : ℕ) : Option ℕ :=
  (Encodable.decode (α := List Bool × ℕ) n).bind fun uk =>
    (boundedEval hC uk.2 (pre N ++ uk.1)).map fun _ => uk.1.length

/-- The first success of `searchStep` in the order of `n`. -/
noncomputable def search (N : ℕ) : Part ℕ := Nat.rfindOpt (searchStep hC N)

include hC

theorem search_partrec : Partrec (search hC) := by
  have hev : Computable fun a : (ℕ × ℕ) × (List Bool × ℕ) =>
      boundedEval hC a.2.2 (pre a.1.1 ++ a.2.1) :=
    (boundedEval_primrec hC).to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.list_append.comp (pre_computable.comp (Computable.fst.comp Computable.fst))
        (Computable.fst.comp Computable.snd))
  have hlen : Computable₂ fun (a : (ℕ × ℕ) × (List Bool × ℕ)) (_ : ℕ) => a.2.1.length :=
    (Computable.list_length.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))).to₂
  exact Partrec.rfindOpt (Computable.option_bind
    ((Computable.decode (α := List Bool × ℕ)).comp Computable.snd) (Computable.option_map hev hlen).to₂)

theorem mem_searchStep {N n m : ℕ} (hm : m ∈ searchStep hC N n) :
    ∃ u, m = u.length ∧ (C (pre N ++ u)).Dom := by
  simp only [searchStep, Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
  obtain ⟨⟨u, k⟩, _, x, hx, rfl⟩ := hm
  exact ⟨u, rfl, Part.dom_iff_mem.2 ⟨x, boundedEval_sound hC hx⟩⟩

theorem search_dom (N : ℕ) : (search hC N).Dom ↔ ∃ u, (C (pre N ++ u)).Dom := by
  rw [search, Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n, m, hm⟩
    obtain ⟨u, _, hu⟩ := mem_searchStep hC hm
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    obtain ⟨k, x, hk⟩ := (dom_iff_boundedEval hC).1 hu |>.imp fun _ => Option.isSome_iff_exists.1
    refine ⟨encode (u, k), u.length, ?_⟩
    simp only [searchStep, encodek, Option.mem_def, Option.bind_some, Option.map_eq_some_iff]
    exact ⟨x, hk, trivial⟩

theorem mem_search {N m : ℕ} (hm : m ∈ search hC N) : ∃ u, m = u.length ∧ (C (pre N ++ u)).Dom := by
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hm
  exact mem_searchStep hC hn

omit hC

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
  refine ⟨search hC, search_partrec hC, search_dom hC, fun N m hm => ?_⟩
  obtain ⟨u, rfl, hu⟩ := mem_search hC hm
  constructor
  · intro h0
    rw [List.length_eq_zero_iff] at h0
    simpa [h0] using hu
  · intro hp
    rw [hpf _ _ hp hu]
    rfl

end Chaitin
