module

public import Chaitin.Computability.Evaln
public import Chaitin.Computability.Kraft
public import Chaitin.Computability.Words

/-!
# Searching the domain of a partial computable machine

For a partial computable `C : List Bool →. ℕ`, `search` finds, by dovetailing over
`boundedEval`, some extension `p ++ u` of a prefix `p` on which `C` halts, and returns
`u.length`. A prefix `p` is passed as the number `prefixNum p`
(`Chaitin.Computability.Words`).

When the domain of `C` is prefix-free, the search on `p` returns `0` exactly when `C` halts on
`p` itself (`exists_domSearch`). This is the test that lets a universal machine read its input
one bit at a time and stop exactly at the end of a word in the domain of `C`.
-/

@[expose] public section

namespace Chaitin

open InformationTheory (IsPrefixFree)

open Encodable (encode encodek)

/-! ## The search -/

variable {C : List Bool →. ℕ} (hC : Partrec C)

/-- Try the pair `(u, k)` coded by `n`: if `C` halts on `prefixOfNum N ++ u` within `k` steps,
return `u.length`. -/
noncomputable def searchStep (N n : ℕ) : Option ℕ :=
  (Encodable.decode (α := List Bool × ℕ) n).bind fun uk =>
    (boundedEval hC uk.2 (prefixOfNum N ++ uk.1)).map fun _ => uk.1.length

/-- The first success of `searchStep` in the order of `n`. -/
noncomputable def search (N : ℕ) : Part ℕ := Nat.rfindOpt (searchStep hC N)

include hC

theorem searchStep_primrec : Primrec₂ (searchStep hC) := by
  unfold searchStep; primrec

theorem search_partrec : Partrec (search hC) := Partrec.rfindOpt (searchStep_primrec hC).to_comp

theorem mem_searchStep {N n m : ℕ} (hm : m ∈ searchStep hC N n) :
    ∃ u, m = u.length ∧ (C (prefixOfNum N ++ u)).Dom := by
  simp only [searchStep, Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
  obtain ⟨⟨u, k⟩, _, x, hx, rfl⟩ := hm
  exact ⟨u, rfl, Part.dom_iff_mem.2 ⟨x, boundedEval_sound hC hx⟩⟩

theorem search_dom (N : ℕ) : (search hC N).Dom ↔ ∃ u, (C (prefixOfNum N ++ u)).Dom := by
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

theorem mem_search {N m : ℕ} (hm : m ∈ search hC N) :
    ∃ u, m = u.length ∧ (C (prefixOfNum N ++ u)).Dom := by
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hm
  exact mem_searchStep hC hn

omit hC

/-- `s` is a domain search for `C`: it is defined on `N` when some extension of `prefixOfNum N`
is in the domain of `C`, and returns `0` exactly when `prefixOfNum N` itself is. -/
structure DomSearch (C : List Bool →. ℕ) (s : ℕ →. ℕ) : Prop where
  dom : ∀ N, (s N).Dom ↔ ∃ u, (C (prefixOfNum N ++ u)).Dom
  zero : ∀ N m, m ∈ s N → (m = 0 ↔ (C (prefixOfNum N)).Dom)

/-- **The domain search.** A partial computable `C` with a prefix-free domain has a partial
computable domain search: it returns the length of some extension of `prefixOfNum N` in the domain,
which is `0` only for `prefixOfNum N` itself. -/
theorem exists_domSearch {C : List Bool →. ℕ} (hC : Partrec C)
    (hpf : IsPrefixFree {x | (C x).Dom}) :
    ∃ s : ℕ →. ℕ, Partrec s ∧ DomSearch C s := by
  refine ⟨search hC, search_partrec hC, search_dom hC, fun N m hm => ?_⟩
  obtain ⟨u, rfl, hu⟩ := mem_search hC hm
  constructor
  · intro h0
    rw [List.length_eq_zero_iff] at h0
    simpa [h0] using hu
  · intro hp
    rw [isPrefixFree_iff.1 hpf _ _ hp hu]
    rfl

end Chaitin
