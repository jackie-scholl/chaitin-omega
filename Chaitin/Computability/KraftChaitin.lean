import Mathlib.Algebra.Order.Floor.Div
import Chaitin.Computability.Random
import Chaitin.Computability.Evaln

/-!
# Kraft–Chaitin

`req i = some (d, y)` asks for a program of length about `d` with output `y`. If the requests
are primitive recursive (indexed by any `Primcodable` type) and `∑ 2^{-dᵢ} ≤ 1`, then a partial
computable machine `C` with prefix-free domain has `K_C(y) ≤ d + 1` for every request
(`exists_kraftChaitin_machine`), so `K_M(y) ≤ d + c` for every `IsOptimal M`
(`IsOptimal.kraft_chaitin`). The same holds for a c.e. set of requests `(d, y)` of total
weight at most `1` (`exists_kraftChaitin_machine_re`, `IsOptimal.kraft_chaitin_re`): each
request is issued at the first stage at which the set's enumeration lists it. Computable
requests are a c.e. set of at most their weight (`exists_kraftChaitin_machine_computable`,
`IsOptimal.kraft_chaitin_computable`).

The construction spends one bit of slack. Request `i` gets the codeword `codeword req i`: the
`(dᵢ + 1)`-bit numeral of `⌈Sᵢ 2^{dᵢ+1}⌉`, where `Sᵢ = ∑_{j<i} 2^{-dⱼ}` (`reqMass req i`, a
real number). Its dyadic interval lies inside `[Sᵢ, Sᵢ₊₁)`, and these intervals are
disjoint, so no codeword is a prefix of another (`codeword_prefix`). The machine `kcMachine`
searches for the request whose codeword is its input.
-/

open scoped ENNReal

namespace Chaitin.Random

open Chaitin

/-! ## Codewords -/

section Requests

variable (req : ℕ → Option (ℕ × ℕ))

/-- The length asked for by request `i` (`0` if there is none). -/
private def reqLen (i : ℕ) : ℕ := ((req i).map Prod.fst).getD 0

private theorem reqLen_of_eq_some {i d y : ℕ} (hi : req i = some (d, y)) : reqLen req i = d := by
  simp [reqLen, hi]

/-- The weight `2^{-d}` of request `i`. -/
private noncomputable def reqWt (i : ℕ) : ℝ :=
  if (req i).isSome then (2 : ℝ)⁻¹ ^ reqLen req i else 0

/-- The weight of the requests before `i`. -/
private noncomputable def reqMass (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, reqWt req j

/-- A common denominator exponent for the requests up to `i`. -/
private def commonExp (i : ℕ) : ℕ := reqLen req i + 1 + ((List.range i).map (reqLen req)).sum

/-- `2^{commonExp i} · Sᵢ`. -/
private def scaledMass (i : ℕ) : ℕ :=
  ((List.range i).map fun j =>
    bif (req j).isSome then 2 ^ (commonExp req i - reqLen req j) else 0).sum

/-- `⌈Sᵢ 2^{dᵢ+1}⌉`. -/
private def codeVal (i : ℕ) : ℕ :=
  scaledMass req i ⌈/⌉ 2 ^ (commonExp req i - (reqLen req i + 1))

/-- The codeword of request `i`. -/
private def codeword (i : ℕ) : List Bool := numeral (reqLen req i + 1) (codeVal req i)

private theorem length_codeword (i : ℕ) : (codeword req i).length = reqLen req i + 1 :=
  length_numeral _ _

private theorem reqWt_nonneg (i : ℕ) : 0 ≤ reqWt req i := by unfold reqWt; split <;> positivity

private theorem reqMass_mono {i j : ℕ} (h : i ≤ j) : reqMass req i ≤ reqMass req j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun k _ _ => reqWt_nonneg req k

private theorem reqMass_succ (i : ℕ) : reqMass req (i + 1) = reqMass req i + reqWt req i :=
  Finset.sum_range_succ _ _

private theorem ofReal_reqWt (i : ℕ) :
    ENNReal.ofReal (reqWt req i) = (req i).elim 0 fun p => 2⁻¹ ^ p.1 := by
  unfold reqWt reqLen
  rcases req i with _ | ⟨d, y⟩
  · simp
  · simp only [Option.isSome_some, ↓reduceIte, Option.map_some, Option.getD_some,
      Option.elim_some]
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num

/-- The hypothesis of `kraft_chaitin` bounds the real partial sums. -/
private theorem reqMass_le_one (h : ∑' i, (req i).elim 0 (fun p => (2⁻¹ : ℝ≥0∞) ^ p.1) ≤ 1)
    (n : ℕ) :
    reqMass req n ≤ 1 := by
  refine ENNReal.ofReal_le_one.1 ?_
  rw [reqMass, ENNReal.ofReal_sum_of_nonneg fun i _ => reqWt_nonneg req i]
  simp only [ofReal_reqWt]
  exact (sum_le_tsum _).trans h

private theorem reqLen_le_commonExp {i j : ℕ} (h : j < i) : reqLen req j ≤ commonExp req i := by
  have : reqLen req j ≤ ((List.range i).map (reqLen req)).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨j, List.mem_range.2 h, rfl⟩)
  unfold commonExp; omega

private theorem le_commonExp (i : ℕ) : reqLen req i + 1 ≤ commonExp req i := by
  unfold commonExp; omega

private theorem scaledMass_cast (i : ℕ) : (scaledMass req i : ℝ) =
    2 ^ commonExp req i * reqMass req i := by
  rw [scaledMass, Nat.cast_list_sum, List.map_map, reqMass, Finset.mul_sum, ← List.sum_toFinset _
    (List.nodup_range), List.toFinset_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := reqLen_le_commonExp req (Finset.mem_range.1 hj)
  simp only [Function.comp_apply, reqWt]
  cases (req j).isSome
  · simp
  · simp only [Bool.cond_true, Nat.cast_pow, Nat.cast_ofNat, ite_true]
    rw [inv_pow, pow_sub₀ _ two_ne_zero hj']

/-- `codeVal` is `⌈Sᵢ 2^{dᵢ+1}⌉`. -/
private theorem codeVal_bounds (i : ℕ) :
    reqMass req i * 2 ^ (reqLen req i + 1) ≤ codeVal req i ∧
      (codeVal req i : ℝ) < reqMass req i * 2 ^ (reqLen req i + 1) + 1 := by
  set l := reqLen req i + 1
  set E := commonExp req i
  set K := 2 ^ (E - l) with hK
  have hK1 : 1 ≤ K := Nat.one_le_two_pow
  have h1 : scaledMass req i ≤ codeVal req i * K :=
    mul_comm K _ ▸ (ceilDiv_le_iff_le_mul hK1).1 le_rfl
  have h2 : codeVal req i * K < scaledMass req i + K :=
    (Nat.div_mul_le_self (scaledMass req i + K - 1) K).trans_lt (by omega)
  have hE : (2 : ℝ) ^ E = (K : ℝ) * 2 ^ l := by
    rw [hK, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel (le_commonExp req i)]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hN := scaledMass_cast req i
  constructor
  · refine le_of_mul_le_mul_right ?_ hKpos
    have : (scaledMass req i : ℝ) ≤ codeVal req i * K := by exact_mod_cast h1
    rw [hN, hE] at this
    linarith
  · refine lt_of_mul_lt_mul_right ?_ hKpos.le
    have : (codeVal req i : ℝ) * K < scaledMass req i + K := by exact_mod_cast h2
    rw [hN, hE] at this
    linarith

private theorem codeVal_succ_le {i d y : ℕ} (hi : req i = some (d, y)) :
    (codeVal req i : ℝ) + 1 ≤ reqMass req (i + 1) * 2 ^ (d + 1) := by
  have hd := reqLen_of_eq_some req hi
  have hw : reqWt req i = (2 : ℝ)⁻¹ ^ d := by simp [reqWt, hi, hd]
  have := (codeVal_bounds req i).2
  rw [hd] at this
  rw [reqMass_succ, hw, add_mul, show (2 : ℝ)⁻¹ ^ d * 2 ^ (d + 1) = 2 by
    rw [pow_succ, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]]
  linarith

private theorem val_codeword {i d y : ℕ} (hS : ∀ n, reqMass req n ≤ 1) (hi : req i = some (d, y)) :
    val (codeword req i) = codeVal req i := by
  rw [codeword, val_numeral, reqLen_of_eq_some req hi]
  refine Nat.mod_eq_of_lt ?_
  have h1 := codeVal_succ_le req hi
  have h2 := hS (i + 1)
  have : (codeVal req i : ℝ) + 1 ≤ 2 ^ (d + 1) := by
    calc _ ≤ reqMass req (i + 1) * 2 ^ (d + 1) := h1
      _ ≤ 1 * 2 ^ (d + 1) := by gcongr
      _ = _ := one_mul _
  exact_mod_cast (by linarith : (codeVal req i : ℝ) < 2 ^ (d + 1))

/-- For `i < j`: `(Aᵢ + 1) 2^m ≤ Sᵢ₊₁ 2^{lᵢ} 2^m ≤ Sⱼ 2^{lⱼ} ≤ Aⱼ` when `lⱼ = lᵢ + m`, so the
codeword of `j` is past the dyadic interval of the codeword of `i`. -/
private theorem codeVal_succ_mul_le {i j di dj yi : ℕ} (hi : req i = some (di, yi))
    (hdj : reqLen req j = dj) (hl : i < j) {m : ℕ} (hlen : di + 1 + m = dj + 1) :
    ((codeVal req i : ℝ) + 1) * 2 ^ m ≤ codeVal req j := by
  have hX : (2 : ℝ) ^ (dj + 1) = 2 ^ (di + 1) * 2 ^ m := by rw [← pow_add, hlen]
  calc _ ≤ reqMass req (i + 1) * 2 ^ (di + 1) * 2 ^ m := by
        gcongr; exact codeVal_succ_le req hi
    _ ≤ reqMass req j * 2 ^ (dj + 1) := by
        rw [hX, ← mul_assoc]; gcongr; exact reqMass_mono req hl
    _ ≤ codeVal req j := hdj ▸ (codeVal_bounds req j).1

/-- For `j < i`: `Aⱼ + 1 ≤ Sⱼ₊₁ 2^{lⱼ} ≤ Sᵢ 2^{lᵢ} 2^m ≤ Aᵢ 2^m` when `lⱼ = lᵢ + m`, so the
codeword of `j` is before the dyadic interval of the codeword of `i`. -/
private theorem codeVal_succ_le_mul {i j di dj yj : ℕ} (hdi : reqLen req i = di)
    (hj : req j = some (dj, yj)) (hl : j < i) {m : ℕ} (hlen : di + 1 + m = dj + 1) :
    (codeVal req j : ℝ) + 1 ≤ codeVal req i * 2 ^ m := by
  have hX : (2 : ℝ) ^ (dj + 1) = 2 ^ (di + 1) * 2 ^ m := by rw [← pow_add, hlen]
  calc _ ≤ reqMass req (j + 1) * 2 ^ (dj + 1) := codeVal_succ_le req hj
    _ ≤ reqMass req i * 2 ^ (di + 1) * 2 ^ m := by
        rw [hX, ← mul_assoc]; gcongr; exact reqMass_mono req hl
    _ ≤ codeVal req i * 2 ^ m := by gcongr; exact hdi ▸ (codeVal_bounds req i).1

/-- No codeword is a prefix of the codeword of another request. -/
private theorem codeword_prefix (hS : ∀ n, reqMass req n ≤ 1) {i j di dj yi yj : ℕ}
    (hi : req i = some (di, yi))
    (hj : req j = some (dj, yj)) {v : List Bool}
    (h : codeword req i ++ v = codeword req j) : i = j := by
  by_contra hne
  have hdi := reqLen_of_eq_some req hi
  have hdj := reqLen_of_eq_some req hj
  have hlen := congrArg List.length h
  rw [List.length_append, length_codeword, length_codeword, hdi, hdj] at hlen
  obtain ⟨hlo, hhi⟩ := val_append_mem (codeword req i) v
  rw [h, val_codeword req hS hi, val_codeword req hS hj] at hlo hhi
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have := codeVal_succ_mul_le req hi hdj hl hlen
    have : (codeVal req j : ℝ) < (codeVal req i + 1) * 2 ^ v.length := by exact_mod_cast hhi
    linarith
  · have := codeVal_succ_le_mul req hdi hj hl hlen
    have : (codeVal req i : ℝ) * 2 ^ v.length ≤ codeVal req j := by exact_mod_cast hlo
    linarith

/-! ## The machine -/

/-- Search for the request whose codeword is `x`, and output its value. -/
private noncomputable def kcMachine (x : List Bool) : Part ℕ :=
  (rfindB (fun x i => (req i).isSome && decide (codeword req i = x)) x).map
    fun i => ((req i).map Prod.snd).getD 0

private theorem mem_kcMachine (hS : ∀ n, reqMass req n ≤ 1) {i d y : ℕ} (hi : req i = some (d, y)) :
    y ∈ kcMachine req (codeword req i) := by
  obtain ⟨k, hk, hspec⟩ := exists_mem_rfindB
    (b := fun x k => (req k).isSome && decide (codeword req k = x)) (a := codeword req i) (i := i)
    (by simp [hi])
  simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at hspec
  obtain ⟨⟨⟨dk, yk⟩, hk'⟩, hcw⟩ := hspec
  obtain rfl := codeword_prefix req hS hk' hi (v := []) (by simpa using hcw)
  rw [hi] at hk'
  cases hk'
  exact Part.mem_map_iff _ |>.2 ⟨k, hk, by simp [hi]⟩

private theorem kcMachine_dom {x : List Bool} (h : (kcMachine req x).Dom) :
    ∃ i d y, req i = some (d, y) ∧ codeword req i = x := by
  obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 ((Part.map_Dom _ _).mp h)
  have hspec := rfindB_spec hk
  simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at hspec
  obtain ⟨⟨⟨d, y⟩, hk'⟩, hcw⟩ := hspec
  exact ⟨k, d, y, hk', hcw⟩

private theorem kcMachine_prefixFree (hS : ∀ n, reqMass req n ≤ 1) :
    PrefixFree fun x => (kcMachine req x).Dom := by
  intro u v hu huv
  obtain ⟨i, di, yi, hi, rfl⟩ := kcMachine_dom req hu
  obtain ⟨j, dj, yj, hj, hcw⟩ := kcMachine_dom req huv
  obtain rfl := codeword_prefix req hS hi hj hcw.symm
  simpa using hcw

section Computability

variable {req}
variable (hreq : Primrec req)
include hreq

private theorem reqLen_primrec : Primrec (reqLen req) :=
  Primrec.option_getD.comp (Primrec.option_map hreq (Primrec.fst.comp Primrec.snd).to₂)
    (Primrec.const 0)

private theorem commonExp_primrec : Primrec (commonExp req) :=
  Primrec.nat_add.comp (Primrec.succ.comp (reqLen_primrec hreq))
    (Primrec.list_sum (Primrec.list_map Primrec.list_range ((reqLen_primrec hreq).comp
      Primrec.snd).to₂))

private theorem scaledMass_primrec : Primrec (scaledMass req) :=
  Primrec.list_sum (Primrec.list_map Primrec.list_range
    (Primrec.cond (Primrec.option_isSome.comp (hreq.comp Primrec.snd))
      (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_sub.comp
        ((commonExp_primrec hreq).comp Primrec.fst) ((reqLen_primrec hreq).comp Primrec.snd)))
      (Primrec.const 0)).to₂)

private theorem codeword_primrec : Primrec (codeword req) := by
  have hK := Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_sub.comp (commonExp_primrec hreq)
    (Primrec.succ.comp (reqLen_primrec hreq)))
  exact numeral_primrec.comp (Primrec.succ.comp (reqLen_primrec hreq))
    (Primrec.nat_div.comp (Primrec.nat_sub.comp (Primrec.nat_add.comp (scaledMass_primrec hreq) hK)
      (Primrec.const 1)) hK)

private theorem kcMachine_partrec : Partrec (kcMachine req) := by
  refine Partrec.map (rfindB_partrec ?_) ?_
  · exact (Primrec.and.comp (Primrec.option_isSome.comp (hreq.comp Primrec.snd))
      (Primrec.eq.comp ((codeword_primrec hreq).comp Primrec.snd) Primrec.fst).decide).to_comp
  · exact (Primrec.option_getD.comp (Primrec.option_map (hreq.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd).to₂) (Primrec.const 0)).to_comp.to₂

end Computability

end Requests

/-- The Kraft–Chaitin machine for requests indexed by `ℕ`. -/
private theorem exists_kraftChaitin_machine_nat {req : ℕ → Option (ℕ × ℕ)} (hreq : Primrec req)
    (hW : ∑' i, (req i).elim 0 (fun p => (2⁻¹ : ℝ≥0∞) ^ p.1) ≤ 1) :
    ∃ C : List Bool →. ℕ, Partrec C ∧ PrefixFree (fun x => (C x).Dom) ∧
      ∀ i d y, req i = some (d, y) → K C y ≤ (d + 1 : ℕ) := by
  have hS := reqMass_le_one req hW
  refine ⟨kcMachine req, kcMachine_partrec hreq, kcMachine_prefixFree req hS, fun i d y hi => ?_⟩
  refine (K_le_length (mem_kcMachine req hS hi)).trans ?_
  rw [length_codeword, reqLen_of_eq_some req hi]

/-- **The Kraft–Chaitin machine.** Primitive recursive requests `(d, y)` of total weight at
most `1` are met, each with a program of length `d + 1`, by a partial computable machine with
prefix-free domain. A primitive recursive `req` is no loss over a computable or c.e. list of
requests: `exists_kraftChaitin_machine_re` takes a c.e. set and lists its elements with a
primitive recursive `req` (`reqRE`), padding with `none`. -/
theorem exists_kraftChaitin_machine {ι : Type*} [Primcodable ι] {req : ι → Option (ℕ × ℕ)}
    (hreq : Primrec req) (hW : ∑' i, (req i).elim 0 (fun p => (2⁻¹ : ℝ≥0∞) ^ p.1) ≤ 1) :
    ∃ C : List Bool →. ℕ, Partrec C ∧ PrefixFree (fun x => (C x).Dom) ∧
      ∀ i d y, req i = some (d, y) → K C y ≤ (d + 1 : ℕ) := by
  let req' : ℕ → Option (ℕ × ℕ) := fun n => (Encodable.decode₂ ι n).bind req
  have hW' : ∑' n, (req' n).elim 0 (fun p => (2⁻¹ : ℝ≥0∞) ^ p.1) ≤ 1 := by
    rw [← Function.Injective.tsum_eq (Encodable.encode_injective (α := ι))
      (f := fun n => (req' n).elim 0 fun p => (2⁻¹ : ℝ≥0∞) ^ p.1)]
    · simpa [req', Encodable.encodek₂] using hW
    · intro n hn
      rcases hd : Encodable.decode₂ ι n with _ | i
      · simp [req', hd] at hn
      · exact ⟨i, Encodable.mem_decode₂.1 hd⟩
  obtain ⟨C, hC, hpf, hK⟩ := exists_kraftChaitin_machine_nat
    (Primrec.option_bind Primrec.decode₂ (hreq.comp Primrec.snd).to₂) hW'
  exact ⟨C, hC, hpf, fun i d y hi => hK (Encodable.encode i) d y (by simp [hi])⟩

/-- **Kraft–Chaitin** for an optimal machine `M`: primitive recursive requests of total weight
at most `1` are met by `M` up to a constant (`exists_kraftChaitin_machine` and invariance). -/
theorem IsOptimal.kraft_chaitin {M : List Bool →. ℕ} (hM : IsOptimal M)
    {ι : Type*} [Primcodable ι] {req : ι → Option (ℕ × ℕ)} (hreq : Primrec req)
    (hW : ∑' i, (req i).elim 0 (fun p => (2⁻¹ : ℝ≥0∞) ^ p.1) ≤ 1) :
    ∃ c : ℕ, ∀ i d y, req i = some (d, y) → K M y ≤ (d + c : ℕ) := by
  obtain ⟨C, hC, hpf, hK⟩ := exists_kraftChaitin_machine hreq hW
  obtain ⟨c, hc⟩ := hM.invariance C hC hpf
  refine ⟨1 + c, fun i d y hi => ?_⟩
  calc K M y ≤ K C y + c := hc y
    _ ≤ (d + 1 : ℕ) + c := by gcongr; exact hK i d y hi
    _ = _ := by push_cast; ring

/-! ## A c.e. set of requests -/

section RE

variable {W : ℕ × ℕ → Prop} (hW : REPred W)

/-- Stage `s` is the first at which the enumeration of `W` lists `p`. -/
private noncomputable def firstAt (p : ℕ × ℕ) (s : ℕ) : Bool :=
  enumAt hW s p && (List.range s).all fun t => !enumAt hW t p

/-- Request `p` at the first stage at which `W` lists it. -/
private noncomputable def reqRE (q : (ℕ × ℕ) × ℕ) : Option (ℕ × ℕ) :=
  bif firstAt hW q.1 q.2 then some q.1 else none

private theorem firstAt_iff {p : ℕ × ℕ} {s : ℕ} : firstAt hW p s = true ↔
    enumAt hW s p = true ∧ ∀ t < s, enumAt hW t p = false := by
  simp [firstAt]

private theorem firstAt_unique {p : ℕ × ℕ} {s s' : ℕ} (h : firstAt hW p s = true)
    (h' : firstAt hW p s' = true) : s = s' := by
  rw [firstAt_iff] at h h'
  rcases lt_trichotomy s s' with hl | rfl | hl
  · simp [h'.2 s hl] at h
  · rfl
  · simp [h.2 s' hl] at h'

private theorem mem_of_firstAt {p : ℕ × ℕ} {s : ℕ} (h : firstAt hW p s = true) : W p :=
  enumAt_sound hW ((firstAt_iff hW).1 h).1

private theorem exists_firstAt {p : ℕ × ℕ} (h : W p) : ∃ s, firstAt hW p s = true := by
  classical
  have hex := enumAt_complete hW h
  exact ⟨Nat.find hex, (firstAt_iff hW).2 ⟨Nat.find_spec hex, fun t ht => by
    simpa using Nat.find_min hex ht⟩⟩

private theorem reqRE_primrec : Primrec (reqRE hW) := by
  have he := enumAt_primrec hW
  refine Primrec.cond
    (Primrec.and.comp (he.comp Primrec.snd Primrec.fst)
    (Primrec.list_all (Primrec.list_range.comp Primrec.snd) (Primrec.not.comp
      (he.comp Primrec.snd (Primrec.fst.comp Primrec.fst))).to₂))
    (Primrec.option_some.comp Primrec.fst) (Primrec.const none)

open Classical in
private theorem tsum_reqRE (hwt : ∑' p, (if W p then (2⁻¹ : ℝ≥0∞) ^ p.1 else 0) ≤ 1) :
    ∑' q, (reqRE hW q).elim 0 (fun p => (2⁻¹ : ℝ≥0∞) ^ p.1) ≤ 1 := by
  refine le_trans (le_of_eq ?_) hwt
  rw [tsum_prod']
  refine tsum_congr fun p => ?_
  by_cases hp : W p
  · obtain ⟨s, hs⟩ := exists_firstAt hW hp
    rw [tsum_eq_single s]
    · simp [reqRE, hs, hp]
    · intro t ht
      have : firstAt hW p t = false := by
        by_contra h
        exact ht (firstAt_unique hW (by simpa using h) hs)
      simp [reqRE, this]
  · have : ∀ s, firstAt hW p s = false := fun s => by
      by_contra h
      exact hp (mem_of_firstAt hW (by simpa using h))
    simp [reqRE, this, hp]

end RE

open Classical in
/-- **Kraft–Chaitin for a c.e. set of requests.** If `W` is a c.e. set of pairs `(d, y)` with
`∑_{(d, y) ∈ W} 2^{-d} ≤ 1`, then `K_M(y) ≤ d + c` for every `(d, y) ∈ W`. -/
theorem IsOptimal.kraft_chaitin_re {M : List Bool →. ℕ} (hM : IsOptimal M)
    {W : ℕ × ℕ → Prop} (hW : REPred W)
    (hwt : ∑' p, (if W p then (2⁻¹ : ℝ≥0∞) ^ p.1 else 0) ≤ 1) :
    ∃ c : ℕ, ∀ d y, W (d, y) → K M y ≤ (d + c : ℕ) := by
  obtain ⟨c, hc⟩ := hM.kraft_chaitin (reqRE_primrec hW) (tsum_reqRE hW hwt)
  refine ⟨c, fun d y h => ?_⟩
  obtain ⟨s, hs⟩ := exists_firstAt hW h
  exact hc ((d, y), s) d y (by simp [reqRE, hs])

open Classical in
/-- **The Kraft–Chaitin machine for a c.e. set of requests.** -/
theorem exists_kraftChaitin_machine_re {W : ℕ × ℕ → Prop} (hW : REPred W)
    (hwt : ∑' p, (if W p then (2⁻¹ : ℝ≥0∞) ^ p.1 else 0) ≤ 1) :
    ∃ C : List Bool →. ℕ, Partrec C ∧ PrefixFree (fun x => (C x).Dom) ∧
      ∀ d y, W (d, y) → K C y ≤ (d + 1 : ℕ) := by
  obtain ⟨C, hC, hpf, hK⟩ := exists_kraftChaitin_machine (reqRE_primrec hW) (tsum_reqRE hW hwt)
  refine ⟨C, hC, hpf, fun d y h => ?_⟩
  obtain ⟨s, hs⟩ := exists_firstAt hW h
  exact hK ((d, y), s) d y (by simp [reqRE, hs])

/-! ## Computable requests -/

section Computable

variable {ι : Type*} [Primcodable ι] {req : ι → Option (ℕ × ℕ)}

private theorem range_re (hreq : Computable req) : REPred fun p => ∃ i, req i = some p := by
  let b : ℕ × ℕ → ℕ → Bool := fun p n => decide ((Encodable.decode (α := ι) n).bind req = some p)
  have hg : Computable fun n : ℕ => (Encodable.decode (α := ι) n).bind req :=
    Computable.option_bind Computable.decode (hreq.comp Computable.snd).to₂
  have he : Computable₂ fun a b : Option (ℕ × ℕ) => decide (a = b) :=
    (Primrec.eq.comp Primrec.fst Primrec.snd).decide.to_comp.to₂
  have hb : Computable₂ b :=
    (he.comp (hg.comp Computable.snd) (Computable.option_some.comp Computable.fst)).to₂
  refine (rfindB_partrec hb).dom_re.of_eq fun p => ⟨fun h => ?_, fun ⟨i, hi⟩ => ?_⟩
  · obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 h
    have := rfindB_spec hk
    simp only [b, decide_eq_true_eq, Option.bind_eq_some_iff] at this
    obtain ⟨i, -, hi⟩ := this
    exact ⟨i, hi⟩
  · obtain ⟨k, hk, -⟩ := exists_mem_rfindB (b := b) (a := p) (i := Encodable.encode i)
      (by simp [b, Encodable.encodek, hi])
    exact Part.dom_iff_mem.2 ⟨k, hk⟩

omit [Primcodable ι] in
open Classical in
/-- The weight of the set of requests is at most the weight of the list. -/
private theorem tsum_range_le (f : ℕ × ℕ → ℝ≥0∞) :
    ∑' p, (if ∃ i, req i = some p then f p else 0) ≤ ∑' i, (req i).elim 0 f := by
  calc ∑' p, (if ∃ i, req i = some p then f p else 0)
      ≤ ∑' p, ∑' i, (if req i = some p then f p else 0) := by
        refine tsum_le_tsum fun p => ?_
        split
        · next h =>
          obtain ⟨i, hi⟩ := h
          exact le_of_eq_of_le (by simp [hi]) (le_tsum _ i)
        · exact zero_le
    _ = ∑' i, ∑' p, (if req i = some p then f p else 0) := tsum_comm
    _ = ∑' i, (req i).elim 0 f := by
        refine tsum_congr fun i => ?_
        rcases hi : req i with _ | q
        · simp
        · rw [tsum_eq_single q fun p hp => by simp [Ne.symm hp]]
          simp

/-- **The Kraft–Chaitin machine for computable requests.** -/
theorem exists_kraftChaitin_machine_computable (hreq : Computable req)
    (hW : ∑' i, (req i).elim 0 (fun p => (2⁻¹ : ℝ≥0∞) ^ p.1) ≤ 1) :
    ∃ C : List Bool →. ℕ, Partrec C ∧ PrefixFree (fun x => (C x).Dom) ∧
      ∀ i d y, req i = some (d, y) → K C y ≤ (d + 1 : ℕ) := by
  classical
  obtain ⟨C, hC, hpf, hK⟩ := exists_kraftChaitin_machine_re (range_re hreq)
    ((tsum_range_le _).trans hW)
  exact ⟨C, hC, hpf, fun i d y hi => hK d y ⟨i, hi⟩⟩

/-- **Kraft–Chaitin for computable requests**, for an optimal machine `M`. -/
theorem IsOptimal.kraft_chaitin_computable {M : List Bool →. ℕ} (hM : IsOptimal M)
    (hreq : Computable req) (hW : ∑' i, (req i).elim 0 (fun p => (2⁻¹ : ℝ≥0∞) ^ p.1) ≤ 1) :
    ∃ c : ℕ, ∀ i d y, req i = some (d, y) → K M y ≤ (d + c : ℕ) := by
  classical
  obtain ⟨c, hc⟩ := hM.kraft_chaitin_re (range_re hreq) ((tsum_range_le _).trans hW)
  exact ⟨c, fun i d y hi => hc d y ⟨i, hi⟩⟩

end Computable

end Chaitin.Random
