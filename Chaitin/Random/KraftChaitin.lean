import Chaitin.Random.Defs
import Chaitin.Random.Primcodable

/-!
# Kraft–Chaitin

`req i = some (d, y)` asks for a program of length about `d` with output `y`. If the requests
are primitive recursive and `∑ 2^{-dᵢ} ≤ 1`, then `K_U(y) ≤ d + c` for every request
(`kraft_chaitin`).

The construction spends one bit of slack. Request `i` gets the codeword `cw req i`: the
`(dᵢ + 1)`-bit numeral of `⌈Sᵢ 2^{dᵢ+1}⌉`, where `Sᵢ = ∑_{j<i} 2^{-dⱼ}` (`reqMass req i`, a
real number). Its dyadic interval lies inside `[Sᵢ, Sᵢ₊₁)`, and these intervals are
disjoint, so no codeword is a prefix of another (`cw_prefix`). The machine `kcM` searches for
the request whose codeword is its input.
-/

open scoped ENNReal

namespace Chaitin.Random

open Chaitin Chaitin.Universal

/-! ## Numerals -/

/-- The `l`-bit numeral of `t`, most significant bit first. -/
def numeral (l t : ℕ) : Word := (List.range l).reverse.map fun k => decide (t / 2 ^ k % 2 = 1)

theorem length_numeral (l t : ℕ) : (numeral l t).length = l := by simp [numeral]

theorem foldl_val (w : Word) (a : ℕ) :
    w.foldl (fun a b => 2 * a + b.toNat) a = a * 2 ^ w.length + val w := by
  induction w generalizing a with
  | nil => simp [val]
  | cons b w ih =>
    simp only [List.foldl_cons, val, List.length_cons]
    rw [ih, ih (2 * 0 + b.toNat)]
    ring

theorem val_append (u v : Word) : val (u ++ v) = val u * 2 ^ v.length + val v := by
  rw [val, List.foldl_append, foldl_val]; rfl

theorem val_cons (b : Bool) (w : Word) : val (b :: w) = b.toNat * 2 ^ w.length + val w := by
  rw [show b :: w = [b] ++ w from rfl, val_append]; simp [val]

theorem val_lt (w : Word) : val w < 2 ^ w.length := by
  induction w with
  | nil => simp [val]
  | cons b w ih =>
    rw [val_cons, List.length_cons, pow_succ]
    cases b <;> grind

theorem val_numeral (l t : ℕ) : val (numeral l t) = t % 2 ^ l := by
  induction l with
  | zero => simp [numeral, val, Nat.mod_one]
  | succ l ih =>
    have h : numeral (l + 1) t = decide (t / 2 ^ l % 2 = 1) :: numeral l t := by
      simp [numeral, List.range_succ]
    rw [h, val_cons, ih, length_numeral, Nat.mod_pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (t / 2 ^ l) with h2 | h2
    · simp [h2]
    · simp [h2]; ring

theorem numeral_primrec : Primrec₂ numeral :=
  Primrec.list_map (Primrec.list_reverse.comp (Primrec.list_range.comp Primrec.fst))
    (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp
      (Primrec.snd.comp Primrec.fst) (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd))
        (Primrec.const 2)) (Primrec.const 1)).decide.to₂

/-! ## Codewords -/

section Requests

variable (req : ℕ → Option (ℕ × ℕ))

/-- The length asked for by request `i` (`0` if there is none). -/
def reqLen (i : ℕ) : ℕ := ((req i).map Prod.fst).getD 0

/-- The weight `2^{-d}` of request `i`. -/
noncomputable def reqWt (i : ℕ) : ℝ := if (req i).isSome then (2 : ℝ)⁻¹ ^ reqLen req i else 0

/-- The weight of the requests before `i`. -/
noncomputable def reqMass (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, reqWt req j

/-- A common denominator exponent for the requests up to `i`. -/
def bigE (i : ℕ) : ℕ := reqLen req i + 1 + ((List.range i).map (reqLen req)).sum

/-- `2^{bigE i} · Sᵢ`. -/
def numN (i : ℕ) : ℕ :=
  ((List.range i).map fun j => bif (req j).isSome then 2 ^ (bigE req i - reqLen req j) else 0).sum

/-- `⌈Sᵢ 2^{dᵢ+1}⌉`. -/
def codeT (i : ℕ) : ℕ :=
  (numN req i + 2 ^ (bigE req i - (reqLen req i + 1)) - 1) / 2 ^ (bigE req i - (reqLen req i + 1))

/-- The codeword of request `i`. -/
def cw (i : ℕ) : Word := numeral (reqLen req i + 1) (codeT req i)

theorem length_cw (i : ℕ) : (cw req i).length = reqLen req i + 1 := length_numeral _ _

theorem reqWt_nonneg (i : ℕ) : 0 ≤ reqWt req i := by unfold reqWt; split <;> positivity

theorem reqMass_mono {i j : ℕ} (h : i ≤ j) : reqMass req i ≤ reqMass req j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun k _ _ => reqWt_nonneg req k

theorem reqMass_succ (i : ℕ) : reqMass req (i + 1) = reqMass req i + reqWt req i :=
  Finset.sum_range_succ _ _

theorem ofReal_reqWt (i : ℕ) :
    ENNReal.ofReal (reqWt req i) = (req i).elim 0 fun p => 2⁻¹ ^ p.1 := by
  unfold reqWt reqLen
  rcases req i with _ | ⟨d, y⟩
  · simp
  · simp only [Option.isSome_some, ↓reduceIte, Option.map_some, Option.getD_some,
      Option.elim_some]
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num

/-- The hypothesis of `kraft_chaitin` bounds the real partial sums. -/
theorem reqMass_le_one (h : ∑' i, (req i).elim 0 (fun p => (2⁻¹ : ℝ≥0∞) ^ p.1) ≤ 1) (n : ℕ) :
    reqMass req n ≤ 1 := by
  refine ENNReal.ofReal_le_one.1 ?_
  rw [reqMass, ENNReal.ofReal_sum_of_nonneg fun i _ => reqWt_nonneg req i]
  simp only [ofReal_reqWt]
  exact (sum_le_tsum _).trans h

theorem reqLen_le_bigE {i j : ℕ} (h : j < i) : reqLen req j ≤ bigE req i := by
  have : reqLen req j ≤ ((List.range i).map (reqLen req)).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨j, List.mem_range.2 h, rfl⟩)
  unfold bigE; omega

theorem le_bigE (i : ℕ) : reqLen req i + 1 ≤ bigE req i := by unfold bigE; omega

theorem numN_cast (i : ℕ) : (numN req i : ℝ) = 2 ^ bigE req i * reqMass req i := by
  rw [numN, Nat.cast_list_sum, List.map_map, reqMass, Finset.mul_sum, ← List.sum_toFinset _
    (List.nodup_range), List.toFinset_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := reqLen_le_bigE req (Finset.mem_range.1 hj)
  simp only [Function.comp_apply, reqWt]
  cases (req j).isSome
  · simp
  · simp only [Bool.cond_true, Nat.cast_pow, Nat.cast_ofNat, ite_true]
    rw [show bigE req i = (bigE req i - reqLen req j) + reqLen req j by omega, pow_add,
      Nat.add_sub_cancel, mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      one_pow, mul_one]

/-- `codeT` is `⌈Sᵢ 2^{dᵢ+1}⌉`. -/
theorem codeT_bounds (i : ℕ) :
    reqMass req i * 2 ^ (reqLen req i + 1) ≤ codeT req i ∧
      (codeT req i : ℝ) < reqMass req i * 2 ^ (reqLen req i + 1) + 1 := by
  set l := reqLen req i + 1
  set E := bigE req i
  set K := 2 ^ (E - l) with hK
  have hK1 : 1 ≤ K := Nat.one_le_two_pow
  have hdm := Nat.div_add_mod (numN req i + K - 1) K
  have hml := Nat.mod_lt (numN req i + K - 1) (by omega : K > 0)
  have key : codeT req i * K + (numN req i + K - 1) % K = numN req i + K - 1 := by
    simp only [codeT]; rw [← hK, mul_comm]; exact hdm
  have h1 : numN req i ≤ codeT req i * K := by
    generalize codeT req i * K = P at key ⊢; omega
  have h2 : codeT req i * K < numN req i + K := by
    generalize codeT req i * K = P at key ⊢; omega
  have hE : (2 : ℝ) ^ E = (K : ℝ) * 2 ^ l := by
    rw [hK, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel (le_bigE req i)]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hN := numN_cast req i
  constructor
  · have : (numN req i : ℝ) ≤ codeT req i * K := by exact_mod_cast h1
    rw [hN, hE] at this
    nlinarith
  · have : (codeT req i : ℝ) * K < numN req i + K := by exact_mod_cast h2
    rw [hN, hE] at this
    nlinarith

theorem codeT_succ_le {i d y : ℕ} (hi : req i = some (d, y)) :
    (codeT req i : ℝ) + 1 ≤ reqMass req (i + 1) * 2 ^ (d + 1) := by
  have hd : reqLen req i = d := by simp [reqLen, hi]
  have hw : reqWt req i = (2 : ℝ)⁻¹ ^ d := by simp [reqWt, hi, hd]
  have := (codeT_bounds req i).2
  rw [hd] at this
  rw [reqMass_succ, hw, add_mul, show (2 : ℝ)⁻¹ ^ d * 2 ^ (d + 1) = 2 by
    rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow,
      one_mul]]
  linarith

theorem val_cw {i d y : ℕ} (hS : ∀ n, reqMass req n ≤ 1) (hi : req i = some (d, y)) :
    val (cw req i) = codeT req i := by
  have hd : reqLen req i = d := by simp [reqLen, hi]
  rw [cw, val_numeral, hd]
  refine Nat.mod_eq_of_lt ?_
  have h1 := codeT_succ_le req hi
  have h2 := hS (i + 1)
  have : (codeT req i : ℝ) + 1 ≤ 2 ^ (d + 1) := by
    calc _ ≤ reqMass req (i + 1) * 2 ^ (d + 1) := h1
      _ ≤ 1 * 2 ^ (d + 1) := by gcongr
      _ = _ := one_mul _
  exact_mod_cast (by linarith : (codeT req i : ℝ) < 2 ^ (d + 1))

/-- No codeword is a prefix of the codeword of another request. -/
theorem cw_prefix (hS : ∀ n, reqMass req n ≤ 1) {i j di dj yi yj : ℕ} (hi : req i = some (di, yi))
    (hj : req j = some (dj, yj)) {v : Word} (h : cw req i ++ v = cw req j) : i = j := by
  by_contra hne
  have hdi : reqLen req i = di := by simp [reqLen, hi]
  have hdj : reqLen req j = dj := by simp [reqLen, hj]
  have hlen := congrArg List.length h
  rw [List.length_append, length_cw, length_cw, hdi, hdj] at hlen
  have hval := congrArg val h
  rw [val_append, val_cw req hS hi, val_cw req hS hj] at hval
  have hv := val_lt v
  set m := v.length
  set A := codeT req i
  set B := codeT req j
  have hX : (2 : ℝ) ^ (dj + 1) = 2 ^ (di + 1) * 2 ^ m := by rw [← pow_add, hlen]
  have hB : (B : ℝ) = A * 2 ^ m + val v := by exact_mod_cast hval.symm
  have hv' : (val v : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast hv
  have hv0 : (0 : ℝ) ≤ val v := Nat.cast_nonneg _
  have hXpos : (0 : ℝ) < 2 ^ m := by positivity
  have hP : (0 : ℝ) < 2 ^ (di + 1) := by positivity
  have hAi := (codeT_bounds req i).1
  have hAi' := codeT_succ_le req hi
  have hBj := (codeT_bounds req j).1
  have hBj' := codeT_succ_le req hj
  rw [hdi] at hAi
  rw [hdj] at hBj
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · -- `i < j`: `B ≥ S_j 2^{lj} ≥ S_{i+1} 2^{li} 2^m ≥ (A + 1) 2^m > B`
    have hmono := reqMass_mono req (show i + 1 ≤ j by omega)
    have : reqMass req (i + 1) * 2 ^ (di + 1) * 2 ^ m ≤ reqMass req j * 2 ^ (dj + 1) := by
      rw [hX, ← mul_assoc]; gcongr
    have : ((A : ℝ) + 1) * 2 ^ m ≤ reqMass req (i + 1) * 2 ^ (di + 1) * 2 ^ m := by gcongr
    nlinarith
  · -- `j < i`: `B + 1 ≤ S_{j+1} 2^{lj} ≤ S_i 2^{li} 2^m ≤ A 2^m ≤ B`
    have hmono := reqMass_mono req (show j + 1 ≤ i by omega)
    have : reqMass req (j + 1) * 2 ^ (dj + 1) ≤ reqMass req i * 2 ^ (di + 1) * 2 ^ m := by
      rw [hX, ← mul_assoc]; gcongr
    have : reqMass req i * 2 ^ (di + 1) * 2 ^ m ≤ (A : ℝ) * 2 ^ m := by gcongr
    nlinarith

/-! ## The machine -/

/-- Search for the request whose codeword is `x`, and output its value. -/
noncomputable def kcM (x : Word) : Part ℕ :=
  (Nat.rfind fun i => Part.some ((req i).isSome && decide (cw req i = x))).map
    fun i => ((req i).map Prod.snd).getD 0

theorem mem_kcM (hS : ∀ n, reqMass req n ≤ 1) {i d y : ℕ} (hi : req i = some (d, y)) :
    y ∈ kcM req (cw req i) := by
  have hdom : (Nat.rfind fun k => Part.some ((req k).isSome && decide (cw req k = cw req i))).Dom :=
    Nat.rfind_dom.2 ⟨i, by simp [hi], fun {_} _ => trivial⟩
  obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 hdom
  have hspec := (Part.mem_some_iff.1 (Nat.rfind_spec hk)).symm
  simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at hspec
  obtain ⟨⟨⟨dk, yk⟩, hk'⟩, hcw⟩ := hspec
  obtain rfl := cw_prefix req hS hk' hi (v := []) (by simpa using hcw)
  rw [hi] at hk'
  cases hk'
  exact Part.mem_map_iff _ |>.2 ⟨k, hk, by simp [hi]⟩

theorem kcM_dom {x : Word} (h : (kcM req x).Dom) :
    ∃ i d y, req i = some (d, y) ∧ cw req i = x := by
  obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 (show (Nat.rfind _).Dom from h)
  have hspec := (Part.mem_some_iff.1 (Nat.rfind_spec hk)).symm
  simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at hspec
  obtain ⟨⟨⟨d, y⟩, hk'⟩, hcw⟩ := hspec
  exact ⟨k, d, y, hk', hcw⟩

theorem kcM_prefixFree (hS : ∀ n, reqMass req n ≤ 1) : PrefixFree fun x => (kcM req x).Dom := by
  intro u v hu huv
  obtain ⟨i, di, yi, hi, rfl⟩ := kcM_dom req hu
  obtain ⟨j, dj, yj, hj, hcw⟩ := kcM_dom req huv
  obtain rfl := cw_prefix req hS hi hj hcw.symm
  simpa using hcw

section Computability

variable {req}
variable (hreq : Primrec req)
include hreq

theorem reqLen_primrec : Primrec (reqLen req) :=
  Primrec.option_getD.comp (Primrec.option_map hreq (Primrec.fst.comp Primrec.snd).to₂)
    (Primrec.const 0)

theorem bigE_primrec : Primrec (bigE req) :=
  Primrec.nat_add.comp (Primrec.succ.comp (reqLen_primrec hreq))
    (Primrec.list_sum (Primrec.list_map Primrec.list_range ((reqLen_primrec hreq).comp
      Primrec.snd).to₂))

theorem numN_primrec : Primrec (numN req) :=
  Primrec.list_sum (Primrec.list_map Primrec.list_range
    (Primrec.cond (Primrec.option_isSome.comp (hreq.comp Primrec.snd))
      (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_sub.comp
        ((bigE_primrec hreq).comp Primrec.fst) ((reqLen_primrec hreq).comp Primrec.snd)))
      (Primrec.const 0)).to₂)

theorem cw_primrec : Primrec (cw req) := by
  have hK := Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_sub.comp (bigE_primrec hreq)
    (Primrec.succ.comp (reqLen_primrec hreq)))
  exact numeral_primrec.comp (Primrec.succ.comp (reqLen_primrec hreq))
    (Primrec.nat_div.comp (Primrec.nat_sub.comp (Primrec.nat_add.comp (numN_primrec hreq) hK)
      (Primrec.const 1)) hK)

theorem kcM_partrec : Partrec (kcM req) := by
  refine Partrec.map (Partrec.rfind ?_) ?_
  · have h : Computable₂ fun (x : Word) (i : ℕ) => (req i).isSome && decide (cw req i = x) :=
      (Primrec.and.comp (Primrec.option_isSome.comp (hreq.comp Primrec.snd))
        (Primrec.eq.comp ((cw_primrec hreq).comp Primrec.snd) Primrec.fst).decide).to_comp
    exact h.partrec₂
  · exact (Primrec.option_getD.comp (Primrec.option_map (hreq.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd).to₂) (Primrec.const 0)).to_comp.to₂

end Computability

end Requests

/-- **Kraft–Chaitin**: primitive recursive requests of total weight at most `1` are met by `U`
up to a constant. -/
theorem kraft_chaitin {req : ℕ → Option (ℕ × ℕ)} (hreq : Primrec req)
    (hW : ∑' i, (req i).elim 0 (fun p => (2⁻¹ : ℝ≥0∞) ^ p.1) ≤ 1) :
    ∃ c : ℕ, ∀ i d y, req i = some (d, y) → K Uf y ≤ (d + c : ℕ) := by
  have hS := reqMass_le_one req hW
  obtain ⟨σ, hσ⟩ := K_invariance (kcM req) (kcM_partrec hreq) (kcM_prefixFree req hS)
  refine ⟨1 + 7 * σ.length, fun i d y hi => ?_⟩
  have hK : K (kcM req) y ≤ (d + 1 : ℕ) := by
    refine (iInf₂_le (cw req i) (mem_kcM req hS hi)).trans ?_
    rw [length_cw]
    simp [reqLen, hi]
  calc K Uf y ≤ K (kcM req) y + (7 * σ.length : ℕ) := by exact_mod_cast hσ y
    _ ≤ (d + 1 : ℕ) + (7 * σ.length : ℕ) := by gcongr
    _ = _ := by push_cast; ring

end Chaitin.Random
