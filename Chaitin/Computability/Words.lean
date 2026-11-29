import Mathlib.Computability.Partrec
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Ring
import Chaitin.Computability.Primrec

/-!
# Words and numbers

* `val w`: the word `w` as a binary numeral, most significant bit first. The dyadic interval of
  `u` contains that of `u ++ v` (`val_append_mem`).
* `num p = 2^|p| + val p`: the binary digits `1`, then `p`, so that appending a bit `b` is
  `N ↦ 2N + b`. `pre` reads `p` back (`pre_num`).
* `numeral l t`: the `l`-bit numeral of `t` (`val_numeral`).
* `prefixOf x n`: the first `n` bits of a sequence.
-/

namespace Chaitin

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

theorem val_append_singleton (w : List Bool) (b : Bool) :
    val (w ++ [b]) = 2 * val w + b.toNat := by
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

theorem val_primrec : Primrec val :=
  Primrec.list_foldl Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
      ((Primrec.dom_bool Bool.toNat).comp (Primrec.snd.comp Primrec.snd))).to₂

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
  have h1 : ¬ 2 * N + b.toNat ≤ 1 := by
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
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

theorem pre_primrec : Primrec pre := by
  let g : Unit → List (List Bool) → Option (List Bool) := fun _ l =>
    some (if l.length ≤ 1 then [] else (l[l.length.div2]?.getD []) ++ [l.length.bodd])
  have hg : Primrec₂ g := by
    refine Primrec.option_some.comp (Primrec.ite ?_ (Primrec.const []) ?_)
    · exact Primrec.nat_le.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 1)
    · refine Primrec.list_append.comp ?_ ?_
      · exact Primrec.option_getD.comp
          (Primrec.list_getElem?.comp Primrec.snd
            (Primrec.nat_div2.comp (Primrec.list_length.comp Primrec.snd)))
          (Primrec.const [])
      · exact Primrec.list_cons.comp
          (Primrec.nat_bodd.comp (Primrec.list_length.comp Primrec.snd)) (Primrec.const [])
  have h := Primrec.nat_strong_rec (fun (_ : Unit) N => pre N) hg (fun _ n => by
    simp only [g, List.length_map, List.length_range, Option.some.injEq]
    rw [pre]
    split
    · rfl
    · have : n.div2 < n := by rw [Nat.div2_val]; omega
      simp [List.getElem?_map, List.getElem?_range this])
  exact h.comp (Primrec.const ()) Primrec.id

theorem pre_computable : Computable pre := pre_primrec.to_comp

/-! ## Numerals -/

/-- The `l`-bit numeral of `t`, most significant bit first. -/
def numeral (l t : ℕ) : List Bool := (List.range l).reverse.map fun k => decide (t / 2 ^ k % 2 = 1)

theorem length_numeral (l t : ℕ) : (numeral l t).length = l := by simp [numeral]

theorem val_numeral (l t : ℕ) : val (numeral l t) = t % 2 ^ l := by
  induction l with
  | zero => simp [numeral, val, Nat.mod_one]
  | succ l ih =>
    have h : numeral (l + 1) t = decide (t / 2 ^ l % 2 = 1) :: numeral l t := by
      simp [numeral, List.range_succ]
    rw [h, val_cons, ih, length_numeral, Nat.mod_pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (t / 2 ^ l) with h2 | h2
    · simp [h2]
    · simp only [h2, decide_true, Bool.toNat_true]; ring

theorem numeral_primrec : Primrec₂ numeral :=
  Primrec.list_map (Primrec.list_reverse.comp (Primrec.list_range.comp Primrec.fst))
    (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp
      (Primrec.snd.comp Primrec.fst) (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd))
        (Primrec.const 2)) (Primrec.const 1)).decide.to₂

/-! ## Prefixes of a sequence -/

/-- The first `n` bits of a sequence. -/
def prefixOf (x : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map x

theorem length_prefixOf (x : ℕ → Bool) (n : ℕ) : (prefixOf x n).length = n := by
  simp [prefixOf]

theorem prefixOf_succ (x : ℕ → Bool) (n : ℕ) : prefixOf x (n + 1) = prefixOf x n ++ [x n] := by
  simp [prefixOf, List.range_succ]

theorem take_prefixOf (x : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    (prefixOf x n).take m = prefixOf x m := by
  simp [prefixOf, ← List.map_take, List.take_range, min_eq_left h]

end Chaitin
