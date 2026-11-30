module

public import Mathlib.Computability.Partrec
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Tactic.Ring
public import Chaitin.Computability.Primrec

/-!
# Words and numbers

* `bitsVal w`: the word `w` as a binary numeral, most significant bit first
  (`bitsVal_eq_ofDigits`). The dyadic interval of `u` contains that of `u ++ v`
  (`bitsVal_append_mem`).
* `prefixNum p = 2^|p| + bitsVal p`: the binary digits `1`, then `p`, so that appending a bit
  `b` is `N ↦ 2N + b`. `prefixOfNum` reads `p` back (`prefixOfNum_prefixNum`).
* `numeral l t`: the `l`-bit numeral of `t` (`bitsVal_numeral`).
* `bitStrings k`: every word of length `k`, in lexicographic order (`mem_bitStrings`).
* `prefixOf x n`: the first `n` bits of a sequence.
-/

@[expose] public section

namespace Chaitin

/-! ## Words as numbers -/

/-- A word as a binary numeral, most significant bit first. -/
def bitsVal (w : List Bool) : ℕ := w.foldl (fun a b => 2 * a + b.toNat) 0

theorem foldl_bitsVal (w : List Bool) (a : ℕ) :
    w.foldl (fun a b => 2 * a + b.toNat) a = a * 2 ^ w.length + bitsVal w := by
  induction w generalizing a with
  | nil => simp [bitsVal]
  | cons b w ih =>
    simp only [List.foldl_cons, bitsVal, List.length_cons]
    rw [ih, ih (2 * 0 + b.toNat)]
    ring

theorem bitsVal_append (u v : List Bool) :
    bitsVal (u ++ v) = bitsVal u * 2 ^ v.length + bitsVal v := by
  rw [bitsVal, List.foldl_append, foldl_bitsVal]; rfl

@[simp] theorem bitsVal_append_singleton (w : List Bool) (b : Bool) :
    bitsVal (w ++ [b]) = 2 * bitsVal w + b.toNat := by
  rw [bitsVal_append, List.length_singleton, pow_one, mul_comm]; simp [bitsVal]

theorem bitsVal_cons (b : Bool) (w : List Bool) :
    bitsVal (b :: w) = b.toNat * 2 ^ w.length + bitsVal w := by
  rw [← List.singleton_append, bitsVal_append]; simp [bitsVal]

/-- `bitsVal w` is `w` read as base-2 digits. -/
theorem bitsVal_eq_ofDigits (w : List Bool) :
    bitsVal w = Nat.ofDigits 2 (w.reverse.map Bool.toNat) := by
  rw [bitsVal, List.foldl_eq_foldr_reverse]
  induction w.reverse with
  | nil => rfl
  | cons b l ih => rw [List.foldr_cons, ih, List.map_cons, Nat.ofDigits_cons, add_comm]

private theorem digits_lt_two (w : List Bool) : ∀ x ∈ w.reverse.map Bool.toNat, x < 2 := by
  simp only [List.mem_map]
  rintro _ ⟨b, -, rfl⟩
  exact Bool.toNat_lt b

theorem bitsVal_lt (w : List Bool) : bitsVal w < 2 ^ w.length := by
  simpa [bitsVal_eq_ofDigits] using
    Nat.ofDigits_lt_base_pow_length Nat.one_lt_two (digits_lt_two w)

/-- The dyadic interval of `u` contains that of `u ++ v`. -/
theorem bitsVal_append_mem (u v : List Bool) :
    bitsVal u * 2 ^ v.length ≤ bitsVal (u ++ v) ∧
      bitsVal (u ++ v) < (bitsVal u + 1) * 2 ^ v.length := by
  rw [bitsVal_append, add_one_mul]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (bitsVal_lt v) _⟩

theorem bitsVal_inj {u v : List Bool} (hl : u.length = v.length) (hv : bitsVal u = bitsVal v) :
    u = v := by
  rw [bitsVal_eq_ofDigits, bitsVal_eq_ofDigits] at hv
  have hinj : Function.Injective Bool.toNat := fun a b h => by cases a <;> cases b <;> simp_all
  exact List.reverse_injective <| List.map_injective_iff.2 hinj <|
    Nat.ofDigits_inj_of_len_eq Nat.one_lt_two (by simp [hl]) (digits_lt_two u) (digits_lt_two v) hv

@[fun_prop]
theorem bitsVal_primrec : Primrec bitsVal := by
  unfold bitsVal; primrec

/-- The prefix `p` as a number: the binary digits `1`, then `p`. -/
def prefixNum (p : List Bool) : ℕ := p.foldl (fun n b => 2 * n + b.toNat) 1

theorem prefixNum_eq (p : List Bool) : prefixNum p = 2 ^ p.length + bitsVal p := by
  rw [prefixNum, foldl_bitsVal, one_mul]

/-- The prefix that a number encodes: its binary digits after the leading `1`. -/
def prefixOfNum (N : ℕ) : List Bool :=
  if N ≤ 1 then [] else prefixOfNum N.div2 ++ [N.bodd]
decreasing_by rw [Nat.div2_val]; omega

theorem prefixNum_append (p : List Bool) (b : Bool) :
    prefixNum (p ++ [b]) = 2 * prefixNum p + b.toNat := by
  rw [prefixNum_eq, prefixNum_eq, bitsVal_append_singleton, List.length_append,
    List.length_singleton, pow_succ]
  ring

theorem one_le_prefixNum (p : List Bool) : 1 ≤ prefixNum p := by
  rw [prefixNum_eq]; exact le_add_right Nat.one_le_two_pow

theorem prefixOfNum_bit (N : ℕ) (b : Bool) (hN : 1 ≤ N) :
    prefixOfNum (2 * N + b.toNat) = prefixOfNum N ++ [b] := by
  have h1 : ¬ 2 * N + b.toNat ≤ 1 := by
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  rw [prefixOfNum]
  simp only [h1, ↓reduceIte]
  cases b
  · simp [Nat.div2_val, Nat.bodd_mul]
  · simp only [Bool.toNat_true, Nat.div2_val, Nat.bodd_add, Nat.bodd_mul]
    congr 2; omega

@[simp] theorem prefixOfNum_prefixNum (p : List Bool) : prefixOfNum (prefixNum p) = p := by
  induction p using List.reverseRecOn with
  | nil => simp [prefixNum, prefixOfNum]
  | append_singleton p b ih =>
    rw [prefixNum_append, prefixOfNum_bit _ _ (one_le_prefixNum p), ih]

theorem bits_reverse_prefixOfNum :
    ∀ N, 1 ≤ N → (Nat.bits N).reverse = true :: prefixOfNum N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    rcases Nat.lt_or_ge 1 N with h1 | h1
    · have hd : 1 ≤ N.div2 := by rw [Nat.div2_val]; omega
      have hb : N.bits = N.bodd :: N.div2.bits := by
        conv_lhs => rw [← Nat.bit_bodd_div2 N]
        exact Nat.bits_append_bit _ _ (by omega)
      rw [prefixOfNum, hb, List.reverse_cons, ih _ (by rw [Nat.div2_val]; omega) hd]
      simp [show ¬ N ≤ 1 by omega]
    · obtain rfl : N = 1 := by omega
      simp [prefixOfNum]

@[fun_prop]
theorem prefixOfNum_primrec : Primrec prefixOfNum := by
  let g : Unit → List (List Bool) → Option (List Bool) := fun _ l =>
    some (if l.length ≤ 1 then [] else (l[l.length.div2]?.getD []) ++ [l.length.bodd])
  have hg : Primrec₂ g := by
    simp only [g]; primrec
  have h := Primrec.nat_strong_rec (fun (_ : Unit) N => prefixOfNum N) hg (fun _ n => by
    simp only [g, List.length_map, List.length_range, Option.some.injEq]
    rw [prefixOfNum]
    split
    · rfl
    · have : n.div2 < n := by rw [Nat.div2_val]; omega
      simp [List.getElem?_map, List.getElem?_range this])
  exact h.comp (Primrec.const ()) Primrec.id

theorem prefixOfNum_computable : Computable prefixOfNum := prefixOfNum_primrec.to_comp

/-! ## Numerals -/

/-- The `l`-bit numeral of `t`, most significant bit first. -/
def numeral (l t : ℕ) : List Bool := (List.range l).reverse.map fun k => decide (t / 2 ^ k % 2 = 1)

@[simp] theorem length_numeral (l t : ℕ) : (numeral l t).length = l := by simp [numeral]

theorem bitsVal_numeral (l t : ℕ) : bitsVal (numeral l t) = t % 2 ^ l := by
  induction l with
  | zero => simp [numeral, bitsVal, Nat.mod_one]
  | succ l ih =>
    have h : numeral (l + 1) t = decide (t / 2 ^ l % 2 = 1) :: numeral l t := by
      simp [numeral, List.range_succ]
    rw [h, bitsVal_cons, ih, length_numeral, Nat.mod_pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (t / 2 ^ l) with h2 | h2
    · simp [h2]
    · simp only [h2, decide_true, Bool.toNat_true]; ring

theorem numeral_primrec : Primrec₂ numeral := by
  unfold numeral; primrec

@[fun_prop]
theorem numeral_primrec' {α : Type*} [Primcodable α] {l t : α → ℕ} (hl : Primrec l)
    (ht : Primrec t) : Primrec fun a => numeral (l a) (t a) :=
  numeral_primrec.comp hl ht

/-! ## All words of a length -/

/-- Every bit string of length `k`, in lexicographic order. -/
def bitStrings : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (bitStrings k).map (false :: ·) ++ (bitStrings k).map (true :: ·)

theorem mem_bitStrings : ∀ {k : ℕ} {v : List Bool}, v ∈ bitStrings k ↔ v.length = k
  | 0, v => by simp [bitStrings]
  | k + 1, [] => by simp [bitStrings]
  | k + 1, x :: v => by cases x <;> simp [bitStrings, mem_bitStrings]

/-! ## Prefixes of a sequence -/

/-- The first `n` bits of a sequence. -/
def prefixOf (x : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map x

theorem prefixOf_eq_ofFn (x : ℕ → Bool) (n : ℕ) :
    prefixOf x n = List.ofFn fun i : Fin n => x i := by
  apply List.ext_getElem <;> simp [prefixOf]

@[simp] theorem length_prefixOf (x : ℕ → Bool) (n : ℕ) : (prefixOf x n).length = n := by
  simp [prefixOf]

theorem prefixOf_inj {x y : ℕ → Bool} {n : ℕ} :
    prefixOf x n = prefixOf y n ↔ ∀ i < n, x i = y i := by
  rw [prefixOf_eq_ofFn, prefixOf_eq_ofFn, List.ofFn_inj, funext_iff, Fin.forall_iff]

theorem prefixOf_succ (x : ℕ → Bool) (n : ℕ) : prefixOf x (n + 1) = prefixOf x n ++ [x n] := by
  simp [prefixOf, List.range_succ]

theorem take_prefixOf (x : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    (prefixOf x n).take m = prefixOf x m := by
  simp [prefixOf, ← List.map_take, List.take_range, min_eq_left h]

end Chaitin
