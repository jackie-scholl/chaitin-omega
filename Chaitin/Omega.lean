import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Fintype.Fin
import Chaitin.Machine

/-!
# Chaitin's Ω for `U`

`Ω = ∑_{w halts} 128^{-|w|}`, i.e. `∑ 2^{-(bit length)}` over the halting bit strings.

Main facts:
* `halts_prefixFree`: the domain of `U` is prefix-free.
* `kraft`: a prefix-free set has mass at most `1`.
* `tail p`: the part of `Ω` coming from words that extend `p`; `tail_le_weight` bounds it by
  `128^{-|p|}`, and `tail_eq` splits it over the next character.
-/

open scoped ENNReal

namespace Chaitin

noncomputable section

def weight (w : Word) : ℝ≥0∞ := (128 : ℝ≥0∞)⁻¹ ^ w.length

open Classical in
/-- The halting mass of the words extending `p`. -/
def tail (p : Word) : ℝ≥0∞ := ∑' u : Word, if Halts (p ++ u) then weight (p ++ u) else 0

/-- Chaitin's halting probability of `U`. -/
def Ω : ℝ≥0∞ := tail []

def PrefixFree (S : Word → Prop) : Prop := ∀ u v, S u → S (u ++ v) → v = []

/-! ## Splitting a sum over words by the first character -/

theorem tsum_word (f : Word → ℝ≥0∞) :
    ∑' w, f w = f [] + ∑ a : Code, ∑' u, f (a :: u) := by
  rw [tsum_eq_add_tsum_ite []]
  congr 1
  have hinj : Function.Injective (fun p : Code × Word => p.1 :: p.2) := by
    intro x y h; simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2
  let g : Word → ℝ≥0∞ := fun w => if w = [] then 0 else f w
  have hsupp : Function.support g ⊆ Set.range (fun p : Code × Word => p.1 :: p.2) := by
    intro w hw
    cases w with
    | nil => simp [g] at hw
    | cons a u => exact ⟨(a, u), rfl⟩
  have key := hinj.tsum_eq hsupp
  rw [tsum_prod', tsum_fintype] at key
  convert key.symm using 1
  · exact tsum_congr fun x => by congr
  · simp [g]

theorem weight_cons (a : Code) (u : Word) : weight (a :: u) = 128⁻¹ * weight u := by
  simp [weight, pow_succ, mul_comm]

theorem weight_append (u v : Word) : weight (u ++ v) = weight u * weight v := by
  simp [weight, pow_add]

/-! ## Kraft's inequality -/

open Classical in
theorem kraft_bounded (n : Nat) : ∀ S : Word → Prop, PrefixFree S →
    ∑' w, (if S w ∧ w.length ≤ n then weight w else 0) ≤ 1 := by
  induction n with
  | zero =>
    intro S _
    rw [tsum_word]
    simp only [List.length_nil, le_refl, and_true, List.length_cons, Nat.le_zero,
      Nat.add_one_ne_zero, and_false, ite_false, tsum_zero, Finset.sum_const_zero, add_zero]
    split <;> simp [weight]
  | succ n ih =>
    intro S hS
    rw [tsum_word]
    by_cases h0 : S []
    · have hrest : ∀ a u, ¬ S (a :: u) := fun a u h => by
        have := hS [] (a :: u) h0 h; simp at this
      simp [h0, hrest, weight]
    · simp only [h0, false_and, ite_false, zero_add, List.length_cons, Nat.add_le_add_iff_right]
      calc ∑ a : Code, ∑' u, (if S (a :: u) ∧ u.length ≤ n then weight (a :: u) else 0)
          = ∑ a : Code, 128⁻¹ * ∑' u, (if S (a :: u) ∧ u.length ≤ n then weight u else 0) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun u => ?_
            split <;> simp [weight_cons]
        _ ≤ ∑ _a : Code, (128 : ℝ≥0∞)⁻¹ * 1 := by
            refine Finset.sum_le_sum fun a _ => ?_
            gcongr
            exact ih (fun u => S (a :: u)) fun u v hu huv => hS (a :: u) v hu huv
        _ = 1 := by
            simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

open Classical in
theorem kraft (S : Word → Prop) (hS : PrefixFree S) :
    ∑' w, (if S w then weight w else 0) ≤ 1 := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  let n := F.sup List.length
  calc ∑ w ∈ F, (if S w then weight w else 0)
      = ∑ w ∈ F, (if S w ∧ w.length ≤ n then weight w else 0) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have : w.length ≤ n := Finset.le_sup (f := List.length) hw
        simp [this]
    _ ≤ ∑' w, (if S w ∧ w.length ≤ n then weight w else 0) := sum_le_tsum _
    _ ≤ 1 := kraft_bounded n S hS

/-! ## The domain of `U` is prefix-free -/

def Config.app (c : Config) (v : List Bool) : Config := { c with input := c.input ++ v }

def Result.app (v : List Bool) : Result → Result
  | .next c => .next (c.app v)
  | .halt => if v = [] then .halt else .fatal
  | .fatal => .fatal
  | .eof => .eof

/-- Appending data to the input only changes the result of a step that needed more data. -/
theorem exec_app (P : Program) (i : Instr) (c : Config) (v : List Bool)
    (h : exec P i c ≠ .eof) : exec P i (c.app v) = (exec P i c).app v := by
  cases i with
  | read r =>
    cases hin : c.input with
    | nil => simp [exec, hin] at h
    | cons b bs => simp [exec, hin, Config.app, Result.app, Config.put, Config.adv]
  | halt =>
    by_cases hin : c.input = []
    · simp [exec, hin, Config.app, Result.app]
    · simp [exec, hin, Config.app, Result.app]
  | left r x =>
    cases x <;> simp [exec, Config.app, Result.app, Config.put, Config.adv, Config.get, Config.val]
  | goback r =>
    simp only [exec, Config.app, Config.get]
    by_cases hc : c.regs.getD r 0 < P.body.size <;>
      simp only [hc, ↓reduceIte, Result.app, Config.app]
  | eq r x l =>
    simp only [exec, Config.app, Config.get, Config.val, Config.adv]
    by_cases hc : c.regs.getD r 0 % 128 = Operand.eval c.regs x % 128 <;>
      simp only [hc, ↓reduceIte, Result.app, Config.app]
  | neq r x l =>
    simp only [exec, Config.app, Config.get, Config.val, Config.adv]
    by_cases hc : c.regs.getD r 0 % 128 = Operand.eval c.regs x % 128 <;>
      simp only [hc, ↓reduceIte, Result.app, Config.app]
  | _ => simp [exec, Config.app, Result.app, Config.put, Config.adv, Config.get, Config.val]

theorem step_app (P : Program) (c : Config) (v : List Bool) (h : step P c ≠ .eof) :
    step P (c.app v) = (step P c).app v := by
  unfold step at h ⊢
  rw [show (c.app v).pc = c.pc from rfl]
  cases hi : P.body[c.pc]? with
  | none => simp [Result.app]
  | some i =>
    simp only [hi] at h
    exact exec_app P i c v h

theorem step_app_next {P : Program} {c c' : Config} (v : List Bool)
    (h : step P c = .next c') : step P (c.app v) = .next (c'.app v) := by
  rw [step_app P c v (by simp [h]), h, Result.app]

theorem step_app_fatal {P : Program} {c : Config} (v : List Bool)
    (h : step P c = .fatal) : step P (c.app v) = .fatal := by
  rw [step_app P c v (by simp [h]), h, Result.app]

theorem step_app_halt {P : Program} {c : Config} {v : List Bool} (hv : v ≠ [])
    (h : step P c = .halt) : step P (c.app v) = .fatal := by
  rw [step_app P c v (by simp [h]), h]
  simp [Result.app, hv]

/-- Appending data never turns a halting run into another halting run. -/
theorem run_app_not_halt {P : Program} {v : List Bool} (hv : v ≠ []) :
    ∀ n c, run P n c = .halt → ∀ m, run P m (c.app v) ≠ .halt := by
  intro n
  induction n with
  | zero => intro c h; simp [run] at h
  | succ n ih =>
    intro c h m
    cases m with
    | zero => simp [run]
    | succ m =>
      simp only [run] at h ⊢
      cases hs : step P c with
      | next c' =>
        rw [hs] at h
        rw [step_app_next v hs]
        exact ih c' h m
      | halt => rw [step_app_halt hv hs]; simp
      | fatal => rw [hs] at h; simp at h
      | eof => rw [hs] at h; simp at h

theorem foldlM_feed_data (s : PState) (bits : List Bool) (hs : s.mode = .data bits) :
    ∀ (v : Word) (s' : PState), v.foldlM feed s = some s' →
      ∃ e : List Bool, e.length = v.length ∧ s' = { s with mode := .data (bits ++ e) } := by
  intro v
  induction v generalizing s bits with
  | nil =>
    intro s' h
    simp at h
    subst h
    exact ⟨[], rfl, by cases s; simp_all⟩
  | cons c v ih =>
    intro s' h
    simp only [List.foldlM_cons] at h
    cases hf : feed s c with
    | none => simp [hf] at h
    | some s1 =>
      rw [hf] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      unfold feed at hf
      rw [hs] at hf
      simp only [Option.map_eq_some_iff] at hf
      obtain ⟨b, -, rfl⟩ := hf
      obtain ⟨e, he, rfl⟩ := ih _ (bits ++ [b]) rfl s' h
      exact ⟨b :: e, by simp [he], by simp⟩

theorem decode_app {w v : Word} {P : Program} {d : List Bool}
    (hw : decode w = some (P, d)) {P' : Program} {d' : List Bool}
    (hwv : decode (w ++ v) = some (P', d')) :
    P' = P ∧ ∃ e : List Bool, e.length = v.length ∧ d' = d ++ e := by
  unfold decode parseState at hw hwv
  cases hs : w.foldlM feed PState.init with
  | none => simp [hs] at hw
  | some s =>
    rw [hs] at hw
    simp only [Option.bind_some] at hw
    rw [List.foldlM_append, hs] at hwv
    simp only [Option.bind_eq_bind, Option.bind_some] at hwv
    unfold PState.finish at hw
    split at hw
    · next bits hbits =>
      cases hv : v.foldlM feed s with
      | none => simp [hv] at hwv
      | some s' =>
        rw [hv] at hwv
        obtain ⟨e, he, rfl⟩ := foldlM_feed_data s bits hbits v s' hv
        simp only [Option.bind_some, PState.finish, Option.map_eq_some_iff] at hw hwv
        obtain ⟨P1, h1, h1'⟩ := hw
        obtain ⟨P2, h2, h2'⟩ := hwv
        simp only [Prod.mk.injEq] at h1' h2'
        refine ⟨?_, e, he, ?_⟩
        · rw [← h2'.1, ← h1'.1]; simpa [h1] using h2.symm
        · rw [← h2'.2, ← h1'.2]
    · simp at hw

theorem halts_prefixFree : PrefixFree Halts := by
  intro w v ⟨P, d, hd, n, hn⟩ ⟨P', d', hd', m, hm⟩
  by_contra hv
  obtain ⟨rfl, e, he, rfl⟩ := decode_app hd hd'
  have he0 : e ≠ [] := by
    intro h; subst h; exact hv (List.length_eq_zero_iff.mp he.symm)
  exact run_app_not_halt he0 n _ hn m (by simpa [Program.start, Config.app] using hm)

/-! ## Bounds on `tail` -/

open Classical in
theorem tail_eq_weight_mul (p : Word) :
    tail p = weight p * ∑' u, (if Halts (p ++ u) then weight u else 0) := by
  rw [tail, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun u => ?_
  split <;> simp [weight_append]

theorem tail_le_weight (p : Word) : tail p ≤ weight p := by
  rw [tail_eq_weight_mul]
  calc weight p * _ ≤ weight p * 1 := by
        gcongr
        refine kraft (fun u => Halts (p ++ u)) ?_
        intro u v hu huv
        exact halts_prefixFree (p ++ u) v hu (by simpa using huv)
    _ = weight p := mul_one _

open Classical in
theorem tail_eq (p : Word) :
    tail p = (if Halts p then weight p else 0) + ∑ a : Code, tail (p ++ [a]) := by
  rw [tail, tsum_word]
  simp [tail]

theorem tail_of_halts {p : Word} (h : Halts p) : tail p = weight p := by
  classical
  rw [tail]
  rw [tsum_eq_single []]
  · simp [h]
  · intro u hu
    have : ¬ Halts (p ++ u) := fun h' => hu (halts_prefixFree p u h h')
    simp [this]

theorem tail_of_dead {p : Word} (h : ∀ u, ¬ Halts (p ++ u)) : tail p = 0 := by
  classical
  simp [tail, h]

end

end Chaitin
