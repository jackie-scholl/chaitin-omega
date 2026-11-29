import Chaitin.U2.Adaptive
import Chaitin.U2.Jobs
import Chaitin.U2.PotentialSound

/-!
# Bounds from a tally of the combined explorer

A node of the combined explorer (`Chaitin.U2.Best`) may stop early: its leaf charge bounds the
mass below it. For open text that is the potential bound (`u2Pot_sound`); for a run that reads
past its data it is `LeafCharge.Sound`, stated with the halting mass `haltMass P c` of the
configuration `c` (`tailOf_eq_weight_mul_haltMass`: the mass below the prefix is its weight times
`haltMass`).

`ATally.BoundsA` says what a tally bounds below a prefix, with the lemmas that build it from the
leaves (`boundsA_leaf`, `boundsA_dead`) and the splits (`boundsA_codes`, `ATally.BoundsA.add`);
`omega2_bounds_of_boundsA` turns it into bounds on `Ω_U2`. `Chaitin.U2.BestSound` uses them.
-/

open scoped ENNReal

namespace Chaitin.U2

/-! ## Leaf charges -/

/-- The mass of the data words `u` on which the run from `c`, with `u` appended to its input,
halts. -/
noncomputable def haltMass (P : Program) (c : Config) : ℝ≥0∞ :=
  tailOf (fun u => ∃ m, run P m (c.app u) = .halt) []

/-- `ch P c = (lo, hi)` bounds `D` times the halting mass at every reachable configuration that
reads past its data. -/
def LeafCharge.Sound (D : Nat) (ch : LeafCharge) : Prop :=
  ∀ P d j c, run P j (P.start d) = .next c → step P c = .eof →
    ((ch P c).1 : ℝ≥0∞) ≤ D * haltMass P c ∧ D * haltMass P c ≤ ((ch P c).2 : ℝ≥0∞)

theorem Config.app_app (c : Config) (u v : List Bool) : (c.app u).app v = c.app (u ++ v) := by
  simp [Config.app, List.append_assoc]

theorem haltMass_le_one (P : Program) (c : Config) : haltMass P c ≤ 1 := by
  have h : PrefixFree fun u => ∃ m, run P m (c.app u) = .halt := by
    rintro u v ⟨n, hn⟩ ⟨m, hm⟩
    by_contra hne
    have hf : run P n ((c.app u).app v) = .fatal := by
      rw [run_app P v n _ (by simp [hn]), hn]
      simp [Result.app, hne]
    rw [Config.app_app] at hf
    exact run_ne_halt_of_final hf (.inl rfl) m hm
  unfold haltMass
  simpa [weight] using tailOf_le_weight h []

/-- The mass below a prefix whose run has reached `c` is its weight times the halting mass of
`c`. -/
theorem tailOf_eq_weight_mul_haltMass {p : Word} {P : Program} {d : List Bool} {j : Nat}
    {c : Config} (hd : decode p = some (P, d)) (hj : run P j (P.start d) = .next c) :
    tailOf Halts p = weight p * haltMass P c := by
  classical
  rw [tailOf_eq_weight_mul, haltMass, tailOf]
  congr 1
  refine tsum_congr fun u => ?_
  simp only [List.nil_append]
  refine if_congr ?_ rfl rfl
  rw [halts_append_iff hd]
  have hj' : run P j ((P.start d).app u) = .next (c.app u) := by
    rw [run_app P u j _ (by simp [hj]), hj]; rfl
  constructor
  · rintro ⟨n, hn⟩
    rcases Nat.le_total n j with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [run_add, hn] at hj'
      cases hj'
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [run_add, hj'] at hn
      exact ⟨k, hn⟩
  · rintro ⟨m, hm⟩
    exact ⟨j + m, by rw [run_add, hj']; exact hm⟩

/-! ## Bounds from a tally -/

/-- The lower bound, in units of `2^{-n} / D`. -/
def ATally.loS (D : Nat) (t : ATally) : Nat := D * t.halt + t.dlo

/-- The upper bound, in units of `2^{-n} / D`. -/
def ATally.hiS (D : Nat) (t : ATally) : Nat := D * (t.halt + t.undec) + t.text + t.dhi

/-- The bounds a tally gives on the mass below `p`, in units of `2^{-n} / D`. -/
def ATally.BoundsA (D : Nat) (t : ATally) (p : Word) (n : Nat) : Prop :=
  (t.loS D : ℝ≥0∞) * 2⁻¹ ^ n ≤ tailOf Halts p * D ∧
    tailOf Halts p * D ≤ (t.hiS D : ℝ≥0∞) * 2⁻¹ ^ n

theorem ATally.loS_add (D : Nat) (a b : ATally) : (a + b).loS D = a.loS D + b.loS D := by
  show D * (a.halt + b.halt) + (a.dlo + b.dlo) = D * a.halt + a.dlo + (D * b.halt + b.dlo)
  ring

theorem ATally.hiS_add (D : Nat) (a b : ATally) : (a + b).hiS D = a.hiS D + b.hiS D := by
  show D * (a.halt + b.halt + (a.undec + b.undec)) + (a.text + b.text) + (a.dhi + b.dhi) =
    D * (a.halt + a.undec) + a.text + a.dhi + (D * (b.halt + b.undec) + b.text + b.dhi)
  ring

theorem ATally.loS_zero (D : Nat) : (0 : ATally).loS D = 0 := by
  show D * 0 + 0 = 0
  simp

theorem ATally.hiS_zero (D : Nat) : (0 : ATally).hiS D = 0 := by
  show D * (0 + 0) + 0 + 0 = 0
  simp

/-- A node counter adds nothing to the bounds. -/
theorem ATally.BoundsA.node {D : Nat} {t : ATally} {p : Word} {n : Nat} (h : t.BoundsA D p n)
    (x y : Nat) : (⟨0, 0, 0, 0, 0, x, y⟩ + t : ATally).BoundsA D p n := by
  have hl : (⟨0, 0, 0, 0, 0, x, y⟩ + t : ATally).loS D = t.loS D := by
    rw [ATally.loS_add]; simp [ATally.loS]
  have hh : (⟨0, 0, 0, 0, 0, x, y⟩ + t : ATally).hiS D = t.hiS D := by
    rw [ATally.hiS_add]; simp [ATally.hiS]
  rw [ATally.BoundsA, hl, hh]
  exact h

theorem ATally.BoundsA.add {D : Nat} {a b : ATally} {p : Word} {n : Nat}
    {x y : ℝ≥0∞} (ha : (a.loS D : ℝ≥0∞) * 2⁻¹ ^ n ≤ x * D ∧ x * D ≤ (a.hiS D : ℝ≥0∞) * 2⁻¹ ^ n)
    (hb : (b.loS D : ℝ≥0∞) * 2⁻¹ ^ n ≤ y * D ∧ y * D ≤ (b.hiS D : ℝ≥0∞) * 2⁻¹ ^ n)
    (hp : tailOf Halts p = x + y) : (a + b).BoundsA D p n := by
  rw [ATally.BoundsA, ATally.loS_add, ATally.hiS_add, hp]
  push_cast
  rw [add_mul, add_mul, add_mul]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem boundsA_dead {D : Nat} {t : ATally} {p : Word} (h : ∀ u, ¬ Halts (p ++ u))
    (ht : t.loS D = 0) (n : Nat) : t.BoundsA D p n := by
  rw [ATally.BoundsA, tailOf_of_dead h, ht]
  simp

/-- A leaf charged `lo` and `hi` in units of `1 / D` of its weight `2^{-|p|} = 2^b · 2^{-n}`. -/
theorem boundsA_leaf {D : Nat} {t : ATally} {p : Word} {b : Nat} {lo hi : ℝ≥0∞}
    (h1 : lo * weight p ≤ tailOf Halts p * D) (h2 : tailOf Halts p * D ≤ hi * weight p)
    (hl : (t.loS D : ℝ≥0∞) ≤ 2 ^ b * lo) (hh : 2 ^ b * hi ≤ (t.hiS D : ℝ≥0∞)) :
    t.BoundsA D p (p.length + b) := by
  rw [weight_eq p b] at h1 h2
  constructor
  · calc (t.loS D : ℝ≥0∞) * 2⁻¹ ^ (p.length + b) ≤ 2 ^ b * lo * 2⁻¹ ^ (p.length + b) := by
          gcongr
      _ = lo * (2 ^ b * 2⁻¹ ^ (p.length + b)) := by ring
      _ ≤ _ := h1
  · calc tailOf Halts p * D ≤ hi * (2 ^ b * 2⁻¹ ^ (p.length + b)) := h2
      _ = 2 ^ b * hi * 2⁻¹ ^ (p.length + b) := by ring
      _ ≤ _ := by gcongr

/-! ## Text nodes -/

/-- The mass below a text prefix at a symbol boundary splits over its 16 symbols. -/
theorem boundsA_codes {D : Nat} {p : Word} {s : PState} (hp : parse p = some ⟨s, 0, 0⟩)
    (hm : ∀ bits, s.mode ≠ .data bits) {n : Nat} (X : Code → ATally)
    (hX : ∀ c, (X c).BoundsA D (p ++ c.toBits) n) :
    ((List.finRange 16).foldr (init := 0) fun c acc => X c + acc).BoundsA D p n := by
  rw [ATally.BoundsA, tailOf_eq_codes hp hm, cast_foldr_add (ATally.loS D) (ATally.loS_zero D)
    (ATally.loS_add D), cast_foldr_add (ATally.hiS D) (ATally.hiS_zero D) (ATally.hiS_add D)]
  simp only [← List.sum_map_mul_right]
  exact ⟨List.sum_le_sum fun c _ => (hX c).1, List.sum_le_sum fun c _ => (hX c).2⟩

/-! ## Bounds on `Ω_U2` -/

theorem omega2_bounds_of_boundsA {D : Nat} (hD : 0 < D) {t : ATally} {n : Nat}
    (hs : t.BoundsA D [] n) :
    (t.lo D : ℝ≥0∞) / 2 ^ n ≤ Ω_U2 ∧ Ω_U2 ≤ (t.hi D : ℝ≥0∞) / 2 ^ n := by
  simp only [Ω_U2, div_eq_mul_inv, ENNReal.inv_pow]
  have hD0 : (D : ℝ≥0∞) ≠ 0 := by exact_mod_cast hD.ne'
  have hDt : (D : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hlo : D * t.lo D ≤ t.loS D := by
    have := Nat.div_mul_le_self t.dlo D
    simp only [ATally.lo, ATally.loS, Nat.mul_add]
    rw [Nat.mul_comm D (t.dlo / D)]
    omega
  have hhi : t.hiS D ≤ D * t.hi D := by
    have h1 := Nat.div_add_mod (t.text + t.dhi + D - 1) D
    have h2 := Nat.mod_lt (t.text + t.dhi + D - 1) hD
    simp only [ATally.hi, ATally.hiS, Nat.mul_add]
    omega
  constructor
  · refine (ENNReal.mul_le_mul_iff_left hD0 hDt).mp ?_
    calc (t.lo D : ℝ≥0∞) * 2⁻¹ ^ n * D = ((D * t.lo D : Nat) : ℝ≥0∞) * 2⁻¹ ^ n := by
          push_cast; ring
      _ ≤ (t.loS D : ℝ≥0∞) * 2⁻¹ ^ n := by gcongr
      _ ≤ _ := hs.1
  · refine (ENNReal.mul_le_mul_iff_left hD0 hDt).mp ?_
    calc tailOf Halts [] * D ≤ (t.hiS D : ℝ≥0∞) * 2⁻¹ ^ n := hs.2
      _ ≤ ((D * t.hi D : Nat) : ℝ≥0∞) * 2⁻¹ ^ n := by gcongr
      _ = _ := by push_cast; ring

theorem u2Pot_sound : ∀ p s, parse p = some ⟨s, 0, 0⟩ → (∀ bits, s.mode ≠ .data bits) →
    tailOf Halts p * potD ≤ weight p * u2Pot s :=
  fun _ _ hp hm => tailOf_le_pot (mkPotTable potRounds) hp hm

theorem u2Dead_sound : u2Dead.Sound := deadFrom_check_sound

/-! ## Jobs -/

theorem sumTA_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → ATally) :
    sumTA ((l.flatMap g).map f) = l.foldr (init := 0) fun c acc => sumTA ((g c).map f) + acc := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.flatMap_cons, List.map_append, sumTA_append, ih]; rfl

end Chaitin.U2
