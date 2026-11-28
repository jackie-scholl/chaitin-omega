import Chaitin.Universal.Partrec
import Chaitin.Universal.Search

/-!
# `U` is universal for prefix-free machines

For every partial computable `C : Word →. ℕ` with a prefix-free domain there is a program text
`σ` such that `U`, on `σ` followed by any data `x`, halts exactly when `C x` is defined, and
then register `a` holds `outVal (C x)` (`U_ait_universal`). So `K_U(y) ≤ K_C(y) + 7·|σ|`
(`K_invariance`).

The program keeps the prefix `p` read so far in register `e`, as the stack `trList [num p]`,
and loops:

1. copy `e` to `a` and run the compiled domain search on `num p` (`exists_domSearch`); it halts
   at the test fragment, with `outVal m` in `a`;
2. if `m = 0`, `p` is in the domain of `C`: copy `e` to `a` and run the compiled machine for
   `C ∘ pre` on `num p`, which halts at the final `%`;
3. otherwise read one bit `b` into `f`, push it on `e` (giving `num (p ++ [b])`) and loop.

Prefix-freeness makes the search on a proper prefix of a word in the domain answer "read more",
so the program reads exactly that word.
-/

namespace Chaitin.Universal

open Turing PartrecToTM2 Chaitin Asm TM2C

/-! ## Encodings -/

theorem enc_num (p : Word) (b : Bool) :
    enc symΓ (trList [num (p ++ [b])]) = enc symΓ (trList [num p]) * 128 + symΓ (bitΓ b) % 128 := by
  rw [num_append, trList_push _ _ (one_le_num p)]

/-! ## The program -/

/-- The number of blocks of the compiled machine for `c`. -/
noncomputable def nblk (c : ToPartrec.Code) : ℕ :=
  (codeSupp c Cont'.halt).toList.length * statesΓ.length

/-- Fragment 0: `e := trList [num []]`, then the loop (fragment 1). -/
def aitStart : Frag := [.left 4 (.const 2), .left 4 (.const 4), .goto (.ext 1)]

/-- Copy `e` to `a` and jump to fragment `k`, the first block of a machine. -/
def aitCall (k : ℕ) : Frag := [.set 0 (.reg 4), .goto (.ext k)]

/-- Fragment 2, where the search halts: if it returned `0`, go to fragment 3; otherwise read a
bit into `f`, push it on `e`, and loop. -/
def aitTest : Frag :=
  [.eq 0 (.const 2) (.ext 3), .read 5, .eq 5 (.const 1) (.loc 5), .left 4 (.const 3),
   .goto (.ext 1), .left 4 (.const 4), .goto (.ext 1)]

/-- The search machine: blocks from fragment 4, halting to the test. -/
noncomputable def spec₁ (c₁ : ToPartrec.Code) : Spec K' Γ' Λ' (Option Γ') := specAt c₁ 4 2

/-- The output machine: blocks after the search's, halting to the final `%`. -/
noncomputable def spec₂ (c₁ c₂ : ToPartrec.Code) : Spec K' Γ' Λ' (Option Γ') :=
  specAt c₂ (4 + nblk c₁) (4 + nblk c₁ + nblk c₂)

/-- The loop: fragments 0–3 (the start, the call to the search at fragment `k₁`, the test, and
the call to the output machine at fragment `k₂`), then the blocks of the two machines. -/
def aitLayout (k₁ k₂ : ℕ) (blocks₁ blocks₂ : List Frag) : List Frag :=
  [aitStart, aitCall k₁, aitTest, aitCall k₂] ++ blocks₁ ++ blocks₂

noncomputable def aitFrags (c₁ c₂ : ToPartrec.Code) : List Frag :=
  aitLayout ((spec₁ c₁).blk (trNormal c₁ Cont'.halt) none)
    ((spec₂ c₁ c₂).blk (trNormal c₂ Cont'.halt) none) ((spec₁ c₁).blocks tr)
    ((spec₂ c₁ c₂).blocks tr)

/-- The `U` program for search code `c₁` and output code `c₂`. -/
noncomputable def aitProg (c₁ c₂ : ToPartrec.Code) : Program := Asm.program 6 (aitFrags c₁ c₂)

section Prog

variable (c₁ c₂ : ToPartrec.Code)

theorem length_blocks_specAt (c : ToPartrec.Code) (b h : ℕ) :
    ((specAt c b h).blocks tr).length = nblk c :=
  (length_blocks (specAt c b h) tr).trans rfl

theorem length_aitFrags : (aitFrags c₁ c₂).length = 4 + nblk c₁ + nblk c₂ := by
  simp [aitFrags, aitLayout, spec₁, spec₂, length_blocks_specAt]; omega

theorem aitProg_WF : (aitProg c₁ c₂).WF = true := by
  have hlen := length_aitFrags c₁ c₂
  have hb₁ := (spec₁ c₁).blk_le (trNormal c₁ Cont'.halt) none
  have hb₂ := (spec₂ c₁ c₂).blk_le (trNormal c₂ Cont'.halt) none
  have hl₁ : (spec₁ c₁).base + (spec₁ c₁).labels.length * (spec₁ c₁).states.length =
      4 + nblk c₁ := rfl
  have hl₂ : (spec₂ c₁ c₂).base + (spec₂ c₁ c₂).labels.length * (spec₂ c₁ c₂).states.length =
      4 + nblk c₁ + nblk c₂ := rfl
  refine Asm.program_WF (by decide) _ (fun f hf => ?_)
    (by simp [aitFrags, aitLayout, aitStart, AInstr.isSet])
  simp only [aitFrags, aitLayout, List.mem_append] at hf
  rcases hf with (hf | hf) | hf
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      (simp [aitStart, aitCall, aitTest, Frag.ok, AInstr.okIn, Lbl.okIn, Operand.ok, hlen]; omega)
  · exact (spec₁ c₁).blocks_ok tr (fun k => by cases k <;> simp [spec₁, specAt, regK]) symΓ_lt
      (by rw [hl₁, hlen]; omega) (by simp [spec₁, specAt, hlen]; omega) f hf
  · exact (spec₂ c₁ c₂).blocks_ok tr (fun k => by cases k <;> simp [spec₂, specAt, regK]) symΓ_lt
      (by rw [hl₂, hlen]) (by simp [spec₂, specAt, hlen]) f hf

theorem supports_specAt (c : ToPartrec.Code) (b h : ℕ) :
    ∀ l ∈ (specAt c b h).labels, TM2.SupportsStmt (specAt c b h).labels.toFinset (tr l) := by
  intro l hl
  simp only [specAt, Finset.toList_toFinset, Finset.mem_toList] at hl ⊢
  exact (tr_supports c Cont'.halt).2 l hl

theorem compiled₁ : (spec₁ c₁).Compiled tr (aitProg c₁ c₂) (addr (aitFrags c₁ c₂)) := by
  exact (spec₁ c₁).compiled_program (specAt_valid c₁ _ _) tr 6 _ _ rfl (supports_specAt c₁ _ _)

theorem compiled₂ : (spec₂ c₁ c₂).Compiled tr (aitProg c₁ c₂) (addr (aitFrags c₁ c₂)) := by
  have h := (spec₂ c₁ c₂).compiled_program (specAt_valid c₂ _ _) tr 6
    (aitLayout ((spec₁ c₁).blk (trNormal c₁ Cont'.halt) none)
      ((spec₂ c₁ c₂).blk (trNormal c₂ Cont'.halt) none) ((spec₁ c₁).blocks tr) [])
    [] (by
      have := length_blocks_specAt c₁ 4 2
      simp only [spec₁] at this ⊢
      simp only [aitLayout, List.length_append, List.length_cons, List.length_nil, this]
      simp [spec₂, specAt])
    (supports_specAt c₂ _ _)
  simpa [aitProg, aitFrags, aitLayout] using h

theorem codeAt_ait (i : ℕ) (hi : i < 4) :
    CodeAt (aitProg c₁ c₂).body.toList (addr (aitFrags c₁ c₂)) (addr (aitFrags c₁ c₂) i)
      ((aitFrags c₁ c₂)[i]'(by rw [length_aitFrags]; omega)) :=
  codeAt_program 6 (aitFrags c₁ c₂) i _

end Prog

/-! ## Runs of the program -/

/-- Registers `b c d` are empty, `e` holds `trList [num p]` for the prefix `p` read so far, and
`rest` is still to read. -/
def Clean (u : Config) (p rest : Word) : Prop :=
  u.input = rest ∧ u.regs.size = 6 ∧ u.get 1 = 0 ∧ u.get 2 = 0 ∧ u.get 3 = 0 ∧
    u.get 4 = enc symΓ (trList [num p])

/-- At the loop (fragment 1). -/
def AtLoop (A : ℕ → ℕ) (u : Config) (p rest : Word) : Prop := u.pc = A 1 ∧ Clean u p rest

/-- At the test (fragment 2), after the search on `p` returned `m`. -/
def AtTest (A : ℕ → ℕ) (u : Config) (p rest : Word) (m : ℕ) : Prop :=
  u.pc = A 2 ∧ u.get 0 = outVal m ∧ Clean u p rest

/-- Copy `e` to `a` and run the machine for `g` on `num p`: it diverges when `g (num p)` is
undefined, and otherwise stops at fragment `onHalt` with `outVal` of its value in `a`. -/
theorem call_run {c : ToPartrec.Code} {g : ℕ →. ℕ} (hc : ∀ n, c.eval [n] = pure <$> g n)
    {base onHalt : ℕ} {P : Program} {A : ℕ → ℕ} (hC : (specAt c base onHalt).Compiled tr P A)
    {q : ℕ} (hcode : CodeAt P.body.toList A q
      (aitCall ((specAt c base onHalt).blk (trNormal c Cont'.halt) none)))
    {u : Config} {p rest : Word} (hpc : u.pc = q) (hu : Clean u p rest) :
    (¬ (g (num p)).Dom → ∀ n, run P n u ≠ .halt) ∧
    ∀ m ∈ g (num p), ∃ u', Reach P u u' ∧ u'.pc = A onHalt ∧ u'.get 0 = outVal m ∧
      Clean u' p rest := by
  obtain ⟨hin, hsz, h1, h2, h3, h4⟩ := hu
  set u1 : Config := ⟨A ((specAt c base onHalt).blk (trNormal c Cont'.halt) none),
    (u.put 0 (u.get 4)).regs, u.input⟩
  have r1 : Reach P u u1 := Reach.frag hcode (j := 0) rfl (by simp [hpc]) rfl <|
    Reach.frag hcode (j := 1) rfl (by simp [hpc]) rfl (Reach.refl _ _)
  obtain ⟨hd, hv⟩ := machine_run hc hC (u := u1) (n := num p) rfl (by simp [u1, hsz])
    (by simp [u1, hsz, h4]) (by simp [u1, h1]) (by simp [u1, h2]) (by simp [u1, h3])
  refine ⟨fun hnd => r1.not_halts (hd hnd).not_halt, fun m hm => ?_⟩
  obtain ⟨u', r2, ho⟩ := hv m hm
  exact ⟨u', r1.trans r2, ho.pc, ho.get_a, by rw [ho.input]; exact hin,
    by rw [ho.size]; simp [u1, hsz], ho.get_b, ho.get_c, ho.get_d,
    by rw [ho.get_high 4 le_rfl]; simp [u1, h4]⟩

section Run

variable {c₁ c₂ : ToPartrec.Code}

theorem ait_start (x : Word) :
    ∃ u, Reach (aitProg c₁ c₂) ((aitProg c₁ c₂).start x) u ∧
      AtLoop (addr (aitFrags c₁ c₂)) u [] x := by
  have hcode := codeAt_ait c₁ c₂ 0 (by omega)
  have hA0 : addr (aitFrags c₁ c₂) 0 = 0 := by simp [addr, offset]
  rw [show (aitProg c₁ c₂).start x = ⟨0, Array.replicate 6 0, x⟩ from rfl]
  refine ⟨_, Reach.frag hcode (j := 0) rfl (by simp [hA0]) rfl <|
    Reach.frag hcode (j := 1) rfl (by simp [hA0]) rfl <|
    Reach.frag hcode (j := 2) rfl (by simp [hA0]) rfl (Reach.refl _ _), ?_⟩
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Config.get, Config.put, Config.val, Operand.eval]
  decide

variable {s : ℕ →. ℕ} {C : Word →. ℕ}

/-- The search on `p`: it diverges when `s (num p)` is undefined, and otherwise reaches the test
with its result. -/
theorem loop_search (h₁ : ∀ n, c₁.eval [n] = pure <$> s n) {u : Config} {p rest : Word}
    (hu : AtLoop (addr (aitFrags c₁ c₂)) u p rest) :
    (¬ (s (num p)).Dom → ∀ n, run (aitProg c₁ c₂) n u ≠ .halt) ∧
    ∀ m ∈ s (num p), ∃ u', Reach (aitProg c₁ c₂) u u' ∧
      AtTest (addr (aitFrags c₁ c₂)) u' p rest m :=
  call_run h₁ (compiled₁ c₁ c₂) (codeAt_ait c₁ c₂ 1 (by omega)) hu.1 hu.2

/-- The search returned `0`: run the machine for `C ∘ pre` on `num p`. -/
theorem test_zero (h₂ : ∀ n, c₂.eval [n] = pure <$> C (pre n)) {u : Config} {p rest : Word}
    (hu : AtTest (addr (aitFrags c₁ c₂)) u p rest 0) :
    (¬ (C p).Dom → ∀ n, run (aitProg c₁ c₂) n u ≠ .halt) ∧
    ∀ v ∈ C p, ∃ u', Reach (aitProg c₁ c₂) u u' ∧
      u'.pc = addr (aitFrags c₁ c₂) (aitFrags c₁ c₂).length ∧ u'.input = rest ∧
      u'.get 0 = outVal v := by
  obtain ⟨hpc, h0, hu⟩ := hu
  have r0 := Reach.frag (codeAt_ait c₁ c₂ 2 (by omega)) (j := 0) rfl (c := u) (by simp [hpc])
    (c' := { u with pc := addr (aitFrags c₁ c₂) 3 })
    (by simp [AInstr.resolve, Lbl.resolve, exec, Config.val, Operand.eval, h0, (outVal_mod 0).2 rfl])
    (Reach.refl _ _)
  obtain ⟨hd, hv⟩ := call_run h₂ (compiled₂ c₁ c₂) (codeAt_ait c₁ c₂ 3 (by omega))
    (u := { u with pc := addr (aitFrags c₁ c₂) 3 }) rfl hu
  rw [pre_num] at hd hv
  refine ⟨fun hnd => r0.not_halts (hd hnd), fun v hv' => ?_⟩
  obtain ⟨u', r1, pc1, g0, hin, -⟩ := hv v hv'
  exact ⟨u', r0.trans r1, by rw [pc1, length_aitFrags], hin, g0⟩

/-- The search returned `m ≠ 0`: read one more bit. -/
theorem test_more {u : Config} {p rest : Word} {m : ℕ} (hm : m ≠ 0)
    (hu : AtTest (addr (aitFrags c₁ c₂)) u p rest m) :
    (rest = [] → ∀ n, run (aitProg c₁ c₂) n u ≠ .halt) ∧
    ∀ b rest', rest = b :: rest' → ∃ u', Reach (aitProg c₁ c₂) u u' ∧
      AtLoop (addr (aitFrags c₁ c₂)) u' (p ++ [b]) rest' := by
  obtain ⟨hpc, h0, hin, hsz, h1, h2, h3, h4⟩ := hu
  set A := addr (aitFrags c₁ c₂)
  have hcode : CodeAt (aitProg c₁ c₂).body.toList A (A 2) aitTest := codeAt_ait c₁ c₂ 2 (by omega)
  have hne : ¬ u.get 0 % 128 = 2 % 128 := by rw [h0]; exact fun h => hm ((outVal_mod m).1 h)
  have r0 := Reach.frag hcode (j := 0) rfl (c := u) (by simp [hpc]) (c' := u.adv)
    (by simp [AInstr.resolve, exec, Config.val, Operand.eval, hne]) (Reach.refl _ _)
  have s1 := step_frag hcode (j := 1) rfl (c := u.adv) (by simp [hpc])
  simp only [AInstr.resolve, exec, Config.input_adv, hin] at s1
  refine ⟨fun hr => r0.not_halts (never_halts_of_step (by simp [s1, hr]) (by simp [s1, hr])),
    fun b rest' hr => ?_⟩
  subst hr
  simp only at s1
  set u2 : Config := { (u.adv.put 5 (if b = true then 1 else 0)).adv with input := rest' }
  have g5 : u2.get 5 = if b = true then 1 else 0 := Config.get_put_self (by simp; omega)
  have gr : ∀ r, r ≠ 5 → u2.get r = u.get r := fun r hr => Config.get_put_ne (Ne.symm hr)
  have sz2 : u2.regs.size = 6 := by simp [u2, hsz]
  have r2 : Reach (aitProg c₁ c₂) u2 { u2 with pc := A 2 + if b then 5 else 3 } := by
    refine Reach.frag hcode (j := 2) rfl (by simp [u2, hpc]) ?_ (Reach.refl _ _)
    simp only [AInstr.resolve, Lbl.resolve, exec, Config.val, Operand.eval, g5]
    cases b <;> simp [Config.adv, u2, hpc]
  have hj : aitTest[if b then 5 else 3]? = some (.left 4 (.const (symΓ (bitΓ b)))) := by
    cases b <;> rfl
  have hj1 : aitTest[(if b then 5 else 3) + 1]? = some (.goto (.ext 1)) := by cases b <;> rfl
  refine ⟨_, r0.trans <| Reach.step s1 <| r2.trans <|
    Reach.frag hcode hj rfl rfl <| Reach.frag hcode hj1 (by simp; omega) rfl (Reach.refl _ _),
    rfl, rfl, by simp [sz2], by simp [gr, h1], by simp [gr, h2], by simp [gr, h3], ?_⟩
  rw [enc_num]
  simp [gr, h4, sz2, Config.val, Operand.eval]

/-- The final `%`: it halts exactly when all the data has been read. -/
theorem final_step {u : Config} (hpc : u.pc = addr (aitFrags c₁ c₂) (aitFrags c₁ c₂).length) :
    Chaitin.step (aitProg c₁ c₂) u = if u.input = [] then .halt else .fatal := by
  have hh := Asm.program_halt 6 (aitFrags c₁ c₂)
  simp only [Chaitin.step, hpc, aitProg, hh, exec]

/-- One round of the loop, having read `p` with `rest` to come. If `C p` is defined, `U` reaches
the final `%` with its value in `a`. If not, `U` never halts when no extension of `p` is in the
domain or no data is left, and otherwise it reads one more bit and loops. -/
theorem loop_step (h₁ : ∀ n, c₁.eval [n] = pure <$> s n)
    (h₂ : ∀ n, c₂.eval [n] = pure <$> C (pre n)) (hs : DomSearch C s) {u : Config}
    {p rest : Word} (hu : AtLoop (addr (aitFrags c₁ c₂)) u p rest) :
    (∀ v ∈ C p, ∃ u', Reach (aitProg c₁ c₂) u u' ∧
      u'.pc = addr (aitFrags c₁ c₂) (aitFrags c₁ c₂).length ∧ u'.input = rest ∧
      u'.get 0 = outVal v) ∧
    (¬ (C p).Dom → (rest = [] ∨ ¬ ∃ w, (C (p ++ w)).Dom) →
      ∀ n, run (aitProg c₁ c₂) n u ≠ .halt) ∧
    (¬ (C p).Dom → (∃ w, (C (p ++ w)).Dom) → ∀ b rest', rest = b :: rest' →
      ∃ u', Reach (aitProg c₁ c₂) u u' ∧
        AtLoop (addr (aitFrags c₁ c₂)) u' (p ++ [b]) rest') := by
  obtain ⟨hsd, hsv⟩ := loop_search (c₂ := c₂) h₁ hu
  have hdom : (s (num p)).Dom ↔ ∃ w, (C (p ++ w)).Dom := by rw [hs.dom, pre_num]
  have hzero : ∀ m ∈ s (num p), (m = 0 ↔ (C p).Dom) := by
    intro m hm; rw [hs.zero _ m hm, pre_num]
  refine ⟨fun v hv => ?_, fun hnd hr => ?_, fun hnd hw b rest' hr => ?_⟩
  · have hd := Part.dom_iff_mem.2 ⟨v, hv⟩
    obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 (hdom.2 ⟨[], by simpa using hd⟩)
    obtain ⟨u1, r1, hu1⟩ := hsv m hm
    rw [(hzero m hm).2 hd] at hu1
    obtain ⟨u2, r2, h⟩ := (test_zero h₂ hu1).2 v hv
    exact ⟨u2, r1.trans r2, h⟩
  · by_cases hd : (s (num p)).Dom
    · obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 hd
      obtain ⟨u1, r1, hu1⟩ := hsv m hm
      exact r1.not_halts ((test_more (mt (hzero m hm).1 hnd) hu1).1
        (hr.resolve_right (not_not.2 (hdom.1 hd))))
    · exact hsd hd
  · obtain ⟨m, hm⟩ := Part.dom_iff_mem.1 (hdom.2 hw)
    obtain ⟨u1, r1, hu1⟩ := hsv m hm
    obtain ⟨u2, r2, hu2⟩ := (test_more (mt (hzero m hm).1 hnd) hu1).2 b rest' hr
    exact ⟨u2, r1.trans r2, hu2⟩

/-- From the loop, having read `p` with `rest` to come: if `C (p ++ rest)` is defined, `U`
reads exactly `rest` and halts with its value in `a`; if not, `U` never halts. -/
theorem from_loop (h₁ : ∀ n, c₁.eval [n] = pure <$> s n)
    (h₂ : ∀ n, c₂.eval [n] = pure <$> C (pre n)) (hpf : PrefixFree fun x => (C x).Dom)
    (hs : DomSearch C s) :
    ∀ rest p u, AtLoop (addr (aitFrags c₁ c₂)) u p rest →
      (∀ v ∈ C (p ++ rest), ∃ u', Reach (aitProg c₁ c₂) u u' ∧
        Chaitin.step (aitProg c₁ c₂) u' = .halt ∧ u'.get 0 = outVal v) ∧
      (¬ (C (p ++ rest)).Dom → ∀ n, run (aitProg c₁ c₂) n u ≠ .halt) := by
  intro rest
  induction rest with
  | nil =>
    intro p u hu
    obtain ⟨hfin, hnh, -⟩ := loop_step h₁ h₂ hs hu
    simp only [List.append_nil]
    refine ⟨fun v hv => ?_, fun hnd => hnh hnd (.inl rfl)⟩
    obtain ⟨u', r, pc', in', g⟩ := hfin v hv
    exact ⟨u', r, by rw [final_step pc', in']; rfl, g⟩
  | cons b rest ih =>
    intro p u hu
    obtain ⟨hfin, hnh, hmore⟩ := loop_step h₁ h₂ hs hu
    have hpd : (C (p ++ b :: rest)).Dom → ¬ (C p).Dom := fun h hp =>
      List.cons_ne_nil b rest (hpf p _ hp h)
    have ih' : ∀ u', AtLoop (addr (aitFrags c₁ c₂)) u' (p ++ [b]) rest → _ := fun u' h => by
      simpa using ih (p ++ [b]) u' h
    refine ⟨fun v hv => ?_, fun hnd => ?_⟩
    · have hd := Part.dom_iff_mem.2 ⟨v, hv⟩
      obtain ⟨u2, r2, hu2⟩ := hmore (hpd hd) ⟨_, hd⟩ b rest rfl
      obtain ⟨u3, r3, h3⟩ := (ih' u2 hu2).1 v hv
      exact ⟨u3, r2.trans r3, h3⟩
    · by_cases hp : (C p).Dom
      · obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 hp
        obtain ⟨u', r, pc', in', -⟩ := hfin v hv
        exact r.not_halts
          (never_halts_of_step (by simp [final_step pc', in']) (by simp [final_step pc', in']))
      by_cases hw : ∃ w, (C (p ++ w)).Dom
      · obtain ⟨u2, r2, hu2⟩ := hmore hp hw b rest rfl
        exact r2.not_halts ((ih' u2 hu2).2 hnd)
      · exact hnh hp (.inr hw)

end Run

/-- The program for search code `c₁` and output code `c₂`, on data `x`. -/
theorem aitProg_spec {c₁ c₂ : ToPartrec.Code} {s : ℕ →. ℕ} {C : Word →. ℕ}
    (h₁ : ∀ n, c₁.eval [n] = pure <$> s n) (h₂ : ∀ n, c₂.eval [n] = pure <$> C (pre n))
    (hpf : PrefixFree fun x => (C x).Dom) (hs : DomSearch C s) (x : Word) :
    (Halts ((aitProg c₁ c₂).render.toBits ++ x) ↔ (C x).Dom) ∧
      ∀ v ∈ C x, HaltsWith ((aitProg c₁ c₂).render.toBits ++ x) (outVal v) := by
  have hdec := decode_render _ (aitProg_WF c₁ c₂) x
  obtain ⟨u, ⟨j, hj⟩, hu⟩ := ait_start (c₁ := c₁) (c₂ := c₂) x
  obtain ⟨hv, hnd⟩ := from_loop h₁ h₂ hpf hs x [] u hu
  simp only [List.nil_append] at hv hnd
  have hout : ∀ v ∈ C x, HaltsWith ((aitProg c₁ c₂).render.toBits ++ x) (outVal v) := by
    intro v hvx
    obtain ⟨u', ⟨k, hk⟩, hs', hg⟩ := hv v hvx
    exact ⟨_, _, hdec, j + k, u', by rw [run_add, hj]; exact hk, hs', hg⟩
  refine ⟨⟨fun hh => ?_, fun hd => ?_⟩, hout⟩
  · by_contra hnd'
    obtain ⟨P, d, hd, k, hk⟩ := hh
    rw [hdec] at hd
    cases hd
    exact never_halts_of_reach hj (hnd hnd') k hk
  · obtain ⟨v, hvx⟩ := Part.dom_iff_mem.1 hd
    exact (hout v hvx).halts

/-! ## Universality -/

/-- The program behind `U_ait_universal`: a well-formed program whose text, followed by `x`,
halts exactly when `C x` is defined, with `outVal (C x)` in register `a`. -/
theorem U_ait_program (C : Word →. ℕ) (hC : Partrec C) (hpf : PrefixFree fun x => (C x).Dom) :
    ∃ P : Program, P.WF = true ∧ ∀ x : Word,
      (Halts (P.render.toBits ++ x) ↔ (C x).Dom) ∧
        ∀ m ∈ C x, HaltsWith (P.render.toBits ++ x) (outVal m) := by
  obtain ⟨s, hsp, hs⟩ := exists_domSearch hC hpf
  have hg : Partrec fun N => C (pre N) := hC.comp pre_computable
  obtain ⟨c₁, hc₁⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 hsp)
  obtain ⟨c₂, hc₂⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 hg)
  refine ⟨aitProg c₁ c₂, aitProg_WF c₁ c₂, aitProg_spec (fun n => ?_) (fun n => ?_) hpf hs⟩
  · exact hc₁ ⟨[n], rfl⟩
  · exact hc₂ ⟨[n], rfl⟩

/-- **`U` is universal for prefix-free machines.** For every partial computable `C` with a
prefix-free domain there is a program text `σ` such that `U` halts on `σ` followed by `x`
exactly when `C x` is defined, and then register `a` holds `outVal (C x)`. -/
theorem U_ait_universal (C : Word →. ℕ) (hC : Partrec C) (hpf : PrefixFree fun x => (C x).Dom) :
    ∃ σ : Text, ∀ x : Word,
      (Halts (σ.toBits ++ x) ↔ (C x).Dom) ∧ ∀ m ∈ C x, HaltsWith (σ.toBits ++ x) (outVal m) := by
  obtain ⟨P, -, hP⟩ := U_ait_program C hC hpf
  exact ⟨P.render, hP⟩

/-- Milestone 2 as an equation of partial functions. -/
theorem U_ait_computes (C : Word →. ℕ) (hC : Partrec C) (hpf : PrefixFree fun x => (C x).Dom) :
    ∃ σ : Text, ∀ x : Word, Uf (σ.toBits ++ x) = C x := by
  obtain ⟨σ, hσ⟩ := U_ait_universal C hC hpf
  exact ⟨σ, fun x => Uf_eq_of (hσ x).1 (hσ x).2⟩

/-! ## Complexity -/

/-- **Invariance.** For every partial computable `C` with a prefix-free domain, there is a
program text `σ` with `K_U(y) ≤ K_C(y) + 7·|σ|` for every `y`. -/
theorem K_invariance (C : Word →. ℕ) (hC : Partrec C) (hpf : PrefixFree fun x => (C x).Dom) :
    ∃ σ : Text, ∀ y, K Uf y ≤ K C y + 7 * σ.length := by
  obtain ⟨σ, hσ⟩ := U_ait_computes C hC hpf
  refine ⟨σ, fun y => ?_⟩
  rw [K, ENat.iInf₂_add]
  refine le_iInf₂ fun w hw => ?_
  refine (iInf₂_le (σ.toBits ++ w) (by rw [hσ]; exact hw)).trans ?_
  simp [length_toBits, add_comm]

end Chaitin.Universal
