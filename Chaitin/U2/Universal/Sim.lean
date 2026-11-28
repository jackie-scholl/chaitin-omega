import Chaitin.U2.Universal.Macros
import Chaitin.Universal.Render
import Chaitin.Run

/-!
# U2 simulates `U`

`sim P` is a U2 program that runs the `U` program `P` with `N` registers. Register `r < N` of
`U` is register `r` of U2, register `N` stays `0`, and the macro scratch registers are
`M = N + 1` to `M + 5`. Instruction `p` of `P` becomes a block of 64 instructions at label
`addr M p = M + 6 + 64 p`, after the prologue `&a,0…` for the `M + 6` registers:

| `U`        | U2 block                                                        |
|------------|-----------------------------------------------------------------|
| `?l`       | jump to block `l`                                               |
| `^r,l`     | `r := p + 1`, jump to block `l`                                 |
| `@r`       | `T := 64 r + M + 6`, jump to `T` (illegal exactly when `r` is past the end) |
| `=r,x,l`   | `D := r % 128`, compare with `x % 128`, jump to block `l` or `p + 1` |
| `#r,x,l`   | the same, with the targets exchanged                            |
| `)r`       | `r := r / 128` by `divmod`                                      |
| `(r,x`     | `D := x % 128`, seven doublings of `r`, `r := r + D`, and `x := x / 128` for a register `x` |
| `&r,x` `!r` | the same instruction                                           |
| `/`        | jump to block `p + 1`                                           |
| `%`        | jump to the block's last instruction, `%`                       |

Each block jumps on to the next one explicitly, and its unused tail is filler. The only `%`
is the last instruction of the last block, the block of `P`'s final `halt`.

`sim_run` proves that one step of `U` is at least one step of U2, so that `U` halts on some
data, with some value in register `a`, exactly when `sim P` does.
-/

namespace Chaitin.U2.Universal

open Chaitin.U2

/-! ## The translation -/

/-- The label of the block for instruction `p`. -/
def addr (M p : Nat) : Nat := M + 6 + 64 * p

def opArg : Chaitin.Operand → Arg
  | .reg r => .reg r
  | .const k => .const k

/-- Seven doublings: `r := 128 r`. -/
def dbl7 (r : Nat) : List Instr := List.replicate 7 (.add r (.reg r))

/-- The code for instruction `i` at `U` label `p`, before padding; `halt` is handled by
`blk`. -/
def code (M p : Nat) : Chaitin.Instr → List Instr
  | .goto l => jmpTo M (addr M l)
  | .jump r l => [.set r (.const (p + 1))] ++ jmpTo M (addr M l)
  | .goback r =>
    [.set M (.reg r)] ++ List.replicate 6 (.add M (.reg M)) ++
      [.add M (.const (M + 6)), .eq M (.reg M) M]
  | .eq r (.reg x) l =>
    divmod M (addr M p) r ++ [.set (M + 5) (.reg (M + 3))] ++ divmod M (addr M p + 16) x ++
      [.set M (.const (addr M l)), .eq (M + 5) (.reg (M + 3)) M] ++ jmpTo M (addr M (p + 1))
  | .eq r (.const k) l =>
    divmod M (addr M p) r ++ [.set M (.const (addr M l)), .eq (M + 3) (.const (k % 128)) M] ++
      jmpTo M (addr M (p + 1))
  | .neq r (.reg x) l =>
    divmod M (addr M p) r ++ [.set (M + 5) (.reg (M + 3))] ++ divmod M (addr M p + 16) x ++
      [.set M (.const (addr M (p + 1))), .eq (M + 5) (.reg (M + 3)) M] ++ jmpTo M (addr M l)
  | .neq r (.const k) l =>
    divmod M (addr M p) r ++
      [.set M (.const (addr M (p + 1))), .eq (M + 3) (.const (k % 128)) M] ++ jmpTo M (addr M l)
  | .right r => divmod M (addr M p) r ++ [.set r (.reg (M + 2))] ++ jmpTo M (addr M (p + 1))
  | .left r (.reg x) =>
    divmod M (addr M p) x ++ dbl7 r ++ [.add r (.reg (M + 3))] ++ divmod M (addr M p + 23) x ++
      [.set x (.reg (M + 2))] ++ jmpTo M (addr M (p + 1))
  | .left r (.const k) => dbl7 r ++ [.add r (.const (k % 128))] ++ jmpTo M (addr M (p + 1))
  | .set r x => [.set r (opArg x)] ++ jmpTo M (addr M (p + 1))
  | .read r => [.read r] ++ jmpTo M (addr M (p + 1))
  | .dump => jmpTo M (addr M (p + 1))
  | .halt => []

def filler (M : Nat) : Instr := .set (M + 1) (.const 0)

/-- The block of 64 instructions for instruction `i` at `U` label `p`. -/
def blk (M p : Nat) : Chaitin.Instr → List Instr
  | .halt => jmpTo M (addr M p + 63) ++ List.replicate 61 (filler M) ++ [.halt]
  | i => code M p i ++ List.replicate (64 - (code M p i).length) (filler M)

def blocks (M : Nat) : Nat → List Chaitin.Instr → List Instr
  | _, [] => []
  | p, i :: is => blk M p i ++ blocks M (p + 1) is

/-- The U2 program that simulates `P`. -/
def sim (P : Chaitin.Program) : Program :=
  ⟨(U2.prologue (P.init.size + 7) ++ blocks (P.init.size + 1) 0 P.body.toList).toArray,
    P.init.size + 7⟩

/-! ## Layout -/

theorem length_code_le (M p : Nat) (i : Chaitin.Instr) : (code M p i).length ≤ 64 := by
  cases i with
  | eq r x l => cases x <;> simp [code, jmpTo]
  | neq r x l => cases x <;> simp [code, jmpTo]
  | left r x => cases x <;> simp [code, jmpTo, dbl7]
  | _ => simp [code, jmpTo]

@[simp] theorem length_blk (M p : Nat) (i : Chaitin.Instr) : (blk M p i).length = 64 := by
  have := length_code_le M p i
  cases i <;> simp [blk, jmpTo] <;> omega

theorem length_blocks (M : Nat) : ∀ p (is : List Chaitin.Instr),
    (blocks M p is).length = 64 * is.length
  | _, [] => rfl
  | p, i :: is => by simp [blocks, length_blocks M (p + 1) is]; omega

theorem getElem?_blocks (M : Nat) : ∀ (p : Nat) (is : List Chaitin.Instr) (j : Nat)
    (hj : j < is.length) (k : Nat), k < 64 →
    (blocks M p is)[64 * j + k]? = (blk M (p + j) is[j])[k]?
  | _, [], _, hj, _, _ => by simp at hj
  | p, i :: is, 0, _, k, hk => by
    simp only [blocks, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero, Nat.add_zero]
    rw [List.getElem?_append_left (by simp [hk])]
  | p, i :: is, j + 1, hj, k, hk => by
    simp only [blocks, List.getElem_cons_succ]
    rw [List.getElem?_append_right (by simp; omega), length_blk,
      show 64 * (j + 1) + k - 64 = 64 * j + k by omega,
      getElem?_blocks M (p + 1) is j (by simpa using hj) k hk, Nat.add_right_comm, Nat.add_assoc]

theorem size_sim (P : Chaitin.Program) :
    (sim P).body.size = addr (P.init.size + 1) P.body.size := by
  simp [sim, U2.prologue, length_blocks, addr]

theorem codeAt_blk (P : Chaitin.Program) {p : Nat} {i : Chaitin.Instr} (hi : P.body[p]? = some i) :
    CodeAt (sim P) (addr (P.init.size + 1) p) (blk (P.init.size + 1) p i) := by
  obtain ⟨hp, rfl⟩ := Array.getElem?_eq_some_iff.1 hi
  intro k hk
  have hk' : k < 64 := by simpa using hk
  have hb := getElem?_blocks (P.init.size + 1) 0 P.body.toList p (by simpa using hp) k hk'
  simp only [Nat.zero_add, Array.getElem_toList] at hb
  rw [← List.getElem?_eq_getElem hk, ← hb]
  show (U2.prologue _ ++ blocks _ 0 P.body.toList).toArray[_]? = _
  rw [List.getElem?_toArray, List.getElem?_append_right (by simp [U2.prologue, addr]; omega)]
  congr 1
  simp [U2.prologue, addr]; omega

/-! ## One step -/

/-- The U2 configuration `c2` stands for the `U` configuration `c` of a program with `N`
registers: at the block for `c.pc`, with the same data and the same registers below `N + 1`. -/
structure Rel (N : Nat) (c : Chaitin.Config) (c2 : Config) : Prop where
  pc : c2.pc = addr (N + 1) c.pc
  input : c2.input = c.input
  size : c2.regs.size = N + 7
  usize : c.regs.size = N
  regs : ∀ r, r < N + 1 → c2.get r = c.get r

/-- `Q` holds the block for instruction `i` at `U` label `p < n`, and has the size of the
simulation of a program of `n` instructions. -/
structure At (N n : Nat) (Q : Program) (p : Nat) (i : Chaitin.Instr) : Prop where
  code : CodeAt Q (addr (N + 1) p) (blk (N + 1) p i)
  size : Q.body.size = addr (N + 1) n
  lt : p < n

variable {N n p : Nat} {Q : Program} {c : Chaitin.Config} {c2 : Config} {i : Chaitin.Instr}
  {r l k : Nat}

theorem regs_put' {c : Chaitin.Config} {d : Config} {r : Nat}
    (hregs : ∀ r', r' < N + 1 → r' ≠ r → d.get r' = c.get r')
    (hd : N + 1 ≤ d.regs.size) (hc : c.regs.size = N) (hr : r < N) (v : Nat) :
    ∀ r', r' < N + 1 → (d.put r v).get r' = (c.put r v).get r' := by
  intro r' hr'
  by_cases h : r' = r
  · subst h
    rw [get_put_self (by omega), Chaitin.Config.get_put_self (by omega)]
  · rw [get_put_ne (Ne.symm h), Chaitin.Config.get_put_ne (Ne.symm h), hregs r' hr' h]

theorem regs_put {c : Chaitin.Config} {d : Config} (hregs : ∀ r, r < N + 1 → d.get r = c.get r)
    (hd : N + 1 ≤ d.regs.size) (hc : c.regs.size = N) {r : Nat} (hr : r < N) (v : Nat) :
    ∀ r', r' < N + 1 → (d.put r v).get r' = (c.put r v).get r' :=
  regs_put' (fun r' h _ => hregs r' h) hd hc hr v

theorem val_opArg (hr : Rel N c c2) {x : Chaitin.Operand} (hx : x.ok N = true) :
    c2.val (opArg x) = c.val x := by
  cases x with
  | reg r =>
    simp only [Chaitin.Operand.ok, decide_eq_true_eq] at hx
    exact hr.regs r (by omega)
  | const k => rfl

/-- The jump at the end of a block, to the block for `c'.pc`. -/
theorem finish_jmp (hA : At N n Q p i) {q v : Nat} (hj : CodeAt Q q (jmpTo (N + 1) (addr (N + 1) v)))
    (hv : v < n) {c' : Chaitin.Config} {d : Config} (hd : d.pc = q) (hsz : d.regs.size = N + 7)
    (hin : d.input = c'.input) (hcp : c'.pc = v) (husz : c'.regs.size = N)
    (hregs : ∀ r, r < N + 1 → d.get r = c'.get r) : ∃ d', Reach1 Q d d' ∧ Rel N c' d' := by
  refine ⟨_, jmpTo_run hj hd (by omega) (by rw [hA.size]; simp [addr]; omega), ?_⟩
  refine ⟨by simp [hcp], by simp [hin], by simp [hsz], husz, fun r hr => ?_⟩
  simp only [get_mk]
  rw [get_put_ne (by omega)]
  exact hregs r hr

theorem sim_set {x : Chaitin.Operand} (hA : At N n Q p (.set r x)) (hr : Rel N c c2) (hpc : c.pc = p) (hrN : r < N)
    (hx : x.ok N = true) (hp : p + 1 < n) :
    ∃ c2', Reach1 Q c2 c2' ∧ Rel N (c.put r (c.val x)).adv c2' := by
  have h : CodeAt Q (addr (N + 1) p) ([.set r (opArg x)] ++ jmpTo (N + 1) (addr (N + 1) (p + 1))) :=
    hA.code.left
  have hpc2 : c2.pc = addr (N + 1) p := by rw [hr.pc, hpc]
  obtain ⟨d', r2, hd'⟩ := finish_jmp hA h.right hp (d := (c2.put r (c2.val (opArg x))).adv)
    (c' := (c.put r (c.val x)).adv)
    (by simp [hpc2]) (by simp [hr.size]) (by simp [hr.input]) (by simp [hpc])
    (by simp [hr.usize]) (fun r' hr' => by
      simp only [get_adv, Chaitin.Config.get_adv]
      rw [regs_put hr.regs (by rw [hr.size]; omega) hr.usize hrN _ r' hr', val_opArg hr hx])
  exact ⟨d', Reach1.at h (j := 0) rfl (by simp [hpc2]) (exec_set _ _ _ _) (Reach.of_reach1 r2), hd'⟩

/-- What one step of `U` with result `res` gives in U2: a step that goes on is at least one
step of U2, a halt is a halt with the same register `a`, and a failure is never a halt. -/
def SimOK (N : Nat) (Q : Program) (c : Chaitin.Config) (c2 : Config) : Chaitin.Result → Prop
  | .next c' => ∃ c2', Reach1 Q c2 c2' ∧ Rel N c' c2'
  | .halt => ∃ c2', Reach Q c2 c2' ∧ U2.step Q c2' = .halt ∧ c2'.get 0 = c.get 0
  | .fatal | .eof => ∀ m, run Q m c2 ≠ .halt

theorem Rel.pc_at (hr : Rel N c c2) (hpc : c.pc = p) : c2.pc = addr (N + 1) p := by
  rw [hr.pc, hpc]

theorem sim_read (hA : At N n Q p (.read r)) (hr : Rel N c c2) (hpc : c.pc = p) (hrN : r < N)
    (hp : p + 1 < n) (P : Chaitin.Program) : SimOK N Q c c2 (Chaitin.exec P (.read r) c) := by
  have h : CodeAt Q (addr (N + 1) p) ([.read r] ++ jmpTo (N + 1) (addr (N + 1) (p + 1))) :=
    hA.code.left
  have hpc2 := hr.pc_at hpc
  cases hin : c.input with
  | nil =>
    have hs : U2.step Q c2 = .eof := by
      rw [step_at h (j := 0) rfl (by simp [hpc2])]; simp [exec, hr.input, hin]
    simp only [Chaitin.exec, hin, SimOK]
    exact not_halts_of_step (by simp [hs]) (by simp [hs])
  | cons b bs =>
    simp only [Chaitin.exec, hin, SimOK]
    have hb : (if b = true then 1 else 0) = b.toNat := by cases b <;> rfl
    obtain ⟨d', r2, hd'⟩ := finish_jmp hA h.right hp
      (d := { (c2.put r b.toNat).adv with input := bs })
      (c' := { (c.put r (if b = true then 1 else 0)).adv with input := bs })
      (by simp [hpc2]) (by simp [hr.size]) rfl (by simp [hpc]) (by simp [hr.usize])
      (fun r' hr' => by
        simp only [get_mk, get_adv, Chaitin.Config.get_mk, Chaitin.Config.get_adv, hb]
        exact regs_put hr.regs (by rw [hr.size]; omega) hr.usize hrN _ r' hr')
    exact ⟨d', Reach1.at h (j := 0) rfl (by simp [hpc2]) (by simp [exec, hr.input, hin])
      (Reach.of_reach1 r2), hd'⟩

theorem sim_goto (hA : At N n Q p (.goto l)) (hr : Rel N c c2) (hpc : c.pc = p) (hl : l < n) :
    ∃ c2', Reach1 Q c2 c2' ∧ Rel N { c with pc := l } c2' :=
  finish_jmp hA (hA.code.left : CodeAt Q _ (jmpTo (N + 1) (addr (N + 1) l))) hl (d := c2)
    (hr.pc_at hpc) hr.size hr.input rfl hr.usize hr.regs

theorem sim_dump (hA : At N n Q p .dump) (hr : Rel N c c2) (hpc : c.pc = p) (hp : p + 1 < n) :
    ∃ c2', Reach1 Q c2 c2' ∧ Rel N c.adv c2' :=
  finish_jmp hA (hA.code.left : CodeAt Q _ (jmpTo (N + 1) (addr (N + 1) (p + 1)))) hp (d := c2)
    (hr.pc_at hpc) hr.size hr.input (by simp [hpc]) hr.usize hr.regs

theorem sim_jump (hA : At N n Q p (.jump r l)) (hr : Rel N c c2) (hpc : c.pc = p) (hrN : r < N)
    (hl : l < n) : ∃ c2', Reach1 Q c2 c2' ∧ Rel N { c.put r (c.pc + 1) with pc := l } c2' := by
  have h : CodeAt Q (addr (N + 1) p) ([.set r (.const (p + 1))] ++ jmpTo (N + 1) (addr (N + 1) l)) :=
    hA.code.left
  have hpc2 := hr.pc_at hpc
  obtain ⟨d', r2, hd'⟩ := finish_jmp hA h.right hl (d := (c2.put r (p + 1)).adv)
    (c' := { c.put r (c.pc + 1) with pc := l })
    (by simp [hpc2]) (by simp [hr.size]) (by simp [hr.input]) rfl (by simp [hr.usize])
    (fun r' hr' => by
      simp only [get_adv, Chaitin.Config.get_mk, hpc]
      exact regs_put hr.regs (by rw [hr.size]; omega) hr.usize hrN _ r' hr')
  exact ⟨d', Reach1.at h (j := 0) rfl (by simp [hpc2]) (exec_set _ _ _ _) (Reach.of_reach1 r2), hd'⟩

theorem sim_goback (hA : At N n Q p (.goback r)) (hr : Rel N c c2) (hpc : c.pc = p) (hrN : r < N)
    (P : Chaitin.Program) (hn : P.body.size = n) :
    SimOK N Q c c2 (Chaitin.exec P (.goback r) c) := by
  have h : CodeAt Q (addr (N + 1) p) ([.set (N + 1) (.reg r)] ++
      List.replicate 6 (.add (N + 1) (.reg (N + 1))) ++
      [.add (N + 1) (.const (N + 1 + 6)), .eq (N + 1) (.reg (N + 1)) (N + 1)]) := hA.code.left
  have hpc2 := hr.pc_at hpc
  obtain ⟨d2, r2, p2, i2, z2, g2, k2⟩ := dbl_run 6 _ h.left.right
    (c2.put (N + 1) (c2.get r)).adv (by simp [hpc2]) (by simp [hr.size])
  have r3 := Reach.at h (j := 7) rfl (c := d2) (by simp [p2]) (exec_add _ _ _ _) (Reach.refl _ _)
  have r1 := Reach.at h (j := 0) rfl (by simp [hpc2]) (exec_set _ _ _ _) (r2.trans r3)
  generalize hd3 : (d2.put (N + 1) (d2.get (N + 1) + Config.val d2 (.const (N + 1 + 6)))).adv = d3
    at r1
  have hz2 : N + 1 < d2.regs.size := by rw [z2]; simp [hr.size]
  have hT : d3.get (N + 1) = addr (N + 1) (c.get r) := by
    rw [← hd3, get_adv, get_put_self hz2, g2, get_adv, get_put_self (by simp [hr.size]), val_const,
      hr.regs r (by omega)]
    simp [addr]; omega
  have hs : U2.step Q d3 = exec Q (.eq (N + 1) (.reg (N + 1)) (N + 1)) d3 :=
    step_at h (j := 8) rfl (by rw [← hd3]; simp [p2])
  have hsize : Q.body.size = addr (N + 1) n := hA.size
  by_cases hlt : c.get r < P.body.size
  · simp only [Chaitin.exec, hlt, ↓reduceIte, SimOK]
    refine ⟨{ d3 with pc := d3.get (N + 1) }, Reach.trans1 r1 (Reach1.step (by
      rw [hs]; exact exec_eq_jump _ rfl (by rw [hT, hsize]; simp [addr]; omega)) (Reach.refl _ _)),
      by simp [hT], by rw [← hd3]; simp [i2, hr.input], by rw [← hd3]; simp [z2, hr.size],
      hr.usize, fun r' hr' => ?_⟩
    simp only [get_mk, Chaitin.Config.get_mk]
    rw [← hd3, get_adv, get_put_ne (by omega), k2 r' (by omega), get_adv, get_put_ne (by omega)]
    exact hr.regs r' hr'
  · simp only [Chaitin.exec, hlt, ↓reduceIte, SimOK]
    refine r1.not_halts (not_halts_of_step ?_ ?_) <;>
      rw [hs, exec_eq_fatal _ rfl (by rw [hT, hsize]; simp [addr]; omega)] <;> simp

theorem CodeAt.right' {P : Program} {p q : Nat} {is js : List Instr} (h : CodeAt P p (is ++ js))
    (hq : q = p + is.length) : CodeAt P q js := hq ▸ h.right

/-- The registers below `N + 1` agree. -/
def Agr (N : Nat) (d : Config) (c : Chaitin.Config) : Prop := ∀ r, r < N + 1 → d.get r = c.get r

theorem Agr.kept {d d' : Config} {c : Chaitin.Config} (ha : Agr N d c)
    (hk : ∀ r, Kept (N + 1) r → d'.get r = d.get r) : Agr N d' c :=
  fun r hr => (hk r ⟨by omega, by omega, by omega, by omega⟩).trans (ha r hr)

theorem Agr.put {d : Config} {c : Chaitin.Config} (ha : Agr N d c) (hd : N + 1 ≤ d.regs.size)
    (hc : c.regs.size = N) {r : Nat} (hr : r < N) (v : Nat) :
    Agr N (d.put r v).adv (c.put r v) := fun r' hr' => by
  rw [get_adv]; exact regs_put ha hd hc hr v r' hr'

/-- The comparison at the end of `=` and `#`: `T := addr v₁`, then go to block `v₁` if
`R = X`, and to block `v₂` if not. -/
theorem branch (hA : At N n Q p i) {q v₁ v₂ rA : Nat} {xB : Arg}
    (hq : CodeAt Q q ([.set (N + 1) (.const (addr (N + 1) v₁)), .eq rA xB (N + 1)] ++
      jmpTo (N + 1) (addr (N + 1) v₂)))
    (hrA : rA ≠ N + 1) (hxB : ∀ r, xB = .reg r → r ≠ N + 1) (hv₁ : v₁ < n) (hv₂ : v₂ < n)
    {d : Config} (hd : d.pc = q) (hsz : d.regs.size = N + 7) (ha : Agr N d c)
    {c₁ c₂ : Chaitin.Config} (h₁ : c₁.pc = v₁) (h₂ : c₂.pc = v₂) (hr₁ : c₁.regs = c.regs)
    (hr₂ : c₂.regs = c.regs) (hu : c.regs.size = N) (hi₁ : c₁.input = d.input)
    (hi₂ : c₂.input = d.input) :
    (d.get rA = d.val xB → ∃ d', Reach1 Q d d' ∧ Rel N c₁ d') ∧
      (d.get rA ≠ d.val xB → ∃ d', Reach1 Q d d' ∧ Rel N c₂ d') := by
  have hval : (d.put (N + 1) (addr (N + 1) v₁)).adv.val xB = d.val xB := by
    cases xB with
    | reg r => simp only [val_reg, get_adv]; exact get_put_ne (Ne.symm (hxB r rfl))
    | const k => rfl
  have hgA : (d.put (N + 1) (addr (N + 1) v₁)).adv.get rA = d.get rA := by
    rw [get_adv]; exact get_put_ne (Ne.symm hrA)
  have hagr : Agr N (d.put (N + 1) (addr (N + 1) v₁)).adv c := fun r hr => by
    rw [get_adv, get_put_ne (by omega)]; exact ha r hr
  have hT : (d.put (N + 1) (addr (N + 1) v₁)).adv.get (N + 1) = addr (N + 1) v₁ := by
    rw [get_adv]; exact get_put_self (by omega)
  refine ⟨fun heq => ?_, fun hne => ?_⟩
  · refine ⟨_, Reach1.at hq (j := 0) rfl (by simp [hd]) (exec_set _ _ _ _) <|
      Reach.at hq (j := 1) rfl (by simp [hd])
        (exec_eq_jump _ (by simp only [val_const]; rw [hgA, hval]; exact heq)
          (by simp only [val_const]; rw [hT, hA.size]; simp [addr]; omega)) (Reach.refl _ _), ?_⟩
    refine ⟨by simp [hT, h₁], by simp [hi₁], by simp [hsz], by rw [hr₁, hu], fun r hr => ?_⟩
    simp only [get_mk, Chaitin.Config.get, hr₁]
    exact hagr r hr
  · obtain ⟨d', r2, hd'⟩ := finish_jmp hA hq.right hv₂
      (d := (d.put (N + 1) (addr (N + 1) v₁)).adv.adv) (c' := c₂)
      (by simp [hd]) (by simp [hsz]) (by simp [hi₂]) h₂ (by rw [hr₂, hu])
      (fun r hr => by
        simp only [get_adv, Chaitin.Config.get, hr₂]
        exact (get_adv _ r).symm.trans (hagr r hr))
    exact ⟨d', Reach1.at hq (j := 0) rfl (by simp [hd]) (exec_set _ _ _ _) <|
      Reach.at hq (j := 1) rfl (by simp [hd])
        (exec_eq_next _ (by simp only [val_const]; rw [hgA, hval]; exact hne)) (Reach.of_reach1 r2), hd'⟩

theorem sim_eq_const (hA : At N n Q p (.eq r (.const k) l)) (hr : Rel N c c2) (hpc : c.pc = p)
    (hrN : r < N) (hl : l < n) (hp : p + 1 < n) (P : Chaitin.Program) :
    SimOK N Q c c2 (Chaitin.exec P (.eq r (.const k) l) c) := by
  have h : CodeAt Q (addr (N + 1) p) (divmod (N + 1) (addr (N + 1) p) r ++
      ([.set (N + 1) (.const (addr (N + 1) l)), .eq (N + 1 + 3) (.const (k % 128)) (N + 1)] ++
      jmpTo (N + 1) (addr (N + 1) (p + 1)))) := by
    rw [← List.append_assoc]; exact hA.code.left
  obtain ⟨d1, r1, o⟩ := divmod_run h.left (by rw [hA.size]; simp [addr]; omega) (by omega)
    (hr.pc_at hpc) (by rw [hr.size]; omega)
  have hD : d1.get (N + 1 + 3) = c.get r % 128 := by rw [o.digit, hr.regs r (by omega)]
  obtain ⟨hy, hn⟩ := branch hA (h.right' (by simp)) (by omega) (by simp) hl hp o.pc
    (by rw [o.size, hr.size]) (Agr.kept hr.regs o.kept) (c₁ := { c with pc := l })
    (c₂ := c.adv) rfl (by simp [hpc]) rfl rfl hr.usize (by simp [o.input, hr.input])
    (by simp [o.input, hr.input])
  simp only [Chaitin.exec]
  split
  · next hc =>
    obtain ⟨d', r2, hd'⟩ := hy (by rw [hD, val_const]; simpa [Chaitin.Config.val, Chaitin.Operand.eval, Chaitin.Config.get] using hc)
    exact ⟨d', r1.trans (Reach.of_reach1 r2), hd'⟩
  · next hc =>
    obtain ⟨d', r2, hd'⟩ := hn (by rw [hD, val_const]; simpa [Chaitin.Config.val, Chaitin.Operand.eval, Chaitin.Config.get] using hc)
    exact ⟨d', r1.trans (Reach.of_reach1 r2), hd'⟩

theorem sim_neq_const (hA : At N n Q p (.neq r (.const k) l)) (hr : Rel N c c2) (hpc : c.pc = p)
    (hrN : r < N) (hl : l < n) (hp : p + 1 < n) (P : Chaitin.Program) :
    SimOK N Q c c2 (Chaitin.exec P (.neq r (.const k) l) c) := by
  have h : CodeAt Q (addr (N + 1) p) (divmod (N + 1) (addr (N + 1) p) r ++
      ([.set (N + 1) (.const (addr (N + 1) (p + 1))), .eq (N + 1 + 3) (.const (k % 128)) (N + 1)] ++
      jmpTo (N + 1) (addr (N + 1) l))) := by
    rw [← List.append_assoc]; exact hA.code.left
  obtain ⟨d1, r1, o⟩ := divmod_run h.left (by rw [hA.size]; simp [addr]; omega) (by omega)
    (hr.pc_at hpc) (by rw [hr.size]; omega)
  have hD : d1.get (N + 1 + 3) = c.get r % 128 := by rw [o.digit, hr.regs r (by omega)]
  obtain ⟨hy, hn⟩ := branch hA (h.right' (by simp)) (by omega) (by simp) hp hl o.pc
    (by rw [o.size, hr.size]) (Agr.kept hr.regs o.kept) (c₁ := c.adv)
    (c₂ := { c with pc := l }) (by simp [hpc]) rfl rfl rfl hr.usize (by simp [o.input, hr.input])
    (by simp [o.input, hr.input])
  simp only [Chaitin.exec]
  split
  · next hc =>
    obtain ⟨d', r2, hd'⟩ := hy (by rw [hD, val_const]; simpa [Chaitin.Config.val, Chaitin.Operand.eval, Chaitin.Config.get] using hc)
    exact ⟨d', r1.trans (Reach.of_reach1 r2), hd'⟩
  · next hc =>
    obtain ⟨d', r2, hd'⟩ := hn (by rw [hD, val_const]; simpa [Chaitin.Config.val, Chaitin.Operand.eval, Chaitin.Config.get] using hc)
    exact ⟨d', r1.trans (Reach.of_reach1 r2), hd'⟩

/-- `E := r % 128`, then `D := x % 128`. -/
theorem two_digits (hA : At N n Q p i) {r x : Nat} (hrN : r < N) (hxN : x < N)
    (h : CodeAt Q (addr (N + 1) p) (divmod (N + 1) (addr (N + 1) p) r ++
      [.set (N + 1 + 5) (.reg (N + 1 + 3))] ++ divmod (N + 1) (addr (N + 1) p + 16) x))
    (hr : Rel N c c2) (hpc : c.pc = p) :
    ∃ d, Reach Q c2 d ∧ d.pc = addr (N + 1) p + 31 ∧ d.regs.size = N + 7 ∧ d.input = c.input ∧
      Agr N d c ∧ d.get (N + 1 + 5) = c.get r % 128 ∧ d.get (N + 1 + 3) = c.get x % 128 := by
  have hsz : Q.body.size = addr (N + 1) n := hA.size
  have hp := hA.lt
  obtain ⟨d1, r1, o1⟩ := divmod_run h.left.left (by rw [hsz]; simp [addr]; omega) (by omega)
    (hr.pc_at hpc) (by rw [hr.size]; omega)
  have r2 := Reach.at h (j := 15) rfl (c := d1) (by simp [o1.pc]) (exec_set _ _ _ _)
    (Reach.refl _ _)
  have a2 : Agr N (d1.put (N + 1 + 5) (d1.val (.reg (N + 1 + 3)))).adv c := fun r' hr' => by
    rw [get_adv, get_put_ne (by omega)]; exact Agr.kept hr.regs o1.kept r' hr'
  obtain ⟨d3, r3, o3⟩ := divmod_run (c := (d1.put (N + 1 + 5) (d1.val (.reg (N + 1 + 3)))).adv)
    (h.right' (by simp)) (by rw [hsz]; simp [addr]; omega) (by omega) (by simp [o1.pc])
    (by simp [o1.size, hr.size])
  refine ⟨d3, (Reach.of_reach1 r1).trans (r2.trans (Reach.of_reach1 r3)), o3.pc, by simp [o3.size, o1.size, hr.size],
    by simp [o3.input, o1.input, hr.input], Agr.kept a2 o3.kept, ?_, ?_⟩
  · rw [o3.kept _ ⟨by omega, by omega, by omega, by omega⟩, get_adv,
      get_put_self (by simp [o1.size, hr.size]), val_reg, o1.digit, hr.regs r (by omega)]
  · rw [o3.digit, a2 x (by omega)]

theorem sim_eq_reg {x : Nat} (hA : At N n Q p (.eq r (.reg x) l)) (hr : Rel N c c2) (hpc : c.pc = p)
    (hrN : r < N) (hxN : x < N) (hl : l < n) (hp : p + 1 < n) (P : Chaitin.Program) :
    SimOK N Q c c2 (Chaitin.exec P (.eq r (.reg x) l) c) := by
  have h : CodeAt Q (addr (N + 1) p) ((divmod (N + 1) (addr (N + 1) p) r ++
      [.set (N + 1 + 5) (.reg (N + 1 + 3))] ++ divmod (N + 1) (addr (N + 1) p + 16) x) ++
      ([.set (N + 1) (.const (addr (N + 1) l)), .eq (N + 1 + 5) (.reg (N + 1 + 3)) (N + 1)] ++
      jmpTo (N + 1) (addr (N + 1) (p + 1)))) := by
    rw [← List.append_assoc]; exact hA.code.left
  obtain ⟨d, r1, dpc, dsz, din, da, dE, dD⟩ := two_digits hA hrN hxN h.left hr hpc
  obtain ⟨hy, hn⟩ := branch hA (h.right' (by simp)) (by omega) (by simp) hl hp dpc dsz da
    (c₁ := { c with pc := l }) (c₂ := c.adv) rfl (by simp [hpc]) rfl rfl hr.usize (by simp [din])
    (by simp [din])
  simp only [Chaitin.exec]
  split
  · next hc =>
    obtain ⟨d', r2, hd'⟩ := hy (by rw [dE, val_reg, dD]; simpa [Chaitin.Config.val, Chaitin.Operand.eval, Chaitin.Config.get] using hc)
    exact ⟨d', r1.trans1 r2, hd'⟩
  · next hc =>
    obtain ⟨d', r2, hd'⟩ := hn (by rw [dE, val_reg, dD]; simpa [Chaitin.Config.val, Chaitin.Operand.eval, Chaitin.Config.get] using hc)
    exact ⟨d', r1.trans1 r2, hd'⟩

theorem sim_neq_reg {x : Nat} (hA : At N n Q p (.neq r (.reg x) l)) (hr : Rel N c c2) (hpc : c.pc = p)
    (hrN : r < N) (hxN : x < N) (hl : l < n) (hp : p + 1 < n) (P : Chaitin.Program) :
    SimOK N Q c c2 (Chaitin.exec P (.neq r (.reg x) l) c) := by
  have h : CodeAt Q (addr (N + 1) p) ((divmod (N + 1) (addr (N + 1) p) r ++
      [.set (N + 1 + 5) (.reg (N + 1 + 3))] ++ divmod (N + 1) (addr (N + 1) p + 16) x) ++
      ([.set (N + 1) (.const (addr (N + 1) (p + 1))), .eq (N + 1 + 5) (.reg (N + 1 + 3)) (N + 1)] ++
      jmpTo (N + 1) (addr (N + 1) l))) := by
    rw [← List.append_assoc]; exact hA.code.left
  obtain ⟨d, r1, dpc, dsz, din, da, dE, dD⟩ := two_digits hA hrN hxN h.left hr hpc
  obtain ⟨hy, hn⟩ := branch hA (h.right' (by simp)) (by omega) (by simp) hp hl dpc dsz da
    (c₁ := c.adv) (c₂ := { c with pc := l }) (by simp [hpc]) rfl rfl rfl hr.usize (by simp [din])
    (by simp [din])
  simp only [Chaitin.exec]
  split
  · next hc =>
    obtain ⟨d', r2, hd'⟩ := hy (by rw [dE, val_reg, dD]; simpa [Chaitin.Config.val, Chaitin.Operand.eval, Chaitin.Config.get] using hc)
    exact ⟨d', r1.trans1 r2, hd'⟩
  · next hc =>
    obtain ⟨d', r2, hd'⟩ := hn (by rw [dE, val_reg, dD]; simpa [Chaitin.Config.val, Chaitin.Operand.eval, Chaitin.Config.get] using hc)
    exact ⟨d', r1.trans1 r2, hd'⟩

theorem sim_right (hA : At N n Q p (.right r)) (hr : Rel N c c2) (hpc : c.pc = p) (hrN : r < N)
    (hp : p + 1 < n) : ∃ c2', Reach1 Q c2 c2' ∧ Rel N (c.put r (c.get r / 128)).adv c2' := by
  have h : CodeAt Q (addr (N + 1) p) (divmod (N + 1) (addr (N + 1) p) r ++
      [.set r (.reg (N + 1 + 2))] ++ jmpTo (N + 1) (addr (N + 1) (p + 1))) := hA.code.left
  obtain ⟨d1, r1, o⟩ := divmod_run h.left.left (by rw [hA.size]; simp [addr]; omega) (by omega)
    (hr.pc_at hpc) (by rw [hr.size]; omega)
  have r2 := Reach.at h (j := 15) rfl (c := d1) (by simp [o.pc]) (exec_set _ _ _ _)
    (Reach.refl _ _)
  have hq : d1.val (.reg (N + 1 + 2)) = c.get r / 128 := by
    rw [val_reg, o.quot, hr.regs r (by omega)]
  obtain ⟨d', r3, hd'⟩ := finish_jmp hA h.right hp (d := (d1.put r (d1.val (.reg (N + 1 + 2)))).adv)
    (c' := (c.put r (c.get r / 128)).adv) (by simp [o.pc]) (by simp [o.size, hr.size])
    (by simp [o.input, hr.input]) (by simp [hpc]) (by simp [hr.usize])
    (fun r' hr' => by
      rw [hq, Chaitin.Config.get_adv]
      exact Agr.put (Agr.kept hr.regs o.kept) (by rw [o.size, hr.size]; omega) hr.usize hrN _ r' hr')
  exact ⟨d', r1.trans (r2.trans (Reach.of_reach1 r3)), hd'⟩

theorem sim_left_const (hA : At N n Q p (.left r (.const k))) (hr : Rel N c c2) (hpc : c.pc = p)
    (hrN : r < N) (hp : p + 1 < n) :
    ∃ c2', Reach1 Q c2 c2' ∧ Rel N (c.put r (c.get r * 128 + k % 128)).adv c2' := by
  have h : CodeAt Q (addr (N + 1) p) (dbl7 r ++ [.add r (.const (k % 128))] ++
      jmpTo (N + 1) (addr (N + 1) (p + 1))) := hA.code.left
  have hpc2 := hr.pc_at hpc
  obtain ⟨d1, r1, p1, i1, z1, g1, k1⟩ := dbl_run 7 _ h.left.left c2 hpc2 (by rw [hr.size]; omega)
  have r2 := Reach.at h (j := 7) rfl (c := d1) (by simp [p1]) (exec_add _ _ _ _) (Reach.refl _ _)
  have hv : d1.get r + Config.val d1 (.const (k % 128)) = c.get r * 128 + k % 128 := by
    rw [g1, val_const, hr.regs r (by omega)]
  obtain ⟨d', r3, hd'⟩ := finish_jmp hA h.right hp
    (d := (d1.put r (d1.get r + Config.val d1 (.const (k % 128)))).adv)
    (c' := (c.put r (c.get r * 128 + k % 128)).adv) (by simp [p1, dbl7])
    (by simp [z1, hr.size]) (by simp [i1, hr.input]) (by simp [hpc]) (by simp [hr.usize])
    (fun r' hr' => by
      rw [hv, Chaitin.Config.get_adv, get_adv]
      exact regs_put' (fun r'' h e => by rw [k1 r'' e]; exact hr.regs r'' h)
        (by rw [z1, hr.size]; omega) hr.usize hrN _ r' hr')
  exact ⟨d', Reach.trans1 (r1.trans r2) r3, hd'⟩

theorem sim_left_reg {x : Nat} (hA : At N n Q p (.left r (.reg x))) (hr : Rel N c c2) (hpc : c.pc = p)
    (hrN : r < N) (hxN : x < N) (hp : p + 1 < n) (P : Chaitin.Program) :
    SimOK N Q c c2 (Chaitin.exec P (.left r (.reg x)) c) := by
  have h : CodeAt Q (addr (N + 1) p) (divmod (N + 1) (addr (N + 1) p) x ++ dbl7 r ++
      [.add r (.reg (N + 1 + 3))] ++ divmod (N + 1) (addr (N + 1) p + 23) x ++
      [.set x (.reg (N + 1 + 2))] ++ jmpTo (N + 1) (addr (N + 1) (p + 1))) := hA.code.left
  have hsz : Q.body.size = addr (N + 1) n := hA.size
  have hpc2 := hr.pc_at hpc
  obtain ⟨d1, r1, o1⟩ := divmod_run h.left.left.left.left.left (by rw [hsz]; simp [addr]; omega)
    (by omega) hpc2 (by rw [hr.size]; omega)
  obtain ⟨d2, r2, p2, i2, z2, g2, k2⟩ := dbl_run 7 _ h.left.left.left.left.right d1
    (by simp [o1.pc]) (by rw [o1.size, hr.size]; omega)
  have r3 := Reach.at h (j := 22) rfl (c := d2) (by simp [p2]) (exec_add _ _ _ _) (Reach.refl _ _)
  generalize hd3 : (d2.put r (d2.get r + Config.val d2 (.reg (N + 1 + 3)))).adv = d3 at r3
  have z3 : d3.regs.size = N + 7 := by rw [← hd3]; simp [z2, o1.size, hr.size]
  have a1 : Agr N d1 c := Agr.kept hr.regs o1.kept
  have hV : d2.get r + Config.val d2 (.reg (N + 1 + 3)) = c.get r * 128 + c.val (.reg x) % 128 := by
    rw [g2, val_reg, k2 _ (by omega), o1.digit, a1 r (by omega), hr.regs x (by omega)]
    rfl
  have a3 : ∀ r', r' < N + 1 →
      d3.get r' = (c.put r (c.get r * 128 + c.val (.reg x) % 128)).get r' := by
    intro r' hr'
    rw [← hd3, get_adv, hV]
    exact regs_put' (fun r'' h e => by rw [k2 r'' e]; exact a1 r'' h)
      (by rw [z2, o1.size, hr.size]; omega) hr.usize hrN _ r' hr'
  obtain ⟨d4, r4, o4⟩ := divmod_run (c := d3) (h.left.left.right' (by simp [dbl7]))
    (by rw [hsz]; simp [addr]; omega) (by omega) (by rw [← hd3]; simp [p2])
    (by rw [z3]; omega)
  have r5 := Reach.at h (j := 38) rfl (c := d4) (by simp [o4.pc]) (exec_set _ _ _ _)
    (Reach.refl _ _)
  simp only [Chaitin.exec, SimOK]
  obtain ⟨d', r6, hd'⟩ := finish_jmp hA h.right hp
    (d := (d4.put x (d4.val (.reg (N + 1 + 2)))).adv)
    (c' := ((c.put r (c.get r * 128 + c.val (.reg x) % 128)).put x
      ((c.put r (c.get r * 128 + c.val (.reg x) % 128)).get x / 128)).adv)
    (by simp [o4.pc, dbl7]) (by simp [o4.size, z3]) (by rw [← hd3] at o4; simp [o4.input, i2,
      o1.input, hr.input]) (by simp [hpc]) (by simp [hr.usize])
    (fun r' hr' => by
      rw [val_reg, o4.quot, a3 x (by omega), Chaitin.Config.get_adv]
      exact Agr.put (Agr.kept a3 o4.kept) (by rw [o4.size, z3]; omega) (by simp [hr.usize])
        hxN _ r' hr')
  exact ⟨d', Reach.trans1 ((Reach.of_reach1 r1).trans (r2.trans (r3.trans
    ((Reach.of_reach1 r4).trans r5)))) r6, hd'⟩

theorem sim_halt (hA : At N n Q p .halt) (hr : Rel N c c2) (hpc : c.pc = p)
    (P : Chaitin.Program) : SimOK N Q c c2 (Chaitin.exec P .halt c) := by
  have h : CodeAt Q (addr (N + 1) p) (jmpTo (N + 1) (addr (N + 1) p + 63) ++
      List.replicate 61 (filler (N + 1)) ++ [.halt]) := hA.code
  have hpc2 := hr.pc_at hpc
  have hsz : Q.body.size = addr (N + 1) n := hA.size
  have hp := hA.lt
  have r1 := jmpTo_run h.left.left hpc2 (by rw [hr.size]; omega)
    (by rw [hsz]; simp [addr]; omega)
  have hs : U2.step Q { c2.put (N + 1) (addr (N + 1) p + 63) with pc := addr (N + 1) p + 63 } =
      if c.input = [] then .halt else .fatal := by
    rw [step_at h (j := 63) rfl rfl]
    simp [exec, hr.input]
  by_cases hin : c.input = []
  · simp only [Chaitin.exec, hin, ↓reduceIte, SimOK]
    refine ⟨_, Reach.of_reach1 r1, by rw [hs]; simp [hin], ?_⟩
    simp only [get_mk]
    rw [get_put_ne (by omega)]
    exact hr.regs 0 (by omega)
  · simp only [Chaitin.exec, hin, ↓reduceIte, SimOK]
    refine (Reach.of_reach1 r1).not_halts (not_halts_of_step ?_ ?_)
    · intro c'; rw [hs]; simp [hin]
    · rw [hs]; simp [hin]

/-! ## Runs -/

/-- In a well-formed `U` program, labels are in range, and every instruction but the final
`halt` uses registers in range and is followed by another. -/
theorem wf_at {P : Chaitin.Program} (hP : P.WF = true) {p : Nat} {i : Chaitin.Instr}
    (hi : P.body[p]? = some i) :
    i.labelsOk P.body.size = true ∧
      (i = .halt ∨ (i.ok P.init.size = true ∧ p + 1 < P.body.size)) := by
  obtain ⟨hp, rfl⟩ := Array.getElem?_eq_some_iff.1 hi
  simp only [Chaitin.Program.WF, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hP
  obtain ⟨⟨⟨⟨⟨_, _⟩, hlast⟩, _⟩, hok⟩, hlab⟩ := hP
  refine ⟨hlab _ (by simp), ?_⟩
  by_cases hp1 : p + 1 < P.body.size
  · right
    refine ⟨hok _ ?_, hp1⟩
    have hlt : p < P.body.toList.dropLast.length := by simp; omega
    have := List.getElem_mem hlt
    rwa [List.getElem_dropLast] at this
  · left
    rw [List.getLast?_eq_getElem?] at hlast
    have : P.body.toList.length - 1 = p := by simp; omega
    rw [this] at hlast
    simp only [Array.getElem?_toList] at hlast
    rw [Array.getElem?_eq_getElem hp] at hlast
    exact Option.some.inj hlast

variable {P : Chaitin.Program}

/-- One step of `U` is simulated. -/
theorem sim_step (hP : P.WF = true) (hr : Rel P.init.size c c2) :
    SimOK P.init.size (sim P) c c2 (Chaitin.step P c) := by
  unfold Chaitin.step
  cases hi : P.body[c.pc]? with
  | none =>
    have hge : P.body.size ≤ c.pc := by
      rcases Nat.lt_or_ge c.pc P.body.size with h | h
      · rw [Array.getElem?_eq_getElem h] at hi; cases hi
      · exact h
    have hs : U2.step (sim P) c2 = .fatal := by
      have : (sim P).body[c2.pc]? = none := Array.getElem?_eq_none (by
        rw [size_sim, hr.pc]; simp [addr]; omega)
      simp [U2.step, this]
    exact not_halts_of_step (by simp [hs]) (by simp [hs])
  | some i =>
    obtain ⟨hlab, hcase⟩ := wf_at hP hi
    have hA : At P.init.size P.body.size (sim P) c.pc i :=
      ⟨codeAt_blk P hi, size_sim P, (Array.getElem?_eq_some_iff.1 hi).1⟩
    rcases hcase with rfl | ⟨hok, hp⟩
    · exact sim_halt hA hr rfl P
    · cases i with
      | goto l => exact sim_goto hA hr rfl (by simpa [Chaitin.Instr.labelsOk] using hlab)
      | jump r l =>
        simp only [Chaitin.Instr.ok, decide_eq_true_eq] at hok
        exact sim_jump hA hr rfl hok (by simpa [Chaitin.Instr.labelsOk] using hlab)
      | goback r =>
        simp only [Chaitin.Instr.ok, decide_eq_true_eq] at hok
        exact sim_goback hA hr rfl hok P rfl
      | eq r x l =>
        simp only [Chaitin.Instr.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
        have hl : l < P.body.size := by simpa [Chaitin.Instr.labelsOk] using hlab
        cases x with
        | reg x =>
          simp only [Chaitin.Operand.ok, decide_eq_true_eq] at hok
          exact sim_eq_reg hA hr rfl hok.1 hok.2 hl hp P
        | const k => exact sim_eq_const hA hr rfl hok.1 hl hp P
      | neq r x l =>
        simp only [Chaitin.Instr.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
        have hl : l < P.body.size := by simpa [Chaitin.Instr.labelsOk] using hlab
        cases x with
        | reg x =>
          simp only [Chaitin.Operand.ok, decide_eq_true_eq] at hok
          exact sim_neq_reg hA hr rfl hok.1 hok.2 hl hp P
        | const k => exact sim_neq_const hA hr rfl hok.1 hl hp P
      | right r =>
        simp only [Chaitin.Instr.ok, decide_eq_true_eq] at hok
        exact sim_right hA hr rfl hok hp
      | left r x =>
        simp only [Chaitin.Instr.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
        cases x with
        | reg x =>
          simp only [Chaitin.Operand.ok, decide_eq_true_eq] at hok
          exact sim_left_reg hA hr rfl hok.1 hok.2 hp P
        | const k => exact sim_left_const hA hr rfl hok.1 hp
      | set r x =>
        simp only [Chaitin.Instr.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
        exact sim_set hA hr rfl hok.1 hok.2 hp
      | read r =>
        simp only [Chaitin.Instr.ok, decide_eq_true_eq] at hok
        exact sim_read hA hr rfl hok hp P
      | dump => exact sim_dump hA hr rfl hp
      | halt => simp [Chaitin.Instr.ok] at hok

/-- A `U` run that stops at a `halt` is simulated by a U2 run that stops at a `halt`, with the
same register `a`. -/
theorem sim_halt_config (hP : P.WF = true) : ∀ (k : Nat) (c c' : Chaitin.Config) (c2 : Config),
    Rel P.init.size c c2 → Chaitin.run P k c = .next c' → Chaitin.step P c' = .halt →
      ∃ c2', Reach (sim P) c2 c2' ∧ U2.step (sim P) c2' = .halt ∧ c2'.get 0 = c'.get 0
  | 0, c, c', c2, hr, hk, hs => by
    cases hk
    have h := sim_step hP hr
    rw [hs] at h
    exact h
  | k + 1, c, c', c2, hr, hk, hs => by
    have h := sim_step hP hr
    simp only [Chaitin.run] at hk
    cases hc : Chaitin.step P c with
    | next c1 =>
      rw [hc] at h hk
      obtain ⟨c2', r1, hr'⟩ := h
      obtain ⟨c3, r2, h3⟩ := sim_halt_config hP k c1 c' c2' hr' hk hs
      exact ⟨c3, (Reach.of_reach1 r1).trans r2, h3⟩
    | _ => rw [hc] at hk; cases hk

/-- A `U` run that never halts is simulated by a U2 run that never halts. -/
theorem sim_never (hP : P.WF = true) : ∀ (m : Nat) (c : Chaitin.Config) (c2 : Config),
    Rel P.init.size c c2 → (∀ k, Chaitin.run P k c ≠ .halt) → run (sim P) m c2 ≠ .halt := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro c c2 hr hn hm
    have h := sim_step hP hr
    cases hs : Chaitin.step P c with
    | next c1 =>
      rw [hs] at h
      obtain ⟨c2', ⟨j, hj⟩, hr'⟩ := h
      have hn1 : ∀ k, Chaitin.run P k c1 ≠ .halt := fun k hk =>
        hn (k + 1) (by simp [Chaitin.run, hs, hk])
      by_cases hmj : m ≤ j + 1
      · have := run_stopped (by simp) hm hmj
        rw [hj] at this; cases this
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_le hmj))
        rw [run_add, hj] at hm
        exact ih i (by omega) c1 c2' hr' hn1 hm
    | halt => exact hn 1 (by simp [Chaitin.run, hs])
    | fatal => rw [hs] at h; exact h m hm
    | eof => rw [hs] at h; exact h m hm

theorem sim_body_prologue (P : Chaitin.Program) {k : Nat} (hk : k < P.init.size + 7) :
    (sim P).body[k]? = some (.set k (.const 0)) := by
  show (U2.prologue _ ++ blocks _ 0 P.body.toList).toArray[k]? = _
  rw [List.getElem?_toArray, List.getElem?_append_left (by simpa [U2.prologue] using hk)]
  simp [U2.prologue, hk]

/-- After the prologue, `sim P` is at the block for `U`'s start. -/
theorem sim_start (hP : P.WF = true) (d : List Bool) :
    ∃ c2, Reach (sim P) ((sim P).start d) c2 ∧ Rel P.init.size (P.start d) c2 := by
  have hinit : P.init = Array.replicate P.init.size 0 := by
    simp only [Chaitin.Program.WF, Bool.and_eq_true, beq_iff_eq] at hP
    exact hP.1.1.1.1.1
  have key : ∀ k, k ≤ P.init.size + 7 → ∃ c2, Reach (sim P) ((sim P).start d) c2 ∧ c2.pc = k ∧
      c2.input = d ∧ c2.regs.size = P.init.size + 7 ∧ ∀ r, c2.get r = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨_, Reach.refl _ _, rfl, rfl, by simp [Program.start, sim], fun r => ?_⟩
      simp only [Program.start, Config.get, sim, Array.getD_eq_getD_getElem?,
        Array.getElem?_replicate]
      split <;> rfl
    | succ k ih =>
      intro hk
      obtain ⟨c2, r1, p1, i1, z1, g1⟩ := ih (by omega)
      have hs : U2.step (sim P) c2 = .next (c2.put k 0).adv := by
        simp [U2.step, p1, sim_body_prologue P (show k < P.init.size + 7 by omega), exec]
      refine ⟨_, r1.trans (Reach.step hs (Reach.refl _ _)), by simp [p1], by simp [i1],
        by simp [z1], fun r => ?_⟩
      by_cases e : r = k
      · subst e; rw [get_adv, get_put_self (by omega)]
      · rw [get_adv, get_put_ne (Ne.symm e), g1]
  obtain ⟨c2, r1, p1, i1, z1, g1⟩ := key _ le_rfl
  refine ⟨c2, r1, ⟨by simp [p1, Chaitin.Program.start, addr], by simp [i1, Chaitin.Program.start],
    z1, by simp [Chaitin.Program.start], fun r _ => ?_⟩⟩
  rw [g1, show (P.start d).get r = P.init.getD r 0 from rfl, hinit]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-- `sim P` halts on data `d` exactly when `P` does. -/
theorem sim_halts_iff (hP : P.WF = true) (d : List Bool) :
    (∃ k, run (sim P) k ((sim P).start d) = .halt) ↔ ∃ k, Chaitin.run P k (P.start d) = .halt := by
  obtain ⟨c2, ⟨j, hj⟩, hr⟩ := sim_start hP d
  constructor
  · rintro ⟨k, hk⟩
    by_contra hn
    exact (Reach.not_halts ⟨j, hj⟩ (fun m => sim_never hP m _ _ hr (fun k hk => hn ⟨k, hk⟩))) k hk
  · rintro ⟨k, hk⟩
    obtain ⟨k', c', -, hk', hs⟩ := Chaitin.run_halt_split k _ hk
    obtain ⟨c3, ⟨i, hi⟩, h3, -⟩ := sim_halt_config hP k' _ c' c2 hr hk' hs
    exact ⟨j + i + 1, run_succ_halt (by rw [run_add, hj]; exact hi) h3⟩

/-- When `P` halts on `d` with `y` in register `a`, so does `sim P`. -/
theorem sim_halts_with (hP : P.WF = true) {d : List Bool} {k : Nat} {c' : Chaitin.Config}
    (hk : Chaitin.run P k (P.start d) = .next c') (hs : Chaitin.step P c' = .halt) :
    ∃ k' c2', run (sim P) k' ((sim P).start d) = .next c2' ∧ U2.step (sim P) c2' = .halt ∧
      c2'.get 0 = c'.get 0 := by
  obtain ⟨c2, ⟨j, hj⟩, hr⟩ := sim_start hP d
  obtain ⟨c3, ⟨i, hi⟩, h3, g3⟩ := sim_halt_config hP k _ c' c2 hr hk hs
  exact ⟨j + i, c3, by rw [run_add, hj]; exact hi, h3, g3⟩

/-! ## `sim P` is well formed -/

theorem blocks_append (M : Nat) : ∀ (p : Nat) (is js : List Chaitin.Instr),
    blocks M p (is ++ js) = blocks M p is ++ blocks M (p + is.length) js
  | p, [], js => by simp [blocks]
  | p, i :: is, js => by
    simp [blocks, blocks_append M (p + 1) is js, Nat.add_assoc, Nat.add_comm 1]

theorem mem_blocks {M : Nat} {j : Instr} : ∀ {p : Nat} {is : List Chaitin.Instr},
    j ∈ blocks M p is → ∃ q, ∃ i ∈ is, j ∈ blk M q i
  | _, [], h => by simp [blocks] at h
  | p, i :: is, h => by
    simp only [blocks, List.mem_append] at h
    rcases h with h | h
    · exact ⟨p, i, by simp, h⟩
    · obtain ⟨q, i', hi', h'⟩ := mem_blocks h
      exact ⟨q, i', by simp [hi'], h'⟩

theorem code_ok {N p : Nat} {i : Chaitin.Instr} (hi : i.ok N = true) :
    ∀ j ∈ code (N + 1) p i, j.ok (N + 7) = true := by
  cases i with
  | eq r x l | neq r x l =>
    cases x <;>
    simp_all [code, jmpTo, divmod, Instr.ok, Arg.ok, Chaitin.Instr.ok, Chaitin.Operand.ok] <;>
    omega
  | left r x =>
    cases x <;>
    simp_all [code, jmpTo, divmod, dbl7, Instr.ok, Arg.ok, Chaitin.Instr.ok,
      Chaitin.Operand.ok] <;> omega
  | set r x =>
    cases x <;>
    simp_all [code, jmpTo, opArg, Instr.ok, Arg.ok, Chaitin.Instr.ok, Chaitin.Operand.ok] <;>
    omega
  | _ =>
    have h7 : ∀ r, r < N → r < N + 7 := fun r h => by omega
    simp_all [code, jmpTo, divmod, Instr.ok, Arg.ok, Chaitin.Instr.ok]

theorem blk_ok {N p : Nat} {i : Chaitin.Instr} (hi : i.ok N = true) :
    ∀ j ∈ blk (N + 1) p i, j.ok (N + 7) = true := by
  have hf : (filler (N + 1)).ok (N + 7) = true := by simp [filler, Instr.ok, Arg.ok]
  have key : ∀ j ∈ code (N + 1) p i ++
      List.replicate (64 - (code (N + 1) p i).length) (filler (N + 1)), j.ok (N + 7) = true := by
    intro j hj
    rcases List.mem_append.1 hj with hj | hj
    · exact code_ok hi j hj
    · rw [List.eq_of_mem_replicate hj]; exact hf
  cases i with
  | halt => simp [Chaitin.Instr.ok] at hi
  | _ => exact key

theorem sim_WF (hP : P.WF = true) : (sim P).WF = true := by
  have hP' := hP
  simp only [Chaitin.Program.WF, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hP'
  obtain ⟨⟨⟨⟨⟨_, _⟩, hlast⟩, _⟩, hok⟩, _⟩ := hP'
  obtain ⟨is, his⟩ := List.getLast?_eq_some_iff.1 hlast
  rw [his, List.dropLast_concat] at hok
  have hbody : (sim P).body.toList = U2.prologue (P.init.size + 7) ++
      (blocks (P.init.size + 1) 0 is ++
        (jmpTo (P.init.size + 1) (addr (P.init.size + 1) is.length + 63) ++
          List.replicate 61 (filler (P.init.size + 1))) ++ [.halt]) := by
    simp [sim, his, blocks_append, blocks, blk]
  have hn : (sim P).nregs = P.init.size + 7 := rfl
  have hlen : (U2.prologue (P.init.size + 7)).length = P.init.size + 7 := by simp [U2.prologue]
  simp only [Program.WF, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, hbody, hn]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]; simp
  · rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append, List.dropLast_concat]
    intro j hj
    rcases List.mem_append.1 hj with hj | hj
    · obtain ⟨q, i, hi, hj⟩ := mem_blocks hj
      exact blk_ok (hok i hi) j hj
    · rcases List.mem_append.1 hj with hj | hj
      · simp only [jmpTo, List.mem_cons, List.mem_nil_iff, or_false] at hj
        rcases hj with rfl | rfl <;> simp [Instr.ok, Arg.ok]
      · rw [List.eq_of_mem_replicate hj]; simp [filler, Instr.ok, Arg.ok]

/-- `decode` reads the text of `sim P` back. -/
theorem decode_sim (hP : P.WF = true) (d : List Bool) :
    decode ((sim P).render.toBits ++ d) = some (sim P, d) :=
  decode_render _ (sim_WF hP) d

end Chaitin.U2.Universal
