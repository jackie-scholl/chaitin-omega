module

public import Chaitin.U2.Best

/-!
# The explorer with an observer

`dataO`, `textSO` and `jobO` walk the same tree as `exploreData`, `exploreTextS` and `jobValS`,
but instead of summing a `Tally` they hand every node and leaf to an observer `obs : σ → Ev → σ`,
with the state `σ` threaded through the walk in the order of the sum. Each event (`Ev`) carries
where it is (`Ctx`: the text path, the data bits and the bits left), the program or the parser
state, and its weights: `Ev.tally` is what the event adds to the tally. With the observer that
adds `Ev.tally` (`tallyObs`), the walks are the explorer: `dataO_tally`, `textSO_tally` and
`jobO_tally`, so the diagnostics built on them (`omega u2-gap`, `omega u2-study`) see the leaves
of the proved job value `u2JobVal` itself, not of a copy.
-/

@[expose] public section

namespace Chaitin.U2

/-- Where an event of the explorer is: the symbols of the text so far (last first), the data bits
so far (last first) and the bits left. -/
structure Ctx where
  /-- The symbols of the text, last first. -/
  rpath : List Nat
  /-- The data bits, last first. -/
  rdata : List Bool
  /-- The bits left. -/
  bits : Nat

/-- How a data leaf ends: at a read past the data with no bits left, at a read past the data where
it is not worth splitting, or at a run still going after `fuel` steps with all its data read. -/
inductive DataEnd where
  /-- A read past the data with no bits left. -/
  | zero
  /-- A read past the data, not split. -/
  | cut
  /-- A run still going after `fuel` steps with all its data read, charged. -/
  | run
  deriving DecidableEq, Repr, Inhabited

/-- An event of the explorer, with the weights it adds (`Ev.tally`). -/
inductive Ev where
  /-- An expanded text node with parser state `s`. -/
  | tnode (c : Ctx) (s : PState)
  /-- An open text leaf (a text node too) with parser state `s`, `qOf` value `q`, and the charges
  `lo`, `hi`. -/
  | text (c : Ctx) (s : PState) (q lo hi : Nat)
  /-- A text child on which the text check holds: nothing below it halts. -/
  | textDead (c : Ctx) (s : PState)
  /-- A complete program with its data so far. -/
  | prog (c : Ctx) (P : Program)
  /-- A data node of the program `P`. -/
  | dnode (c : Ctx) (P : Program)
  /-- A halting run of weight `w`. -/
  | halt (c : Ctx) (P : Program) (w : Nat)
  /-- A run that the dead check rules out. -/
  | dead (c : Ctx) (P : Program)
  /-- A data leaf at the configuration `cf`, charged `lo` and `hi`. -/
  | data (c : Ctx) (P : Program) (cf : Config) (k : DataEnd) (lo hi : Nat)
  /-- A run of weight `w` still going, not charged. -/
  | undec (c : Ctx) (P : Program) (w : Nat)

/-- What an event adds to the tally. -/
def Ev.tally : Ev → Tally
  | .tnode .. => .tnode
  | .text _ _ _ lo hi => .tnode + .ofText lo hi
  | .textDead .. | .prog .. | .dead .. => 0
  | .dnode .. => .dnode
  | .halt _ _ w => .ofHalt w
  | .data _ _ _ _ lo hi => .ofData lo hi
  | .undec _ _ w => .ofUndec w

/-- The observer that sums the tally. -/
def tallyObs (t : Tally) (e : Ev) : Tally := t + e.tally

section Walks

variable {σ : Type} (obs : σ → Ev → σ)

/-- `exploreData` with the observer `obs`, for the program `P` of the text `rp` (last first) and
the data bits `rd` so far (last first). -/
def dataO {α : Type} (dead : DeadCheck) (D : Nat) (ch : Charger α) (Ed : Nat) (P : Program)
    (rp : List Nat) :
    Option α → Nat → List Bool → Nat → Config → Config → Nat → Nat → σ → σ
  | x, b, rd, n, sp, c, pow, lam, acc =>
    let ctx : Ctx := ⟨rp, rd, b⟩
    let acc := obs acc (.dnode ctx P)
    match brentS P n sp c pow lam with
    | .halt => obs acc (.halt ctx P (2 ^ b))
    | .fatal | .loops => acc
    | .undecided c =>
      if c.input.isEmpty then
        let q := (ch.charge P (ch.state P x c) c).2
        if needsDead q && dead P c.pc c.regs then obs acc (.dead ctx P)
        else
          match q with
          | some q => obs acc (.data ctx P c .run (2 ^ b * q.1) (2 ^ b * q.2))
          | none => obs acc (.undec ctx P (2 ^ b))
      else if dead P c.pc c.regs then obs acc (.dead ctx P)
      else obs acc (.undec ctx P (2 ^ b))
    | .eof m sp c pow lam =>
      let r := ch.charge P (ch.state P x c) c
      if needsDead r.2 && dead P c.pc c.regs then obs acc (.dead ctx P)
      else
        let q := r.2.getD (0, D)
        match b with
        | 0 => obs acc (.data ctx P c .zero q.1 q.2)
        | b + 1 =>
          if q.1 + 1 < q.2 ∧ Ed ≤ 2 ^ (b + 1) * (q.2 - q.1) then
            let acc :=
              dataO dead D ch Ed P rp (some r.1) b (false :: rd) m (sp.push false) (c.push false)
                pow lam acc
            dataO dead D ch Ed P rp (some r.1) b (true :: rd) m (sp.push true) (c.push true) pow
              lam acc
          else obs acc (.data ctx P c .cut (2 ^ (b + 1) * q.1) (2 ^ (b + 1) * q.2))

/-- `exploreDataS` with the observer `obs`, for the program `P` of the text `rp`. -/
def dataSO {α : Type} (dead : DeadCheck) (D : Nat) (ch : Charger α) (Ed : Nat) (P : Program)
    (rp : List Nat) (fuel b : Nat) (d : List Bool) (acc : σ) : σ :=
  dataO obs dead D ch Ed P rp none b [] fuel (P.start d) (P.start d) 1 0
    (obs acc (.prog ⟨rp, [], b⟩ P))

/-- `exploreDataM` with the observer `obs`. -/
def dataMO (K : Parts BTable) (fuel Ed : Nat) (m : Option Memo) (P : Program) (rp : List Nat)
    (b : Nat) (d : List Bool) (acc : σ) : σ :=
  let x : Option BTable :=
    match m with
    | some mm =>
      if fuel = qFuel ∧ d = [] ∧ P = progQ mm.key.1 ∧ mm.dead = false then mm.q.2.map (·.2)
      else none
    | none => none
  dataO obs K.dead potD K.ch Ed P rp x b [] fuel (P.start d) (P.start d) 1 0
    (obs acc (.prog ⟨rp, [], b⟩ P))

/-- `exploreTextS` with the observer `obs`, at the text `rp` (last first). -/
def textSO (K : Parts BTable) (fuel : Nat) (F : Array Nat) (prm : DBParams) (e : EqLook)
    (E Ed : Nat) : Nat → List Nat → List Instr × Nat → Nat → Thunk (Option DGraph) → PState → σ → σ
  | b + 4, rp, qc, xc, g, s, acc =>
    let hi := hiX K.exit (K.pot s) xc s
    let lo := potLoQ F s qc.2
    if expands E (b + 4) hi lo then
      let m := memoAt K.chk prm s
      let acc := (List.finRange 16).foldl (init := acc) fun acc c =>
        match feed s c with
        | none => acc
        | some s' =>
          match s'.finish with
          | some (P, d) => dataMO obs K fuel Ed m P (c.val :: rp) b d acc
          | none =>
            match (if s'.atBoundary then Memo.for m s' else none) with
            | some mm =>
              if mm.dead then obs acc (.textDead ⟨c.val :: rp, [], b⟩ s')
              else textSO K fuel F prm e E Ed b (c.val :: rp) (mm.key.1, mm.q.1) mm.x mm.g s' acc
            | none =>
              if K.chk s' then obs acc (.textDead ⟨c.val :: rp, [], b⟩ s')
              else textSO K fuel F prm e E Ed b (c.val :: rp) (qCache prm qc s'.done)
                (xCache K.exit prm qc xc s'.done) (gCache prm qc g s'.done) s' acc
      obs acc (.tnode ⟨rp, [], b + 4⟩ s)
    else obs acc (.text ⟨rp, [], b + 4⟩ s qc.2 (2 ^ (b + 4) * e.leafLo F prm E (b + 4) hi g s qc.2)
      (2 ^ (b + 4) * hi))
  | b, rp, qc, xc, g, s, acc =>
    obs acc (.text ⟨rp, [], b⟩ s qc.2
      (2 ^ b * e.leafLo F prm E b (hiX K.exit (K.pot s) xc s) g s qc.2)
      (2 ^ b * hiX K.exit (K.pot s) xc s))

/-- `jobValS` with the observer `obs`, at the job's path. -/
def jobO (K : Parts BTable) (F : Array Nat) (prm : DBParams) (e : EqLook) (fuel E Ed : Nat)
    (j : Job) (acc : σ) : σ :=
  match j.state.finish with
  | some (P, d) => dataSO obs K.dead potD K.ch Ed P j.path.reverse fuel j.bits d acc
  | none =>
    if K.chk j.state then obs acc (.textDead ⟨j.path.reverse, [], j.bits⟩ j.state)
    else textSO obs K fuel F prm e E Ed j.bits j.path.reverse (j.state.done, qOf prm j.state.done)
      (xOf K.exit prm j.state.done) (Thunk.mk fun _ => eqGraph prm j.state.done) j.state acc

/-- `u2JobVal` with the observer `obs`. -/
def u2JobO (fuel E Ed : Nat) (j : Job) (acc : σ) : σ :=
  jobO obs (u2Parts j.depth) slTable (dbAt j.depth) eqDefault fuel E Ed j acc

end Walks

/-! ## With the tally observer, the walks are the explorer -/

theorem tallyObs_add (t : Tally) (e : Ev) : tallyObs t e = t + e.tally := rfl

theorem dataO_tally {α : Type} (dead : DeadCheck) (D : Nat) (ch : Charger α) (Ed : Nat)
    (P : Program) (rp : List Nat) :
    ∀ (b : Nat) (x : Option α) (rd : List Bool) (n : Nat) (sp c : Config) (pow lam : Nat)
      (acc : Tally),
      dataO tallyObs dead D ch Ed P rp x b rd n sp c pow lam acc =
        acc + exploreData dead D ch Ed P x b n sp c pow lam := by
  intro b
  induction b with
  | zero =>
    intro x rd n sp c pow lam acc
    rw [dataO, exploreData]
    cases brentS P n sp c pow lam <;>
      simp only [tallyObs, Ev.tally, Tally.add_assoc, Tally.add_zero] <;>
      repeat' split
    all_goals simp_all [Tally.add_zero]
  | succ b ih =>
    intro x rd n sp c pow lam acc
    rw [dataO, exploreData]
    cases brentS P n sp c pow lam <;>
      simp only [tallyObs, Ev.tally, Tally.add_assoc, Tally.add_zero] <;>
      repeat' split
    all_goals simp_all [Tally.add_zero, Tally.add_assoc]

theorem dataSO_tally {α : Type} (dead : DeadCheck) (D : Nat) (ch : Charger α) (Ed : Nat)
    (P : Program) (rp : List Nat) (fuel b : Nat) (d : List Bool) (acc : Tally) :
    dataSO tallyObs dead D ch Ed P rp fuel b d acc = acc + exploreDataS dead D ch Ed P fuel b d := by
  simp [dataSO, exploreDataS, dataO_tally, tallyObs, Ev.tally, Tally.add_zero]

theorem dataMO_tally (K : Parts BTable) (fuel Ed : Nat) (m : Option Memo) (P : Program)
    (rp : List Nat) (b : Nat) (d : List Bool) (acc : Tally) :
    dataMO tallyObs K fuel Ed m P rp b d acc = acc + exploreDataM K fuel Ed m P b d := by
  simp only [dataMO, exploreDataM, dataO_tally, tallyObs, Ev.tally, Tally.add_zero]
  rfl

/-- A left fold that adds `g c` at each step is the sum of a right fold. -/
theorem foldl_add_eq {β : Type} (F : Tally → β → Tally) (g : β → Tally) (init : Tally) :
    ∀ (l : List β) (acc : Tally), (∀ c ∈ l, ∀ a, F a c = a + g c) →
      l.foldl F acc + init = acc + l.foldr (fun c a => g c + a) init := by
  intro l
  induction l with
  | nil => intro acc _; rfl
  | cons c l ih =>
    intro acc h
    simp only [List.foldl_cons, List.foldr_cons]
    rw [ih _ fun c' hc' a => h c' (List.mem_cons_of_mem _ hc') a, h c List.mem_cons_self,
      Tally.add_assoc]

theorem textSO_tally (K : Parts BTable) (fuel : Nat) (F : Array Nat) (prm : DBParams)
    (e : EqLook) (E Ed : Nat) :
    ∀ (b : Nat) (rp : List Nat) (qc : List Instr × Nat) (xc : Nat) (g : Thunk (Option DGraph))
      (s : PState) (acc : Tally),
      textSO tallyObs K fuel F prm e E Ed b rp qc xc g s acc =
        acc + exploreTextS K fuel F prm e E Ed b qc xc g s := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
  intro rp qc xc g s acc
  match b with
  | 0 | 1 | 2 | 3 => simp only [textSO, exploreTextS, tallyObs, Ev.tally]
  | b + 4 =>
    rw [textSO, exploreTextS]
    simp only
    split
    · rw [tallyObs_add, Ev.tally]
      apply foldl_add_eq
      intro c _ a
      cases feed s c with
      | none => simp [Tally.add_zero]
      | some s' =>
        simp only []
        cases s'.finish with
        | some Pd => exact dataMO_tally ..
        | none =>
          simp only []
          split
          all_goals
            rename_i heq
            simp only [heq]
            split
            · simp [tallyObs, Ev.tally, Tally.add_zero]
            · exact ih b (by omega) _ _ _ _ _ _
    · rfl

theorem jobO_tally (K : Parts BTable) (F : Array Nat) (prm : DBParams) (e : EqLook)
    (fuel E Ed : Nat) (j : Job) (acc : Tally) :
    jobO tallyObs K F prm e fuel E Ed j acc = acc + jobValS K F prm e fuel E Ed j := by
  unfold jobO jobValS
  split
  all_goals rename_i heq; simp only [heq]
  · exact dataSO_tally ..
  · split
    · simp [tallyObs, Ev.tally, Tally.add_zero]
    · exact textSO_tally ..

theorem u2JobO_tally (fuel E Ed : Nat) (j : Job) :
    u2JobO tallyObs fuel E Ed j 0 = u2JobVal fuel E Ed j := by
  rw [u2JobO, jobO_tally, Tally.zero_add]
  rfl

/-! ## A map of the states that commutes with the observers commutes with the walks

So the part of a state that an observer computes from that part alone is the same whatever the
rest of the state does: `Chaitin.U2.Cell.valWith_fst`, for the tally of an observer that pairs
`tallyObs` with another. -/

section Map

variable {σ τ : Type} (obs : σ → Ev → σ) (obs' : τ → Ev → τ) (f : σ → τ)

theorem dataO_map (hf : ∀ s e, f (obs s e) = obs' (f s) e) {α : Type} (dead : DeadCheck)
    (D : Nat) (ch : Charger α) (Ed : Nat) (P : Program) (rp : List Nat) :
    ∀ (b : Nat) (x : Option α) (rd : List Bool) (n : Nat) (sp c : Config) (pow lam : Nat)
      (acc : σ),
      f (dataO obs dead D ch Ed P rp x b rd n sp c pow lam acc) =
        dataO obs' dead D ch Ed P rp x b rd n sp c pow lam (f acc) := by
  intro b
  induction b with
  | zero =>
    intro x rd n sp c pow lam acc
    rw [dataO, dataO]
    cases brentS P n sp c pow lam <;> simp only [] <;> repeat' split
    all_goals simp_all
  | succ b ih =>
    intro x rd n sp c pow lam acc
    rw [dataO, dataO]
    cases brentS P n sp c pow lam <;> simp only [] <;> repeat' split
    all_goals simp_all

theorem dataMO_map (hf : ∀ s e, f (obs s e) = obs' (f s) e) (K : Parts BTable) (fuel Ed : Nat)
    (m : Option Memo) (P : Program) (rp : List Nat) (b : Nat) (d : List Bool) (acc : σ) :
    f (dataMO obs K fuel Ed m P rp b d acc) = dataMO obs' K fuel Ed m P rp b d (f acc) := by
  simp only [dataMO, dataO_map obs obs' f hf, hf]

theorem dataSO_map (hf : ∀ s e, f (obs s e) = obs' (f s) e) {α : Type} (dead : DeadCheck)
    (D : Nat) (ch : Charger α) (Ed : Nat) (P : Program) (rp : List Nat) (fuel b : Nat)
    (d : List Bool) (acc : σ) :
    f (dataSO obs dead D ch Ed P rp fuel b d acc) = dataSO obs' dead D ch Ed P rp fuel b d (f acc) := by
  simp only [dataSO, dataO_map obs obs' f hf, hf]

theorem textSO_map (hf : ∀ s e, f (obs s e) = obs' (f s) e) (K : Parts BTable) (fuel : Nat)
    (F : Array Nat) (prm : DBParams) (e : EqLook) (E Ed : Nat) :
    ∀ (b : Nat) (rp : List Nat) (qc : List Instr × Nat) (xc : Nat) (g : Thunk (Option DGraph))
      (s : PState) (acc : σ),
      f (textSO obs K fuel F prm e E Ed b rp qc xc g s acc) =
        textSO obs' K fuel F prm e E Ed b rp qc xc g s (f acc) := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
  intro rp qc xc g s acc
  match b with
  | 0 | 1 | 2 | 3 => simp only [textSO, hf]
  | b + 4 =>
    rw [textSO, textSO]
    simp only []
    split
    · rw [hf, ← List.foldl_hom f]
      intro a c
      cases feed s c with
      | none => rfl
      | some s' =>
        simp only []
        cases s'.finish with
        | some Pd => exact (dataMO_map obs obs' f hf ..).symm
        | none =>
          simp only []
          split
          all_goals
            split
            · exact (hf ..).symm
            · exact (ih b (by omega) ..).symm
    · exact hf ..

theorem jobO_map (hf : ∀ s e, f (obs s e) = obs' (f s) e) (K : Parts BTable) (F : Array Nat)
    (prm : DBParams) (e : EqLook) (fuel E Ed : Nat) (j : Job) (acc : σ) :
    f (jobO obs K F prm e fuel E Ed j acc) = jobO obs' K F prm e fuel E Ed j (f acc) := by
  unfold jobO
  split
  · exact dataSO_map obs obs' f hf ..
  · split
    · exact hf ..
    · exact textSO_map obs obs' f hf ..

theorem u2JobO_map (hf : ∀ s e, f (obs s e) = obs' (f s) e) (fuel E Ed : Nat) (j : Job)
    (acc : σ) : f (u2JobO obs fuel E Ed j acc) = u2JobO obs' fuel E Ed j (f acc) :=
  jobO_map obs obs' f hf ..

end Map

end Chaitin.U2
