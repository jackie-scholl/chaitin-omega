import Chaitin.Bounds

/-!
# Soundness of the unreachable-`%` and counter deciders

* `cfgDead_sound`: if the known instructions of a parser state can't reach anything outside
  themselves, `%` or `@`, no extension of the word halts. This works on incomplete program text
  too, because finished instructions stay a prefix of the body (`body_of_extend`).
* `counterDead_sound`: a closed set of abstract configurations (`AConf.Rel`) that contains the
  start and none that might halt shows that no data extension halts.
* `Classifier.base` combines them with `Classifier.cycle`.
-/

namespace Chaitin

/-- A run that stays in a set of configurations where `step` never halts never halts. -/
theorem never_halts_of_inv {P : Program} (I : Config → Prop)
    (hI : ∀ c, I c → step P c ≠ .halt ∧ ∀ c', step P c = .next c' → I c') :
    ∀ m c, I c → run P m c ≠ .halt := by
  intro m
  induction m with
  | zero => intro c _; simp [run]
  | succ m ih =>
    intro c hc
    obtain ⟨hh, hn⟩ := hI c hc
    simp only [run]
    cases hs : step P c with
    | next c' => exact ih c' (hn c' hs)
    | halt => exact absurd hs hh
    | fatal => simp
    | eof => simp

/-! ## Finished instructions stay finished -/

/-- `t` has the finished instructions of `s` and possibly more. -/
def PState.Extends (t s : PState) : Prop := ∃ l, t.done = l ++ s.done

theorem PState.Extends.refl (s : PState) : s.Extends s := ⟨[], rfl⟩

theorem PState.Extends.trans {s t u : PState} (h1 : u.Extends t) (h2 : t.Extends s) :
    u.Extends s := by
  obtain ⟨l1, h1⟩ := h1
  obtain ⟨l2, h2⟩ := h2
  exact ⟨l1 ++ l2, by rw [h1, h2, List.append_assoc]⟩

theorem PState.opcode_extends {s t : PState} {c : Code} (h : s.opcode c = some t) :
    t.Extends s := by
  unfold PState.opcode at h
  split at h
  · cases h; exact ⟨[], rfl⟩
  · cases h; exact ⟨[.dump], rfl⟩
  · simp at h

theorem PState.close_extends {s t : PState} (h : s.close = some t) : t.Extends s := by
  unfold PState.close at h
  split at h
  · cases h; exact ⟨[], rfl⟩
  · simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, _, i, _, h⟩ := h
    cases h; exact ⟨[i], rfl⟩
  · simp at h

theorem feed_extends {s t : PState} {c : Code} (h : feed s c = some t) : t.Extends s := by
  unfold feed at h
  split at h
  · simp at h
  · split at h
    · cases h; exact ⟨[.halt], rfl⟩
    · exact PState.opcode_extends h
  · dsimp only at h
    repeat' split at h
    all_goals try (simp at h; done)
    all_goals try (cases h; exact ⟨[], rfl⟩)
    all_goals
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨s', hs', h⟩ := h
      have h1 := PState.close_extends hs'
      first
        | (cases h; exact PState.Extends.trans ⟨[.halt], rfl⟩ h1)
        | exact PState.Extends.trans (PState.opcode_extends h) h1

theorem BState.feedBit_extends {s t : BState} {b : Bool} (h : s.feedBit b = some t) :
    t.ps.Extends s.ps := by
  unfold BState.feedBit at h
  split at h
  · cases h; exact ⟨[], rfl⟩
  · dsimp only at h
    split at h
    · split at h
      · cases h; exact ⟨[], rfl⟩
      · simp at h
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨t', ht', rfl⟩ := h
        exact feed_extends ht'
      · simp at h

theorem foldlM_feedBit_extends (u : Word) : ∀ {s t : BState},
    u.foldlM BState.feedBit s = some t → t.ps.Extends s.ps := by
  induction u with
  | nil => intro s t h; simp at h; cases h; exact PState.Extends.refl _
  | cons b u ih =>
    intro s t h
    simp only [List.foldlM_cons] at h
    cases h1 : s.feedBit b with
    | none => simp [h1] at h
    | some s1 =>
      rw [h1] at h
      exact (ih h).trans (BState.feedBit_extends h1)

/-- Once the known body is nonempty, it is a prefix of the body of every program extending the
word. -/
theorem body_of_extend {p u : Word} {s : BState} (hs : parse p = some s) {P : Program}
    {d : List Bool} (h : decode (p ++ u) = some (P, d)) (hK : knownBody s.ps.done ≠ []) :
    ∃ rest, P.body.toList = knownBody s.ps.done ++ rest := by
  unfold decode at h
  rw [parse_append, hs] at h
  simp only [Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, hfin⟩ := h
  obtain ⟨l, hl⟩ := foldlM_feedBit_extends u ht
  unfold BState.finish PState.finish at hfin
  split at hfin
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfin
    obtain ⟨P', hP', rfl, -⟩ := hfin
    unfold buildProgram at hP'
    dsimp only at hP'
    split at hP'
    · cases hP'
      refine ⟨l.reverse, ?_⟩
      have hne : (List.dropWhile isSet s.ps.done.reverse).isEmpty = false := by
        simpa [knownBody] using hK
      simp [hl, knownBody, List.dropWhile_append, hne]
    · simp at hP'
  · simp at hfin

/-! ## Unreachable `%` -/

theorem cfgSucc_exec {P : Program} {i : Instr} {c : Config} {L : List Nat}
    (h : cfgSucc c.pc i = some L) :
    exec P i c ≠ .halt ∧ ∀ c', exec P i c = .next c' → c'.pc ∈ L := by
  cases i with
  | goto l => simp [cfgSucc] at h; subst h; simp [exec]
  | jump r l => simp [cfgSucc] at h; subst h; simp [exec, Config.put]
  | eq r x l =>
    simp [cfgSucc] at h; subst h
    simp only [exec]
    split <;> simp [Config.adv]
  | neq r x l =>
    simp [cfgSucc] at h; subst h
    simp only [exec]
    split <;> simp [Config.adv]
  | right r => simp [cfgSucc] at h; subst h; simp [exec, Config.put, Config.adv]
  | left r x =>
    simp [cfgSucc] at h; subst h
    cases x <;> simp [exec, Config.put, Config.adv]
  | set r x => simp [cfgSucc] at h; subst h; simp [exec, Config.put, Config.adv]
  | read r =>
    simp [cfgSucc] at h; subst h
    simp only [exec]
    split <;> simp [Config.put, Config.adv]
  | dump => simp [cfgSucc] at h; subst h; simp [exec, Config.adv]
  | goback r => simp [cfgSucc] at h
  | halt => simp [cfgSucc] at h

theorem cfgClosed_step {K : List Instr} {R : List Nat} (hR : cfgClosed K R = true)
    {P : Program} (hP : ∃ rest, P.body.toList = K ++ rest) {c : Config} (hc : c.pc ∈ R) :
    step P c ≠ .halt ∧ ∀ c', step P c = .next c' → c'.pc ∈ R := by
  obtain ⟨rest, hrest⟩ := hP
  unfold cfgClosed at hR
  have h := List.all_eq_true.mp hR c.pc hc
  cases hi : K[c.pc]? with
  | none => simp [hi] at h
  | some i =>
    cases hL : cfgSucc c.pc i with
    | none => simp [hi, hL] at h
    | some L =>
      simp only [hi, hL, List.all_eq_true, decide_eq_true_eq] at h
      have hb : P.body[c.pc]? = some i := by
        rw [← Array.getElem?_toList, hrest]
        have hlt : c.pc < K.length := by
          rcases (List.getElem?_eq_some_iff.mp hi) with ⟨hlt, _⟩; exact hlt
        rw [List.getElem?_append_left hlt, hi]
      unfold step
      rw [hb]
      obtain ⟨h1, h2⟩ := cfgSucc_exec (P := P) (c := c) hL
      exact ⟨h1, fun c' hc' => h c'.pc (h2 c' hc')⟩

theorem cfgDead_sound {K : List Instr} (h : cfgDead K = true) {P : Program}
    (hP : ∃ rest, P.body.toList = K ++ rest) (d : List Bool) (m : Nat) :
    run P m (P.start d) ≠ .halt := by
  unfold cfgDead at h
  split at h
  · next R _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact never_halts_of_inv (fun c => c.pc ∈ R)
      (fun c hc => cfgClosed_step h.2 hP hc) m _ h.1
  · simp at h

theorem cfgDead_ne_nil {K : List Instr} (h : cfgDead K = true) : K ≠ [] := by
  rintro rfl
  unfold cfgDead at h
  split at h
  · next R _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := List.all_eq_true.mp h.2 0 h.1
    simp at this
  · simp at h

/-- The unreachable-`%` decider on a parser state, complete or not. -/
theorem dead_of_cfgDead {p : Word} {s : BState} (hs : parse p = some s)
    (h : cfgDead (knownBody s.ps.done) = true) : Dead p := by
  rintro u ⟨P, d, hd, m, hm⟩
  exact cfgDead_sound h (body_of_extend hs hd (cfgDead_ne_nil h)) d m hm

/-! ## Counters -/

/-- What an abstract register value says about a concrete one. -/
def AVal.Rel : AVal → Nat → Prop
  | .exact n, v => v = n
  | .low k, v => v % 128 = k
  | .top, _ => True

theorem AVal.lowBits_rel {a : AVal} {v k : Nat} (h : a.Rel v) (hk : a.lowBits = some k) :
    v % 128 = k := by
  cases a <;> simp_all [AVal.Rel, AVal.lowBits]

theorem AVal.mk_rel (n : Nat) : (AVal.mk n).Rel n := by
  unfold AVal.mk; split <;> simp [AVal.Rel]

theorem AVal.shl_rel {v x : AVal} {n m : Nat} (hv : v.Rel n) (hx : x.Rel m) :
    (v.shl x).Rel (n * 128 + m % 128) := by
  unfold AVal.shl
  cases hk : x.lowBits with
  | none => cases v <;> trivial
  | some k =>
    have e := AVal.lowBits_rel hx hk
    cases v with
    | exact n' =>
      simp only [AVal.Rel] at hv
      rw [hv, e]
      exact AVal.mk_rel _
    | low _ => simp only [AVal.Rel]; omega
    | top => simp only [AVal.Rel]; omega

theorem AVal.shr_rel {v : AVal} {n : Nat} (hv : v.Rel n) : v.shr.Rel (n / 128) := by
  cases v <;> simp_all [AVal.shr, AVal.Rel]

/-- `a` describes `c`: same label, same register count, each register described, and the
known data bits come first in the input. -/
structure AConf.Rel (a : AConf) (c : Config) : Prop where
  pc : c.pc = a.pc
  size : c.regs.size = a.regs.size
  regs : ∀ r, (a.get r).Rel (c.get r)
  input : ∃ e, c.input = a.input ++ e

theorem AConf.Rel.setPc {a : AConf} {c : Config} (h : a.Rel c) (l : Nat) :
    AConf.Rel { a with pc := l } { c with pc := l } :=
  ⟨rfl, h.size, h.regs, h.input⟩

theorem AConf.Rel.adv {a : AConf} {c : Config} (h : a.Rel c) : a.adv.Rel c.adv :=
  ⟨by simp [AConf.adv, Config.adv, h.pc], h.size, h.regs, h.input⟩

theorem AConf.Rel.put {a : AConf} {c : Config} (h : a.Rel c) {v : AVal} {x : Nat}
    (hv : v.Rel x) (r : Nat) : (a.put r v).Rel (c.put r x) where
  pc := h.pc
  size := by simp [AConf.put, Config.put, h.size]
  regs j := by
    have hj := h.regs j
    simp only [AConf.get, AConf.put, Config.get, Config.put, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds, h.size] at hj ⊢
    by_cases hrj : r = j
    · subst hrj
      by_cases hr : r < a.regs.size
      · simpa [hr] using hv
      · simp [hr, AVal.Rel]
    · simp [hrj, hj]
  input := h.input

theorem AConf.Rel.val {a : AConf} {c : Config} (h : a.Rel c) (x : Operand) :
    (a.val x).Rel (c.val x) := by
  cases x with
  | reg r => exact h.regs r
  | const k => simp [AConf.val, Config.val, Operand.eval, AVal.Rel]

theorem AVal.sameLow_rel {x y : AVal} {n m : Nat} {b : Bool} (hx : x.Rel n) (hy : y.Rel m)
    (h : x.sameLow y = some b) : (b = true ↔ n % 128 = m % 128) := by
  unfold AVal.sameLow at h
  split at h
  · next p q hp hq =>
    simp only [Option.some.injEq] at h
    subst h
    rw [AVal.lowBits_rel hx hp, AVal.lowBits_rel hy hq]
    simp
  · simp at h

theorem goback_mem {a : AConf} {v : AVal} {x n : Nat} (hv : v.Rel x) (hx : x < n) :
    { a with pc := x } ∈ ((List.range n).filter fun l =>
        match v.lowBits with
        | some k => l % 128 == k
        | none => true).map fun l => { a with pc := l } := by
  refine List.mem_map.mpr ⟨x, ?_, rfl⟩
  simp only [List.mem_filter, List.mem_range]
  refine ⟨hx, ?_⟩
  split
  · next k hk => simpa using AVal.lowBits_rel hv hk
  · rfl

theorem aexec_sound {P : Program} {i : Instr} {a : AConf} {c : Config} (h : a.Rel c)
    {L : List AConf} (hL : aexec P i a = some L) :
    exec P i c ≠ .halt ∧ ∀ c', exec P i c = .next c' → ∃ a' ∈ L, a'.Rel c' := by
  cases i with
  | goto l =>
    simp only [aexec, Option.some.injEq] at hL; subst hL
    refine ⟨by simp [exec], fun c' hc' => ?_⟩
    simp only [exec, Result.next.injEq] at hc'; subst hc'
    exact ⟨_, List.mem_singleton_self _, h.setPc l⟩
  | jump r l =>
    simp only [aexec, Option.some.injEq] at hL; subst hL
    refine ⟨by simp [exec], fun c' hc' => ?_⟩
    simp only [exec, Result.next.injEq] at hc'; subst hc'
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    have hv : (AVal.exact (a.pc + 1)).Rel (c.pc + 1) := by simp [AVal.Rel, h.pc]
    exact (h.put hv r).setPc l
  | goback r =>
    have hr := h.regs r
    simp only [aexec] at hL
    refine ⟨by simp only [exec]; split <;> simp, fun c' hc' => ?_⟩
    simp only [exec] at hc'
    split at hc'
    · next hlt =>
      simp only [Result.next.injEq] at hc'; subst hc'
      cases hg : a.get r with
      | exact n =>
        rw [hg] at hL hr
        simp only [AVal.Rel] at hr
        simp only [Option.some.injEq] at hL; subst hL
        rw [← hr]
        simp only [hlt, ↓reduceIte]
        exact ⟨_, List.mem_singleton_self _, h.setPc _⟩
      | low k =>
        rw [hg] at hL hr
        simp only [Option.some.injEq] at hL; subst hL
        exact ⟨_, goback_mem hr hlt, h.setPc _⟩
      | top =>
        rw [hg] at hL hr
        simp only [Option.some.injEq] at hL; subst hL
        exact ⟨_, goback_mem hr hlt, h.setPc _⟩
    · simp at hc'
  | eq r x l =>
    have hr := h.regs r
    have hx := h.val x
    simp only [aexec] at hL
    refine ⟨by simp only [exec]; split <;> simp, fun c' hc' => ?_⟩
    simp only [exec] at hc'
    cases hs : (a.get r).sameLow (a.val x) with
    | none =>
      rw [hs] at hL; simp only [Option.some.injEq] at hL; subst hL
      split at hc' <;> simp only [Result.next.injEq] at hc' <;> subst hc'
      · exact ⟨_, by simp, h.setPc l⟩
      · exact ⟨_, by simp, h.adv⟩
    | some b =>
      have hb := AVal.sameLow_rel hr hx hs
      rw [hs] at hL
      cases b <;> simp only [Option.some.injEq] at hL <;> subst hL <;>
        split at hc' <;> simp only [Result.next.injEq] at hc' <;> subst hc'
      all_goals first
        | exact ⟨_, List.mem_singleton_self _, h.setPc l⟩
        | exact ⟨_, List.mem_singleton_self _, h.adv⟩
        | simp_all
  | neq r x l =>
    have hr := h.regs r
    have hx := h.val x
    simp only [aexec] at hL
    refine ⟨by simp only [exec]; split <;> simp, fun c' hc' => ?_⟩
    simp only [exec] at hc'
    cases hs : (a.get r).sameLow (a.val x) with
    | none =>
      rw [hs] at hL; simp only [Option.some.injEq] at hL; subst hL
      split at hc' <;> simp only [Result.next.injEq] at hc' <;> subst hc'
      · exact ⟨_, by simp, h.adv⟩
      · exact ⟨_, by simp, h.setPc l⟩
    | some b =>
      have hb := AVal.sameLow_rel hr hx hs
      rw [hs] at hL
      cases b <;> simp only [Option.some.injEq] at hL <;> subst hL <;>
        split at hc' <;> simp only [Result.next.injEq] at hc' <;> subst hc'
      all_goals first
        | exact ⟨_, List.mem_singleton_self _, h.setPc l⟩
        | exact ⟨_, List.mem_singleton_self _, h.adv⟩
        | simp_all
  | right r =>
    simp only [aexec, Option.some.injEq] at hL; subst hL
    refine ⟨by simp [exec], fun c' hc' => ?_⟩
    simp only [exec, Result.next.injEq] at hc'; subst hc'
    exact ⟨_, List.mem_singleton_self _, (h.put (AVal.shr_rel (h.regs r)) r).adv⟩
  | left r x =>
    have h1 := h.put (AVal.shl_rel (h.regs r) (h.val x)) r
    cases x with
    | reg r2 =>
      simp only [aexec, Option.some.injEq] at hL; subst hL
      refine ⟨by simp [exec], fun c' hc' => ?_⟩
      simp only [exec, Result.next.injEq] at hc'; subst hc'
      exact ⟨_, List.mem_singleton_self _, (h1.put (AVal.shr_rel (h1.regs r2)) r2).adv⟩
    | const k =>
      simp only [aexec, Option.some.injEq] at hL; subst hL
      refine ⟨by simp [exec], fun c' hc' => ?_⟩
      simp only [exec, Result.next.injEq] at hc'; subst hc'
      exact ⟨_, List.mem_singleton_self _, h1.adv⟩
  | set r x =>
    simp only [aexec, Option.some.injEq] at hL; subst hL
    refine ⟨by simp [exec], fun c' hc' => ?_⟩
    simp only [exec, Result.next.injEq] at hc'; subst hc'
    exact ⟨_, List.mem_singleton_self _, (h.put (h.val x) r).adv⟩
  | read r =>
    obtain ⟨e, he⟩ := h.input
    refine ⟨by simp only [exec]; split <;> simp, fun c' hc' => ?_⟩
    simp only [exec] at hc'
    split at hc'
    · simp at hc'
    · next b bs hin =>
      simp only [Result.next.injEq] at hc'; subst hc'
      have hb : (AVal.exact (if b then 1 else 0)).Rel (if b then 1 else 0) := rfl
      have hp := (h.put hb r).adv
      simp only [aexec] at hL
      split at hL
      · next b' bs' ha =>
        simp only [Option.some.injEq] at hL; subst hL
        rw [ha, hin] at he
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨_, List.mem_singleton_self _, ⟨hp.pc, hp.size, hp.regs, ⟨e, rfl⟩⟩⟩
      · next ha =>
        simp only [Option.some.injEq] at hL; subst hL
        rw [ha, hin] at he
        simp only [List.nil_append] at he
        cases b
        · exact ⟨_, by simp, ⟨hp.pc, hp.size, hp.regs, ⟨bs, by simp [AConf.put, AConf.adv, ha]⟩⟩⟩
        · exact ⟨_, by simp, ⟨hp.pc, hp.size, hp.regs, ⟨bs, by simp [AConf.put, AConf.adv, ha]⟩⟩⟩
  | dump =>
    simp only [aexec, Option.some.injEq] at hL; subst hL
    refine ⟨by simp [exec], fun c' hc' => ?_⟩
    simp only [exec, Result.next.injEq] at hc'; subst hc'
    exact ⟨_, List.mem_singleton_self _, h.adv⟩
  | halt =>
    simp only [aexec] at hL
    split at hL
    · simp at hL
    · next ha =>
      obtain ⟨e, he⟩ := h.input
      have : c.input ≠ [] := by rw [he]; simp [ha]
      simp [exec, this]

theorem astep_sound {P : Program} {a : AConf} {c : Config} (h : a.Rel c) {L : List AConf}
    (hL : astep P a = some L) :
    step P c ≠ .halt ∧ ∀ c', step P c = .next c' → ∃ a' ∈ L, a'.Rel c' := by
  unfold astep at hL
  unfold step
  rw [h.pc]
  split at hL
  · next hn => rw [hn]; simp
  · next i hi => rw [hi]; exact aexec_sound h hL

theorem aClosed_sound {P : Program} {S : List AConf} (hS : aClosed P S = true) :
    ∀ c, (∃ a ∈ S, a.Rel c) →
      step P c ≠ .halt ∧ ∀ c', step P c = .next c' → ∃ a ∈ S, a.Rel c' := by
  rintro c ⟨a, ha, hac⟩
  unfold aClosed at hS
  have h := List.all_eq_true.mp hS a ha
  split at h
  · simp at h
  · next L hL =>
    obtain ⟨h1, h2⟩ := astep_sound hac hL
    refine ⟨h1, fun c' hc' => ?_⟩
    obtain ⟨a', ha', hr⟩ := h2 c' hc'
    exact ⟨a', by simpa using List.all_eq_true.mp h a' ha', hr⟩

theorem AConf.start_rel (P : Program) (bits e : List Bool) :
    (AConf.start P bits).Rel ((P.start bits).app e) where
  pc := rfl
  size := by simp [AConf.start, Program.start, Config.app]
  regs r := by
    simp only [AConf.start, AConf.get, Program.start, Config.app, Config.get,
      Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases P.init[r]? <;> simp [AVal.Rel]
  input := ⟨e, rfl⟩

/-- The counter decider: no data extension of `bits` makes `P` halt. -/
theorem counterDead_sound {P : Program} {bits : List Bool} (h : counterDead P bits = true)
    (e : List Bool) (m : Nat) : run P m ((P.start bits).app e) ≠ .halt := by
  unfold counterDead at h
  simp only at h
  split at h
  · next S _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact never_halts_of_inv (fun c => ∃ a ∈ S, a.Rel c) (aClosed_sound h.2) m _
      ⟨_, h.1, AConf.start_rel P bits e⟩
  · simp at h

/-! ## The combined classifier -/

theorem extraDead_sound {p : Word} {s : BState} (hs : parse p = some s)
    (h : extraDead s = true) : Dead p := by
  unfold extraDead at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨-, h⟩ | h
  · exact dead_of_cfgDead hs h
  · unfold counterCheck at h
    split at h
    · next bits hb =>
      split at h
      · next P hP =>
        rintro u ⟨P', d, hd, m, hm⟩
        obtain ⟨hP', rfl⟩ := decode_extend hs hb hd
        rw [hP] at hP'; cases hP'
        exact counterDead_sound h u m (by rw [← start_app]; exact hm)
      · simp at h
    · simp at h

theorem stateVerdict_sound (fuel : Nat) {p : Word} {s : BState} (hs : parse p = some s) :
    (stateVerdict fuel s).Holds p := by
  have hc := classifyState_sound fuel hs
  unfold stateVerdict
  cases hv : classifyState fuel s with
  | halts => rw [hv] at hc; exact hc
  | dead => rw [hv] at hc; exact hc
  | split =>
    rw [hv] at hc
    simp only
    split
    · next h => exact extraDead_sound hs h
    · exact hc
  | unknown =>
    simp only
    split
    · next h => exact extraDead_sound hs h
    · trivial

/-- Parser failures, completed runs, exact repeats, unreachable `%` and counters. -/
def Classifier.base (fuel : Nat) : Classifier where
  f := baseVerdict fuel
  sound _ _ hs := stateVerdict_sound fuel hs

/-- The verdict of `Classifier.base` on a word, parsing it first. -/
def classifyFull (fuel : Nat) (p : Word) : Verdict :=
  match parse p with
  | none => .dead
  | some s => stateVerdict fuel s

theorem classifyFull_sound (fuel : Nat) (p : Word) : (classifyFull fuel p).Holds p := by
  have := (Classifier.base fuel).verdict_sound p
  unfold Classifier.verdict at this
  unfold classifyFull
  cases hp : parse p with
  | none => rw [hp] at this; exact this
  | some s => rw [hp] at this; exact this

end Chaitin
