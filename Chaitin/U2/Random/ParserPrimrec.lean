import Chaitin.U2.Random.MachinePrimrec

/-!
# U2's `decode` is primitive recursive

Each parser function is primitive recursive through its copy in `Chaitin.U2.Random.Copies`.
`buildS` is split on its opcode, which ranges over a finite type.
-/

namespace Chaitin.U2

open Chaitin

variable {α : Type*} [Primcodable α]

theorem finishTok_primrec : Primrec₂ finishTok := by
  rw [finishTok_eq]; unfold finishTokS; primrec

@[fun_prop]
theorem finishTok_primrec' {n : α → ℕ} {t : α → Tok} (hn : Primrec n) (ht : Primrec t) :
    Primrec fun a => finishTok (n a) (t a) :=
  finishTok_primrec.comp hn ht

@[fun_prop]
theorem argReg_primrec : Primrec argReg := by
  unfold argReg; primrec

theorem build_primrec : Primrec₂ Op.build := by
  rw [build_eq]
  refine Primrec.finite_cases (F := fun o p => buildS o p.2) Primrec.fst fun o => ?_
  cases o <;> simp only [buildS] <;> primrec

@[fun_prop]
theorem build_primrec' {o : α → Op} {l : α → List Arg} (ho : Primrec o) (hl : Primrec l) :
    Primrec fun a => (o a).build (l a) :=
  build_primrec.comp ho hl

@[fun_prop]
theorem close_primrec : Primrec PState.close := by
  rw [close_eq]; unfold closeS; primrec

theorem pstart_primrec : Primrec₂ PState.start := by
  unfold PState.start; primrec

@[fun_prop]
theorem pstart_primrec' {s : α → PState} {c : α → Code} (hs : Primrec s) (hc : Primrec c) :
    Primrec fun a => (s a).start (c a) :=
  pstart_primrec.comp hs hc

theorem feed_primrec : Primrec₂ feed := by
  rw [feed_eq]; unfold feedS; primrec

@[fun_prop]
theorem feed_primrec' {s : α → PState} {c : α → Code} (hs : Primrec s) (hc : Primrec c) :
    Primrec fun a => feed (s a) (c a) :=
  feed_primrec.comp hs hc

@[fun_prop]
theorem viable_primrec {s : α → PState} {n acc : α → ℕ} (hs : Primrec s) (hn : Primrec n)
    (hacc : Primrec acc) : Primrec fun a => viable (s a) (n a) (acc a) := by
  rw [viable_eq]; unfold viableS; primrec

theorem feedProg_primrec : Primrec₂ BState.feedProg := by
  rw [feedProg_eq]; unfold feedProgS; primrec

@[fun_prop]
theorem feedProg_primrec' {s : α → BState} {b : α → Bool} (hs : Primrec s) (hb : Primrec b) :
    Primrec fun a => (s a).feedProg (b a) :=
  feedProg_primrec.comp hs hb

theorem feedBit_primrec : Primrec₂ BState.feedBit := by
  rw [feedBit_eq]; unfold feedBitS; primrec

@[fun_prop]
theorem feedBit_primrec' {s : α → BState} {b : α → Bool} (hs : Primrec s) (hb : Primrec b) :
    Primrec fun a => (s a).feedBit (b a) :=
  feedBit_primrec.comp hs hb

@[fun_prop]
theorem parse_primrec : Primrec parse := by
  rw [parse_eq]; unfold parseS; primrec

@[fun_prop]
theorem decode_primrec : Primrec decode := by
  unfold decode; rw [finish_eq]; unfold finishS; primrec

end Chaitin.U2
