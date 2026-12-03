import Chaitin.U2.Sample

/-!
# Tests of `omega u2-sample`

The counts of `sampleHalt` on programs whose halting probability is known by hand.
-/

namespace Chaitin.U2.SampleTests

open Chaitin.U2 Chaitin.U2.Sample

/-- `sampleProgram` on the text `s` (with its data), or the empty result if it does not parse. -/
def sampleText (s : String) (n : Nat := 2000) (maxReads : Nat := 200) : SampleResult :=
  match parseWord s with
  | .ok (P, d) => sampleProgram P d n 1000 maxReads 7
  | .error _ => {}

-- Reads `a` until it is 1 (`a = 0` jumps back to label 0), then halts: probability 1.
#guard sampleText "!a=a,b,a%" == { samples := 2000, halts := 2000 }

-- Halts on a first bit 1; on 0 it jumps to the `=` at label 2 (`b = 2`) and loops there.
#guard
  let r := sampleText "!a&b,10=a,c,b%"
  r.samples == 2000 && r.halts + r.loops == 2000 && 900 < r.halts && r.halts < 1100

-- Halts on a first bit 1; on 0 it jumps to label 4, past `%`: an illegal branch.
#guard
  let r := sampleText "!a&b,100=a,c,b%"
  r.halts + r.fatal == 2000 && 900 < r.halts && r.halts < 1100

-- The same with the data bit 1 given: every run halts; with 0 given, none does.
#guard sampleText "!a&b,100=a,c,b%1" == { samples := 2000, halts := 2000 }
#guard sampleText "!a&b,100=a,c,b%0" == { samples := 2000, fatal := 2000 }

-- Never halts: a loop without reads, a loop that reads forever, unread data at `%`.
#guard sampleText "=a,a,a%" == { samples := 2000, loops := 2000 }
#guard sampleText "!a=a,a,b%" == { samples := 2000, reads := 2000 }
#guard sampleText "%1" == { samples := 2000, fatal := 2000 }

-- From a configuration mid-run: at the `=` of `!a=a,b,a%` with `a = 1`, it halts at once.
#guard
  match parseWord "!a=a,b,a%" with
  | .ok (P, _) => sampleHalt P ⟨1, #[1, 0], []⟩ 10 1000 0 1 == { samples := 10, halts := 10 }
  | .error _ => false

#guard (wilson 2000 2000).2 == 1 && (wilson 0 2000).1 == 0 && (wilson 0 2000).2 < 0.002

#guard (parseWord "!a=a,b,a").toOption.isNone && (parseWord "%2").toOption.isNone &&
  (parseWord "&a,aa%").toOption.isNone

/--
info: u2-sample !a&b,100=a,c,b% fuel 1000: 1000 samples of at most 100 data bits past the 0 given, seed 1
  halted 509, looped 0, illegal 491, out of fuel 0, out of reads 0
  halting fraction 0.5090, 95% interval [0.4780, 0.5399] (Wilson; undecided runs counted as halting for the upper end)
-/
#guard_msgs in
#eval IO.println ((report "!a&b,100=a,c,b%" 1000 1000 100 1).toOption.getD "")

end Chaitin.U2.SampleTests
