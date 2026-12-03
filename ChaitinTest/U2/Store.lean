import Chaitin.U2.Store

/-!
Tests of the fact store (`Chaitin.U2.Store`): its lines read back what they write, bounds
intersect exactly across exponents, and a store in a temporary directory keeps its partition,
merges its logs, skips torn and damaged lines, reports facts that do not intersect, compacts,
purges, and claims batches. The semantics key hashes only `Syntax` and `Machine`.
-/

namespace Chaitin.U2.StoreTests

open Chaitin.U2.Store Chaitin.U2.Run

def fact (key : String) (lo hi exp : Nat) (code : String := "good") : Fact :=
  { key, R := 60, t := 60, td := 0, fuel := 1000, lo, hi, exp, code }

def part : Partition :=
  { settings := { R := 60, t := 60, td := 0, fuel := 1000 }, note := "share 32",
    cells := #["0.1", "0.2.3", "1"] }

def fast : Claims := { pollMs := 10, beatMs := 10, staleMs := 600000 }

/-- Whether `s` contains `t`. -/
def has (s t : String) : Bool := (s.splitOn t).length > 1

/-! ### Lines -/

#guard parseFact (fact "0.1" 3 5 4).line == some (fact "0.1" 3 5 4)
#guard parseFact ({ fact "@top" 0 7 3 with host := "h.local", pid := 12, time := 99 }).line ==
  some { fact "@top" 0 7 3 with host := "h.local", pid := 12, time := 99 }
#guard parseFact ((fact "0.1" 3 5 4).line.replace "lo 3" "lo 2") == none
#guard parseFact ((fact "0.1" 3 5 4).line ++ "0") == none
#guard parseFact "fact" == none
#guard parsePartition part.body == some part
#guard parsePartition ({ part with note := "" }).body == some { part with note := "" }
#guard parsePartition (part.body.replace "cell 1\n" "") == none
#guard part.problem.isNone
#guard ({ part with cells := #["a b"] }).problem.isSome
#guard ({ part with cells := #["@x"] }).problem.isSome
#guard ({ part with cells := #["a", "a"] }).problem.isSome
#guard part.id != ({ part with note := "share 16" }).id

/-! ### Bounds: exact intersection at a common exponent -/

-- [1/4, 1] ∩ [5/8, 7/8] = [5/8, 7/8], from the second fact alone.
#guard let b := (Bound.ofFact (fact "k" 1 4 2)).add (fact "k" 5 7 3)
  (b.lo, b.hi, b.exp, b.facts) == (5, 7, 3, [fact "k" 5 7 3])
-- ∩ [11/16, 20/16] = [11/16, 14/16]: the ends from different facts.
#guard let b := ((Bound.ofFact (fact "k" 1 4 2)).add (fact "k" 5 7 3)).add (fact "k" 11 20 4)
  (b.lo, b.hi, b.exp, b.facts) == (11, 14, 4, [fact "k" 11 20 4, fact "k" 5 7 3])
-- A tie keeps the earlier fact, and one fact that gives both ends is kept alone.
#guard let b := (Bound.ofFact (fact "k" 2 3 2)).add (fact "k" 4 6 3)
  (b.loFact, b.hiFact, b.facts) == (fact "k" 2 3 2, fact "k" 2 3 2, [fact "k" 2 3 2])
#guard let b := (Bound.ofFact (fact "k" 1 4 2)).add (fact "k" 2 7 3)
  (b.loFact, b.hiFact, b.facts) == (fact "k" 1 4 2, fact "k" 2 7 3, [fact "k" 2 7 3])
-- [0, 1/2] ∩ [3/4, 1] is empty.
#guard !((Bound.ofFact (fact "k" 0 1 1)).add (fact "k" 3 4 2)).consistent
#guard ((Bound.ofFact (fact "k" 0 1 1)).add (fact "k" 2 4 2)).consistent
#guard sumBounds [(Bound.ofFact (fact "k" 1 4 2)).add (fact "k" 5 7 3), .ofFact (fact "t" 1 1 1)] ==
  (9, 11, 3)
#guard compactFacts #[fact "b" 1 4 2, fact "a" 0 1 1, fact "b" 5 7 3, fact "a" 3 4 2] ==
  #[fact "a" 0 1 1, fact "a" 3 4 2, fact "b" 5 7 3]
-- By code: each code's best facts are kept.
#guard compactFacts #[fact "k" 1 4 2 "y", fact "k" 5 7 3 "x", fact "k" 0 8 3 "y"] ==
  #[fact "k" 5 7 3 "x", fact "k" 1 4 2 "y"]
-- A deeper fact no better than a shallower one is kept too, so that the key's depth survives.
#guard compactFacts #[fact "k" 1 4 2, { fact "k" 2 8 3 with R := 64 }, { fact "k" 0 8 3 with R := 64 }] ==
  #[fact "k" 1 4 2, { fact "k" 2 8 3 with R := 64 }]
#guard compactFacts #[fact "k" 1 4 2, { fact "k" 3 8 3 with R := 64 }] ==
  #[{ fact "k" 3 8 3 with R := 64 }]

/-! ### The semantics key -/

open Lean Elab Command in
run_cmd do
  unless semanticsModules == ["Chaitin.U2.Machine", "Chaitin.U2.Syntax"] do
    throwError "the semantics key covers {semanticsModules}"
  let root ← Chaitin.Cli.repoRoot (← getFileName)
  let srcs ← semanticsModules.mapM fun m => do
    return (m, ← IO.FS.readFile ((root / System.mkFilePath (m.splitOn ".")).addExtension "lean"))
  unless semanticsKeyOf srcs == semanticsKey do throwError "the same sources give another key"
  unless semanticsKey.startsWith s!"sem-v1-lean-{Lean.versionString}-" do
    throwError "the key is {semanticsKey}"
  for (m, _) in srcs do
    let edited := srcs.map fun (n, s) => (n, if n == m then s ++ "\n" else s)
    if semanticsKeyOf edited == semanticsKey then throwError "an edit to {m} keeps the key"
  -- The deciders are not in it: the key is a function of these two sources alone.
  let best ← IO.FS.readFile (root / "Chaitin" / "U2" / "Best.lean")
  if semanticsKeyOf (srcs ++ [("Chaitin.U2.Best", best)]) == semanticsKey then
    throwError "adding a source keeps the key"
  unless semanticsKey != codeKey do throwError "the semantics key is the code key"

/-! ### A store in a temporary directory -/

open Lean Elab Command in
run_cmd do
  let root ← IO.FS.createTempDir
  try
    -- The partition: written by the first process, read by the next, and another one refused.
    unless (← (openStore root none fast).toBaseIO) matches .error _ do
      throwError "a store with no partition opened"
    let s ← openStore root (some part) fast
    unless s.dir == root / semanticsKey && s.part == part do throwError "the store is {s.dir}"
    let s' ← openStore root none fast
    unless s'.part == part do throwError "the partition read back is {repr s'.part}"
    let other := { part with cells := #["0.1", "0.2"] }
    match ← (openStore root (some other) fast).toBaseIO with
    | .ok _ => throwError "a store opened with another partition"
    | .error e =>
      unless has (toString e) part.id && has (toString e) other.id do
        throwError "the partition mismatch does not name both: {e}"
    unless (← (openStore root (some { part with cells := #["a b"] }) fast).toBaseIO) matches .error _ do
      throwError "a partition with a blank in a key opened"
    -- Two logs, merged: the facts of one key intersect across them.
    s.withLog fun l => l.append [fact "0.1" 1 4 2, fact topKey 1 2 3]
    s.withLog fun l => l.append [fact "0.1" 5 7 3]
    let ld ← s.load
    let some b := ld.best["0.1"]? | throwError "no bound for 0.1"
    let some top := ld.best[topKey]? | throwError "no bound for the top"
    unless (b.lo, b.hi, b.exp) == (5, 7, 3) && (top.lo, top.hi, top.exp) == (1, 2, 3) &&
        ld.facts == 3 && ld.damaged == 0 && ld.torn == 0 && ld.missing s == ["0.2.3", "1"] &&
        ld.bounds s == none do
      throwError "the store loads {repr ld.best.toList}"
    unless b.loFact.host == (← hostName) && b.loFact.pid == (← IO.Process.getPID).toNat do
      throwError "the fact is not stamped: {b.loFact.body}"
    unless { b.loFact with host := "unknown", pid := 0, time := 0 } == fact "0.1" 5 7 3 do
      throwError "the fact read back is {b.loFact.body}"
    -- Facts outside the partition, with a bad code or with lo > hi are not written.
    for bad in [fact "9" 0 1 0, fact "1" 0 1 0 "a b", fact "1" 3 2 0] do
      unless (← (s.withLog fun l => l.append [fact "1" 0 1 0, bad]).toBaseIO) matches .error _ do
        throwError "the fact {bad.body} was written"
    unless (← s.load).facts == 3 do throwError "a refused batch was written in part"
    -- A torn last line is skipped quietly; a line that does not check, with a warning.
    let logs ← s.logs
    let some l0 := logs[0]? | throwError "no log"
    let t0 ← IO.FS.readFile l0
    IO.FS.writeFile l0 (t0 ++ String.ofList ((fact "1" 0 1 0).line.toList.take 30))
    let ld ← s.load
    unless ld.torn == 1 && ld.damaged == 0 && ld.facts == 3 do
      throwError "a torn line gives {ld.facts} facts, {ld.torn} torn, {ld.damaged} damaged"
    let some l1 := logs[1]? | throwError "no second log"
    let t1 ← IO.FS.readFile l1
    let t1' := t1.replace "lo 5 " "lo 6 "
    unless t1' != t1 do throwError "the second log has no fact lo 5"
    IO.FS.writeFile l1 t1'
    let ld ← s.load false
    unless ld.damaged == 1 && ld.facts == 2 &&
        (ld.best["0.1"]?.map fun b => (b.lo, b.hi, b.exp)) == some (1, 4, 2) do
      throwError "a damaged line gives {ld.facts} facts, {ld.damaged} damaged"
    IO.FS.writeFile l1 t1
    -- Facts that do not intersect are reported, and left out of the bounds.
    s.withLog fun l => l.append [fact "1" 0 1 1, fact "1" 3 4 2, fact "0.2.3" 1 2 2,
      fact "0.2.3" 3 3 3 "bad"]
    let ld ← s.load true true
    unless ld.inconsistent.map (·.1) == #["1"] && !ld.best.contains "1" &&
        ld.missing s == ["1"] do
      throwError "the inconsistent facts give {ld.inconsistent.map (·.1)}"
    -- Compaction keeps the best facts; the log of a running process is left alone.
    let before ← s.load false true
    let open_ ← s.openLog
    open_.append [fact "1" 0 1 0]
    let c ← s.compact false
    -- The logs A, B and C, and the three that the refused batches left with no fact.
    unless c.logs == 6 && c.live == 1 && (← s.logs).size == 2 && c.kept == 6 do
      throwError "the compaction gives {repr c}"
    let some cf := c.file | throwError "no compacted log"
    let r ← s.readLog cf
    let unstamped := r.facts.map fun f => { f with host := "unknown", pid := 0, time := 0 }
    unless unstamped == #[fact "0.1" 5 7 3, fact "0.2.3" 3 3 3 "bad", fact "0.2.3" 1 2 2,
        fact "1" 0 1 1, fact "1" 3 4 2, fact topKey 1 2 3] do
      throwError "the compacted log holds {r.facts.map (·.body)}"
    let after ← s.load false true
    for (k, b) in before.best do
      unless (after.best[k]?.map fun a => (a.lo, a.hi, a.exp)) == some (b.lo, b.hi, b.exp) do
        throwError "the compaction changed the bound of {k}"
    unless after.best.size == before.best.size &&
        after.inconsistent.map (·.1) == before.inconsistent.map (·.1) do
      throwError "the compaction changed the keys"
    open_.close
    let c ← s.compact false
    unless c.logs == 2 && c.live == 0 && (← s.logs).size == 1 do
      throwError "the second compaction gives {repr c}"
    -- A purge drops the facts of a code, also those that a running process appends later.
    let some b := (← s.load false true).best["0.2.3"]? | throwError "no bound for 0.2.3"
    unless (b.lo, b.hi, b.exp) == (3, 3, 3) do throwError "the bad fact is not the best"
    let open_ ← s.openLog
    let c ← s.purge "bad" false
    unless c.logs == 1 && c.live == 1 && c.dropped == 1 do throwError "the purge gives {repr c}"
    open_.append [fact "0.2.3" 4 4 3 "bad"]
    let ld ← s.load false true
    let some b := ld.best["0.2.3"]? | throwError "no bound for 0.2.3"
    unless (b.lo, b.hi, b.exp) == (1, 2, 2) && ld.purged == 1 do
      throwError "after the purge, 0.2.3 is {b.loFact.body}"
    open_.close
    -- The live files are gone once the logs are closed.
    let left := (← s.dir.readDir).filter fun e => e.fileName.endsWith ".live"
    unless left.isEmpty do throwError "live files left: {left.map (·.fileName)}"
    -- Claims of batches: exclusive, released, and taken over once stale.
    unless (← s.tryClaim "b1") && !(← s.tryClaim "b1") do throwError "the claim is not exclusive"
    unless (← s.claimState "b1") == .held && (← s.claimState "b2") == .free do
      throwError "the claim states are wrong"
    unless !(← s.claimOrTakeOver "b1") do throwError "a fresh claim was taken over"
    let stale := { s with cl := { fast with staleMs := 0 } }
    unless (← stale.claimState "b1") == .stale && (← stale.claimOrTakeOver "b1") do
      throwError "a stale claim was not taken over"
    let x ← s.withClaim "b2" (s.claimState "b2")
    let y ← s.claimState "b2"
    unless x == some .held && y == .free do throwError "withClaim gives {repr x}, then {repr y}"
    unless (← s.withClaim "b1" (pure ())).isNone do throwError "withClaim ran on a held claim"
    s.release "b1"
    -- A stale claim of the partition is taken over by the next process.
    let root2 ← IO.FS.createTempDir
    try
      IO.FS.createDirAll (root2 / semanticsKey)
      IO.FS.writeFile (claimPath (partitionPath (root2 / semanticsKey))) ""
      let s2 ← openStore root2 (some part) { fast with staleMs := 0 }
      unless s2.part == part do throwError "the stale partition claim was not taken over"
    finally
      IO.FS.removeDirAll root2
  finally
    IO.FS.removeDirAll root

end Chaitin.U2.StoreTests
