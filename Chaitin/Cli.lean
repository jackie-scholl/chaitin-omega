module

/-!
Helpers for the commands of `omega` (`Chaitin/U2/Commands.lean`): number formatting, the argument
parser driven by a command table, timing, and a worker pool with a deadline. Untrusted, except
`fixedBits`, the bits of `Ω_U2` that bounds fix (`Chaitin.U2.bitString_binPrefix_Ω_U2`): the
parallel run of the proved bounds function is in `Chaitin.U2.ParRun`.
-/

@[expose] public section

namespace Chaitin.Cli

/-- The first `k` binary digits of `n / d`, for `n < d`. -/
def binString (n d k : Nat) : String :=
  String.ofList ((List.range k).map fun i => if (n * 2 ^ (i + 1) / d) % 2 = 1 then '1' else '0')

/-- A word as a string of `0`s and `1`s. -/
def bitString (w : List Bool) : String := String.ofList (w.map fun b => if b then '1' else '0')

/-- The leading bits that `lo / 2^n` and `hi / 2^n` share: the largest `k ≤ n` with
`lo / 2^(n-k) = hi / 2^(n-k)`, or `0` if there is none. -/
def sharedBits (n lo hi : Nat) : Nat := go n
where
  /-- The largest `k ≤ j` with `lo / 2^(n-k) = hi / 2^(n-k)`, or `0`. -/
  go : Nat → Nat
    | 0 => 0
    | j + 1 => if lo / 2 ^ (n - (j + 1)) = hi / 2 ^ (n - (j + 1)) then j + 1 else go j

theorem sharedBits_go_le (n lo hi : Nat) : ∀ j, sharedBits.go n lo hi j ≤ j
  | 0 => Nat.le_refl 0
  | j + 1 => by
    have := sharedBits_go_le n lo hi j
    simp only [sharedBits.go]
    split <;> omega

theorem sharedBits_go_spec (n lo hi : Nat) : ∀ j, sharedBits.go n lo hi j = 0 ∨
    lo / 2 ^ (n - sharedBits.go n lo hi j) = hi / 2 ^ (n - sharedBits.go n lo hi j)
  | 0 => .inl rfl
  | j + 1 => by
    simp only [sharedBits.go]
    split
    · exact .inr ‹_›
    · exact sharedBits_go_spec n lo hi j

theorem sharedBits_le (n lo hi : Nat) : sharedBits n lo hi ≤ n := sharedBits_go_le n lo hi n

/-- The shared bits are `0`, or `lo` and `hi` agree on that many of their `n` bits. -/
theorem sharedBits_spec (n lo hi : Nat) : sharedBits n lo hi = 0 ∨
    lo / 2 ^ (n - sharedBits n lo hi) = hi / 2 ^ (n - sharedBits n lo hi) :=
  sharedBits_go_spec n lo hi n

/-- The leading bits that `lo / 2^n` and `hi / 2^n` share, as a string. Bounds
`lo / 2^n ≤ Ω_U2 ≤ hi / 2^n` make them the first bits of `Ω_U2`
(`Chaitin.U2.bitString_binPrefix_Ω_U2`). -/
def fixedBits (n lo hi : Nat) : String := binString lo (2 ^ n) (sharedBits n lo hi)

/-- The fixed bits after the leading zeros of `fixedBits n lo hi`. -/
def significantBits (n lo hi : Nat) : Nat :=
  sharedBits n lo hi - ((fixedBits n lo hi).toList.takeWhile (· == '0')).length

/-- `x` with `d` decimals (negative numbers print as 0). -/
def fmtF (x : Float) (d : Nat := 2) : String :=
  let m := 10 ^ d
  let i := (x * m.toFloat).round.toUInt64.toNat
  if d == 0 then toString i
  else
    let f := toString (i % m)
    s!"{i / m}.{String.ofList (List.replicate (d - f.length) '0')}{f}"

/-- `-log2` of the width of `[lo / 2^n, hi / 2^n]`, to two decimals: the precision of the bounds,
which moves with every improvement, unlike the shared bits. -/
def precision (n lo hi : Nat) : String :=
  if hi ≤ lo then "∞" else fmtF (n.toFloat - Float.log2 (hi - lo).toFloat) 2

/-- The line that gives the precision of `lo / 2^n` and `hi / 2^n`, how many leading bits they
share, and how many of those come after the leading zeros. -/
def sharedLine (n lo hi : Nat) : String :=
  s!"  precision -log2(hi - lo) = {precision n lo hi}; the endpoints share {sharedBits n lo hi} leading bits, {significantBits n lo hi} significant: 0.{fixedBits n lo hi}"

/-- Cut the jobs into about `k` contiguous slices `(start, count)` of similar cost. -/
def cutSlices (costs : Array Nat) (k : Nat) : Array (Nat × Nat) := Id.run do
  let total := costs.foldl (· + ·) 0
  let mut slices := #[]
  let mut start := 0
  let mut cum := 0
  for i in [0:costs.size] do
    cum := cum + costs[i]!
    if i + 1 < costs.size && cum * k ≥ (slices.size + 1) * total then
      slices := slices.push (start, i + 1 - start)
      start := i + 1
  return slices.push (start, costs.size - start)

/-- `s` padded on the left with `c` to `w` characters. -/
def padLeft (c : Char) (w : Nat) (s : String) : String :=
  String.ofList (List.replicate (w - s.length) c) ++ s

/-- `s` padded on the left with spaces to `w` columns. -/
def pad (w : Nat) (s : String) : String := padLeft ' ' w s

/-- `x` as a percentage of `total` (`-` when `total` is not positive). -/
def pct (x total : Float) : String := if total ≤ 0 then "-" else fmtF (100 * x / total) ++ "%"

/-- `i` in decimal, padded with leading zeros to `w` digits. -/
def padNum (w i : Nat) : String := padLeft '0' w (toString i)

/-- Leaves the file untouched when it already holds `s`, so that Lake does not rebuild it. -/
def writeIfChanged (p : System.FilePath) (s : String) : IO Unit := do
  if ← p.pathExists then
    if (← IO.FS.readFile p) == s then return
  IO.FS.writeFile p s

/-- The repository root: the nearest directory above `file` that holds `lakefile.toml`. The tests
that read the tree while they are built call it on `Lean.Elab.getFileName`. -/
def repoRoot (file : System.FilePath) : IO System.FilePath := do
  let mut d := file
  for _ in [0:32] do
    d := d.parent.getD "."
    if ← (d / "lakefile.toml").pathExists then return d
    if d == "." then break
  throw (IO.userError s!"no lakefile.toml above {file}")

/-- The names `C000`, `C001`, … of `count` slices, padded to a common width (at least 3). -/
def sliceNames (count : Nat) : Array String :=
  let w := max 3 (toString (count - 1)).length
  (Array.range count).map fun i => s!"C{padNum w i}"

/-- The words joined by spaces, in lines of at most `width` columns where the words allow: the
first line starts with `first`, the others with `indent`. -/
def wrap (first indent : String) (words : List String) (width : Nat := 100) : String :=
  let rec /-- The lines from the remaining words and the current line; `fresh` when the line
    has no word yet. -/ go : List String → String → Bool → List String
    | [], cur, _ => [cur]
    | w :: ws, cur, fresh =>
      if fresh then go ws (cur ++ w) false
      else if (cur ++ " " ++ w).length ≤ width then go ws (cur ++ " " ++ w) false
      else cur :: go ws (indent ++ w) false
  "\n".intercalate (go words first true)

/-- The items separated by commas, wrapped as by `wrap`. -/
def wrapList (first indent : String) (items : List String) (width : Nat := 100) : String :=
  let n := items.length
  wrap first indent (items.zipIdx.map fun (s, i) => if i + 1 < n then s ++ "," else s) width

/-! ### Timing and a worker pool -/

/-- `force v`, as an `IO` call that is not inlined: the actions after the call come after the
computation of `v`. A pure `let` gives no such order, since the compiler may move or drop it. -/
@[noinline] def forceIO {α : Type} (force : α → Bool) (v : α) : IO Bool := pure (force v)

/-- The value of `x ()` and the milliseconds it took; `forceIO` computes the value before the
second clock read. Not inlined, so that `x ()` cannot become a closed term computed elsewhere. -/
@[noinline] def timed {α : Type} (force : α → Bool) (x : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let v := x ()
  discard <| forceIO force v
  let t1 ← IO.monoMsNow
  return (v, t1 - t0)

/-- Runs `f` on the `items` on `workers` dedicated threads, starting none after the monotonic
time `deadline` (ms) and waiting for the ones still going until `hard`. For each item: its
nanoseconds and value, or `none` if it was not run or did not finish. Also the items still going
at `hard`, with their start times (ns). The threads of those keep running: the caller exits the
process to stop them. A worker calls `onDone i ns v` after item `i` finishes. -/
def pool {α β : Type} (workers : Nat) (items : Array α) (f : α → β) (force : β → Bool)
    (deadline hard : Nat) (onDone : Nat → Nat → β → IO Unit := fun _ _ _ => pure ()) :
    IO (Array (Option (Nat × β)) × Array (Nat × Nat)) := do
  let refs ← (Array.range workers).mapM fun _ => IO.mkRef (#[] : Array (Nat × Nat × β))
  let curs ← (Array.range workers).mapM fun _ => IO.mkRef (none : Option (Nat × Nat))
  let next ← IO.mkRef 0
  let tasks ← (refs.zip curs).mapM fun (rf, cur) => IO.asTask (prio := .dedicated) do
    repeat
      if (← IO.monoMsNow) ≥ deadline then break
      let i ← next.modifyGet fun i => (i, i + 1)
      if h : i < items.size then
        let t0 ← IO.monoNanosNow
        cur.set (some (i, t0))
        let x := f items[i]
        discard <| forceIO force x
        let t1 ← IO.monoNanosNow
        rf.modify (·.push (i, t1 - t0, x))
        cur.set none
        onDone i (t1 - t0) x
      else break
  repeat
    if ← tasks.allM fun t => (IO.hasFinished t : IO Bool) then break
    if (← IO.monoMsNow) ≥ hard then break
    IO.sleep 1
  let mut out : Array (Option (Nat × β)) := items.map fun _ => none
  for rf in refs do
    for (i, ns, x) in ← rf.get do
      out := out.set! i (some (ns, x))
  let mut going : Array (Nat × Nat) := #[]
  for t in tasks, cur in curs do
    if !(← IO.hasFinished t) then
      if let some c ← cur.get then going := going.push c
  return (out, going)

/-! ### Commands and their arguments -/

/-- What an argument must parse as: a natural number, or any string. -/
inductive ParamKind where
  | nat
  | str

/-- A positional argument: required when it has no default; the default is a value, or the name
of an earlier argument whose value it takes. -/
structure Param where
  /-- The name shown in the usage text. -/
  name : String
  /-- What the value must parse as. -/
  kind : ParamKind := .nat
  /-- The default value, or the name of an earlier argument; `none` when required. -/
  dflt : Option String := none

/-- The arguments of a command, with the defaults filled in. -/
structure Args where
  /-- The values, in the order of the command's parameters, then of its options. -/
  vals : Array String

/-- Argument `i` as a natural number (0 if absent or not a number). -/
def Args.nat (a : Args) (i : Nat) : Nat := ((a.vals[i]?).bind String.toNat?).getD 0

/-- Argument `i` as a string (empty if absent). -/
def Args.str (a : Args) (i : Nat) : String := a.vals[i]?.getD ""

/-- An entry of a command table. -/
structure Command where
  /-- The name, then its aliases. -/
  names : List String
  /-- The positional arguments. -/
  params : List Param
  /-- The options `--name value` (or `--name=value`), each with a default value. -/
  flags : List Param := []
  /-- The one-line description in the usage text. -/
  help : String
  /-- Runs the command on its parsed arguments, returning the exit code. -/
  run : Args → IO UInt32

/-- A required argument. -/
def req (name : String) (kind : ParamKind := .nat) : Param := { name, kind }

/-- An optional argument with the default `dflt`. -/
def opt (name dflt : String) (kind : ParamKind := .nat) : Param := { name, kind, dflt }

/-- Runs `act` and exits with 0. -/
def ok (act : IO Unit) : IO UInt32 := do act; return 0

/-- The argument in the usage text: `name`, or `[name=default]`. -/
def Param.show (a : Param) : String :=
  match a.dflt with
  | none => a.name
  | some d => s!"[{a.name}={d}]"

/-- The option in the usage text: `[--name=default]`. -/
def Param.showFlag (a : Param) : String := s!"[--{a.name}={a.dflt.getD ""}]"

/-- The command's name followed by its arguments, as in the usage text. -/
def Command.synopsis (c : Command) : String :=
  " ".intercalate (c.names.headD "" :: c.params.map Param.show ++ c.flags.map Param.showFlag)

/-- The usage text from the command table. -/
def usage (prog : String) (cmds : List Command) : String :=
  s!"usage: {prog} COMMAND [ARGS]\n" ++
  String.join (cmds.map fun c =>
    let aliases := match c.names.tail with
      | [] => ""
      | al => s!" (also {", ".intercalate al})"
    s!"  {c.synopsis}{aliases}\n      {c.help}\n")

/-- The arguments of `c` from `argv`, or an error. -/
def parseArgs (c : Command) (argv : List String) : Except String Args := do
  let name := c.names.headD ""
  let mut flagVals : Array String := c.flags.toArray.map (·.dflt.getD "")
  let mut rest := argv
  let mut pos : List String := []
  repeat
    match rest with
    | [] => break
    | a :: more =>
      rest := more
      match a.dropPrefix? "--" with
      | none => pos := pos ++ [a]
      | some opt =>
        let (key, inline) := match opt.toString.splitOn "=" with
          | [k] => (k, none)
          | k :: v => (k, some ("=".intercalate v))
          | [] => ("", none)
        let some i := c.flags.findIdx? (·.name == key)
          | throw s!"{name}: unknown option --{key} (usage: {c.synopsis})"
        let v ← match inline, rest with
          | some v, _ => pure v
          | none, v :: more => do rest := more; pure v
          | none, [] => throw s!"{name}: option --{key} needs a value (usage: {c.synopsis})"
        flagVals := flagVals.set! i v
  let argv := pos
  if argv.length > c.params.length then
    throw s!"{name}: too many arguments (usage: {c.synopsis})"
  let mut vals : Array String := #[]
  let mut i := 0
  for a in c.params do
    let v ← match argv[i]?, a.dflt with
      | some v, _ => pure v
      | none, some d =>
        match (c.params.take i).findIdx? (·.name == d) with
        | some j => pure vals[j]!
        | none => pure d
      | none, none => throw s!"{name}: missing argument {a.name} (usage: {c.synopsis})"
    if let .nat := a.kind then
      if v.toNat?.isNone then
        throw s!"{name}: {a.name} must be a natural number, not \"{v}\""
    vals := vals.push v
    i := i + 1
  return ⟨vals ++ flagVals⟩

/-- Runs the command of the table named by the first argument. -/
def dispatch (prog : String) (cmds : List Command) (args : List String) : IO UInt32 := do
  match args with
  | [] | ["help"] | ["--help"] | ["-h"] =>
    IO.println (usage prog cmds)
    return 0
  | name :: rest =>
    match cmds.find? (·.names.contains name) with
    | none =>
      IO.eprintln s!"{prog}: unknown command {name}\n{usage prog cmds}"
      return 2
    | some c =>
      match parseArgs c rest with
      | .error e =>
        IO.eprintln s!"{prog} {e}"
        return 2
      | .ok a => c.run a

end Chaitin.Cli
