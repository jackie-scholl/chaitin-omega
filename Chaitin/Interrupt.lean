module

public import Std.Async.Signal

/-!
Interrupts of a long command (`omega u2-deepen`): SIGINT, SIGTERM and SIGHUP, caught with the
signal waiters of `Std.Async` (libuv). The first one sets a flag that the command polls, so that it
can stop at once and clean up (release its claims); a second one, while it cleans up, exits the
process at once with `exitSignal` of its number. `Watch.stop` gives them their default action back.
-/

@[expose] public section

namespace Chaitin.Interrupt

open Std.Async

/-- The exit code of a process stopped by the signal `n`: `128 + n`, as a shell reports it. -/
def exitSignal (n : Nat) : UInt32 := (128 + n).toUInt32

/-- The name of the signal `n` (SIGINT, SIGTERM, SIGHUP), or `signal n`. -/
def signalName : Nat → String
  | 1 => "SIGHUP"
  | 2 => "SIGINT"
  | 15 => "SIGTERM"
  | n => s!"signal {n}"

/-- The signals caught. -/
def caught : List Signal := [.sigint, .sigterm, .sighup]

/-- Signal handlers installed by `watch`: the flag they set, and their waiters. -/
structure Watch where
  /-- The number of the first signal caught, once one is. -/
  flag : IO.Ref (Option Nat)
  /-- The waiters of the signals. -/
  waiters : List Signal.Waiter

/-- Waits for the next signal of `w`, by a callback rather than a thread, so that nothing blocks
the end of the process: the first one sets `flag` to its number, a later one exits the process at
once with `exitSignal` of its number. -/
partial def arm (flag : IO.Ref (Option Nat)) (w : Signal.Waiter) : IO Unit := do
  let t ← w.wait
  discard <| IO.mapTask (t := t) fun
    | .ok n => do
      if (← flag.get).isSome then
        try IO.eprintln s!"{signalName n.toNat} again: exiting at once" catch _ => pure ()
        IO.Process.exit (exitSignal n.toNat).toUInt8
      flag.set (some n.toNat)
      arm flag w
    | .error _ => pure ()

/-- Catches SIGINT, SIGTERM and SIGHUP until `Watch.stop`: the first one sets the flag to its
number (1, 2 or 15, the same on Linux and macOS); a later one exits the process at once with
`exitSignal` of its number, without cleaning up. -/
def watch : IO Watch := do
  let flag ← IO.mkRef (none : Option Nat)
  let waiters ← caught.mapM fun s => Signal.Waiter.mk s true
  for w in waiters do arm flag w
  return { flag, waiters }

/-- Stops catching the signals: they get their default action back. -/
def Watch.stop (w : Watch) : IO Unit :=
  for x in w.waiters do x.stop

end Chaitin.Interrupt
