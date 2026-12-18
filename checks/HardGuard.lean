import ATL.Complexity.HardGuardMachine
import Std.Data.HashMap.Basic

open ATL ATL.Complexity Encoding Transducer

def stopWith (b : Bool) : Machine 1 0 :=
  ⟨0,fun _ => some b,fun _ x => ⟨0,x,.stay⟩⟩

def checkWords (w : Word) (k : Nat) (b : Bool) : IO Unit := do
  let M := stopWith b
  let full := HardWriter.target M k w
  let first := HardFirstAtom.word 1 0 k w
  let deadline := HardDeadlineWord.word 1 0 k w
  let guard := HardGuard.word M k w
  let d := HardDouble.span k w.length
  let ns := HardNames.names 1 0 d
  let suffix := HardCompose.tree (HardSeed.seed M ns d w) ++ HardDeadline.negBits ++
    HardCompose.tree (HardGuard.rest M ns d)
  unless first == full.take (HardFirstMachine.cut 1 0 k w.length) &&
      deadline == full.take deadline.length && guard ++ suffix == full do
    throw (IO.userError "canonical word mismatch")
  IO.println s!"input={w} k={k} answer={b} first={first.length} deadline={deadline.length} guard={guard.length}"

/-- Cache the transition table on demand. The key records the control,
input position and each possible work symbol of this one-extra-symbol tape. -/
def simulate {s : Nat} (T : Transducer s 1) (w : Word) (home : Nat) (expected : Word) : IO Unit := do
  let mut q := T.start
  let mut pos : Position w := 0
  let mut head := 0
  let mut cells : Array (Symbol 1) := #[]
  let mut output : Word := []
  let mut cache : Std.HashMap (Nat × Nat × Nat) (Command s 1) := {}
  for t in [:3000000] do
    if T.halt q then
      unless output.reverse == expected && pos.val == 0 && head == home do
        throw (IO.userError "machine output or return position")
      IO.println s!"ticks={t} cells={cells.size} bits={expected.length}"
      return
    if head == cells.size then cells := cells.push .blank
    let x := cells[head]?.getD .blank
    let code := match x with
      | .blank => 0
      | .input false => 1
      | .input true => 2
      | .work _ => 3
    let key := (q.val,pos.val,code)
    let cmd ← match cache[key]? with
      | some cmd => pure cmd
      | none =>
        let cmd := T.transition q (read w pos) x
        cache := cache.insert key cmd
        pure cmd
    cells := cells.set! head cmd.write
    q := cmd.target
    pos := shift pos cmd.inputMove
    head := move head cmd.workMove
    if let some bit := cmd.emit then output := bit :: output
  throw (IO.userError "tick limit")

def main (args : List String) : IO Unit := do
  for w in [[],[true],[false,true,false]] do
    for k in [:3] do
      for b in [true,false] do checkWords w k b
  simulate (HardFirstMachine.machine 1 0 6 0) [] (Adjacent.offset 6 4 [])
    (HardFirstAtom.word 1 0 0 [])
  simulate (HardDeadlineMachine.machine 1 0 4 1) [false] (Adjacent.offset 4 5 [false])
    (HardDeadlineWord.word 1 0 1 [false])
  -- The complete prefix simulation traverses the unrolled machine tables.
  if args.contains "--extended" then
    simulate (HardGuardMachine.machine (stopWith true) 6 0) [] (Adjacent.offset 6 5 [])
      (HardGuard.word (stopWith true) 0 [])
