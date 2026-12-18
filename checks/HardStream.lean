import ATL.Complexity.HardHeaderMachine
import ATL.Complexity.HardCollect

open ATL ATL.Complexity Encoding Transducer

def stopWith (b : Bool) : Machine 1 0 :=
  ⟨0,fun _ => some b,fun _ z => ⟨0,z,.stay⟩⟩

def checkStream {n a : Nat} (M : Machine n a) (w : Word) (k : Nat) : IO Unit := do
  let bits := HardCollect.collect M w k
  unless bits == HardWriter.target M k w && bits.length == HardCollect.count M w k do
    throw (IO.userError "stream mismatch")
  let header := HardHeader.bits n a k w.length
  unless bits.take header.length == header do throw (IO.userError "header mismatch")
  IO.println s!"stream n={n} a={a} input={w} k={k} bits={bits.length}"

/-- Keep the finite visited work cells in an array between machine ticks. -/
def simulate {s : Nat} (T : Transducer s 1) (w : Word) (expected : Word) : IO Unit := do
  let mut q := T.start
  let mut pos : Position w := 0
  let mut head := 0
  let mut cells : Array (Symbol 1) := #[]
  let mut output : Word := []
  for t in [:200000] do
    if T.halt q then
      unless output.reverse == expected && pos.val == 0 && head == Adjacent.offset 4 4 w do
        throw (IO.userError "transducer mismatch")
      IO.println s!"header input={w} ticks={t} cells={cells.size} bits={expected.length}"
      return
    if head == cells.size then cells := cells.push .blank
    let cmd := T.transition q (read w pos) (cells[head]?.getD .blank)
    cells := cells.set! head cmd.write
    q := cmd.target
    pos := shift pos cmd.inputMove
    head := move head cmd.workMove
    if let some bit := cmd.emit then output := bit :: output
  throw (IO.userError "tick limit")

def main : IO Unit := do
  for w in [[],[true],[false,true,false]] do
    for k in [:3] do
      for b in [true,false] do checkStream (stopWith b) w k
  let moving : Machine 2 0 := ⟨0,fun q => if q == 0 then none else some true,
    fun _ x => ⟨1,x,.right⟩⟩
  checkStream moving [true,false] 1
  for w in [[],[false],[true,false]] do
    for k in [:2] do
      simulate (HardHeaderMachine.writer 1 0 4 k) w (HardHeader.bits 1 0 k w.length)
