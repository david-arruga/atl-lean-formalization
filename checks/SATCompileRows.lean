import ATL.Complexity.SATRowInterface

/-! Run the finite transition functions on a checked array. Compare the
physical output cell by cell, including temporary space and the end blank.
The expected closure lengths below are independent fixtures. -/
open ATL ATL.Encoding ATL.Complexity

private def bits (s : String) : Word := s.toList.map (· == '1')

private def run {n a : Nat} (m : Machine n a) (start : Int) (input : DecisionLink.Tape a)
    (limit : Nat) (ok : Bool) (finish : Option Int) (expected : DecisionLink.Tape a) : IO Nat := do
  let _ : Inhabited (Symbol a) := ⟨.blank⟩
  let mut q := m.start
  let mut i := start
  let mut t := 0
  let mut cells := (Array.range 256).map fun j : Nat => input ((j : Int)-128)
  while t < limit && (m.answer q).isNone do
    unless -128 ≤ i && i < 128 do throw (IO.userError "outside fixture array")
    let j := (i+128).toNat
    let cmd := m.transition q cells[j]!
    cells := cells.set! j cmd.write
    i := i+cmd.move.offset
    q := cmd.target
    t := t+1
  unless m.answer q == some ok do throw (IO.userError s!"decision after {t} ticks")
  if let some target := finish then
    unless i == target do throw (IO.userError s!"cursor {i}, expected {target}")
    for j in [:256] do
      unless cells[j]! == expected ((j : Int)-128) do
        throw (IO.userError s!"wrong cell {(j : Int)-128}")
  return t

private def check (text : String) (count : Nat) : IO Unit := do
  let w := bits text
  let some x := SATInput.parse w | throw (IO.userError "bad fixture")
  let output := SATReadRows.output x
  let words := SATRowInterface.expand output w.length
  unless words == (TypeElimination.closure x.tree).map SATIntervals.payload &&
      words.length == count do
    throw (IO.userError s!"incorrect closure, expected {count}, observed {words.length}")
  let t ← run SATCompileRows.machine 0 (Machine.initialTape w)
    (min 5000000 (2112*(w.length+5)^7)) true (some (-3)) output
  IO.println s!"bits={w.length} descriptors={count} ticks={t}"

private def shortWords : IO Unit := do
  let mut good := 0
  let mut bad := 0
  for n in [:10] do
    for v in [:2^n] do
      let w := (List.range n).map (fun i => v.testBit i)
      match SATInput.parse w with
      | none =>
        let _ ← run SATCompileRows.machine 0 (Machine.initialTape w) 100000 false none
          (fun _ => .blank)
        bad := bad+1
      | some x =>
        let o := SATReadRows.output x
        unless SATRowInterface.expand o n == (TypeElimination.closure x.tree).map SATIntervals.payload do
          throw (IO.userError "wrong expansion")
        let _ ← run SATCompileRows.machine 0 (Machine.initialTape w) 500000 true (some (-3)) o
        good := good+1
  unless good == 4 && bad == 1019 do throw (IO.userError "short word totals")
  IO.println s!"short words accepted={good} rejected={bad}"

def main : IO Unit := do
  shortWords
  let a := "0000"
  let h := "1010"
  check (h ++ a) 2
  check (h ++ "001001" ++ a) 3
  check (h ++ "001010" ++ a ++ "001" ++ a) 4
  let sig := "1101110"
  let y := "00010"
  let g := "10001" ++ y
  let xg := "01101" ++ g
  check (sig ++ "010" ++ g ++ xg) 8
  check (sig ++ "001" ++ xg) 6
  check (sig ++ "01110" ++ g) 8
  check (sig ++ "10110" ++ g ++ y) 10
  for bad in ["","0100000","1000000",sig ++ "00011",sig ++ "110",sig ++ "010" ++ y,
              sig ++ y ++ "0"] do
    let _ ← run SATCompileRows.machine 0 (Machine.initialTape (bits bad)) 100000 false none
      (fun _ => .blank)
  IO.println "rejected=7"
