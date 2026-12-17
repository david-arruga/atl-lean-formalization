import ATL.Complexity.SATBuildTypes

/-! Run the finite transition functions on a checked array. Compare the
physical output cell by cell, including temporary space and the end blank.
A false local answer must leave the entire masked table unchanged. -/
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

private def sample (text : String) (ok : Bool) : IO Unit := do
  let w := bits text
  let some x := SATInput.parse w | throw (IO.userError "bad fixture")
  let fs := TypeElimination.closure x.tree
  let mask := fs.map fun f => match f with
    | .neg _ => ok
    | _ => false
  let row := SATChoices.pick fs mask
  unless ((TypeElimination.types x.tree).contains row) == ok do
    throw (IO.userError "unexpected reference label")
  let t := SATTypeBits.tape x mask [true,false,true]
  let steps ← run SATLocalSweep.machine.2 (-3) t 2000000 ok (some (-3)) t
  IO.println s!"bits={w.length} local={ok} ticks={steps}"

def main : IO Unit := do
  let h := "1010"
  let a := "0000"
  let w := bits (h ++ a)
  let some x := SATInput.parse w | throw (IO.userError "atom")
  let o := SATTypeRead.output x
  unless SATTypeRead.vector o 4 == bits "0110" &&
      SATTypeRead.decode o w.length == (TypeElimination.types x.tree).map (List.map SATIntervals.payload) do
    throw (IO.userError "wrong type vector")
  let t ← run SATBuildTypes.machine 0 (Machine.initialTape w) 2000000 true (some (-3)) o
  IO.println s!"vector=0110 ticks={t}"
  sample (h ++ "001" ++ a) true
  sample (h ++ "010" ++ a ++ a) true
  sample (h ++ "1001" ++ a) false
  sample (h ++ "1011" ++ a ++ a) true
  for bad in ["","0100000",h ++ a ++ "0",h ++ "110"] do
    let _ ← run SATBuildTypes.machine 0 (Machine.initialTape (bits bad)) 100000 false none
      (fun _ => .blank)
  IO.println "rejected=4"
