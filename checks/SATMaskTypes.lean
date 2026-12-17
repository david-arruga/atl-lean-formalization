import ATL.Complexity.SATMaskTypes

/-! Run the finite transition functions on a checked array. Compare the
physical output cell by cell, including temporary space and the end blank.
Compare every intermediate mask with the corresponding subset. -/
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

private def trace (x : FormulaInput) : IO Unit := do
  let _ : Inhabited (Symbol SATCanvas.space) := ⟨.blank⟩
  let n := (encodeFormula x).length
  let s := SATTableCounter.start x
  let base := (Array.range 256).map fun j : Nat => s ((j : Int)-128)
  let mut cells := base
  let m := SATSparseCarry.machine
  let domain := TypeElimination.closure x.tree
  let expected := subsets domain
  let mut count := 0
  for row in expected do
    let snapshot := cells
    let now := SATCounterLayout.physical (fun i => snapshot[(i+128).toNat]!)
    unless SATMaskTypes.current now n == row.map SATIntervals.payload do
      throw (IO.userError s!"incorrect subset at {count}")
    let mut q := m.start
    let mut i : Int := -3
    for _ in [:2*n+7] do
      unless -128 ≤ i && i < 128 && (m.answer q).isNone do
        throw (IO.userError "premature halt or bad address")
      let j := (i+128).toNat
      let cmd := m.transition q cells[j]!
      cells := cells.set! j cmd.write
      i := i+cmd.move.offset
      q := cmd.target
    count := count+1
    unless i == -3 && m.answer q == some (decide (count < expected.length)) do
      throw (IO.userError "incorrect carry or return address")
  unless cells == base do throw (IO.userError "overflow did not restore tape")
  let labels := SATMaskTypes.labels (SATReadRows.output x) n
  unless labels == (TypeElimination.types x.tree).map (List.map SATIntervals.payload) do
    throw (IO.userError "incorrect local filter")
  IO.println s!"bits={n} masks={count} local={labels.length}"

def main : IO Unit := do
  let a := "0000"
  let h := "1010"
  let sig := "1101110"
  let y := "00010"
  let g := "10001" ++ y
  let xg := "01101" ++ g
  for text in [h ++ a,h ++ "001001" ++ a,h ++ "001010" ++ a ++ "001" ++ a,
      sig ++ "010" ++ g ++ xg,sig ++ "001" ++ xg,sig ++ "01110" ++ g,
      sig ++ "10110" ++ g ++ y] do
    let w := bits text
    let some x := SATInput.parse w | throw (IO.userError "bad fixture")
    trace x
    if w.length ≤ 14 then
      let t ← run SATEnumerate.idle 0 (Machine.initialTape w) 100000 true (some (-3))
        (SATCounterLayout.physical (SATTableCounter.start x))
      IO.println s!"full ticks={t}"
  for text in ["","0100000",h ++ a ++ "0",sig ++ "110"] do
    let _ ← run SATEnumerate.idle 0 (Machine.initialTape (bits text)) 100000 false none
      (fun _ => .blank)
  IO.println "rejected=4"
