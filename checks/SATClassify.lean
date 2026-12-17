import ATL.Complexity.SATClassify

/-! Run the finite transition functions on a checked array. Compare the
physical output cell by cell, including temporary space and the end blank.
The starts and representative positions below are independent fixtures. -/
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

private def check (text : String) (starts fresh : List Nat) : IO Unit := do
  let w := bits text
  let some x := SATInput.parse w | throw (IO.userError "bad fixture")
  let s := SATIndex.result x
  let o := SATDistinct.output x
  unless SATIndex.positions x == starts && SATRepresentatives.selected o w.length == fresh do
    throw (IO.userError "incorrect representative set")
  unless SATRepresentatives.recover o w.length ==
      (TypeElimination.closure x.tree).map SATIntervals.payload do
    throw (IO.userError "changed closure")
  let t ← run SATDistinct.machine 0 (Machine.initialTape w)
    (min 2000000 (91*(w.length+5)^7)) true (some (-3)) o
  let mut pairs := 0
  let mut equal := 0
  for i in starts do
    for j in starts do
      let same := SATTrial.item x i == SATTrial.item x j
      let _ ← run SATCompare.machine w.length (SATPins.store (SATLocate.starts i j) s)
        (min 500000 (SATCompare.budget w.length)) same (some (SATLocate.endpoint x j))
        (SATPins.store SATPins.empty s)
      pairs := pairs+1
      equal := equal+same.toNat
  IO.println s!"bits={w.length} starts={starts.length} fresh={fresh.length} pairs={pairs} equal={equal} ticks={t}"

def main : IO Unit := do
  let a := "0000"
  let h := "1010"
  check (h ++ a) [4] [4]
  check (h ++ "010" ++ a ++ a) [4,7,11] [4,7]
  check (h ++ "001001" ++ a) [4,7,10] [4,7,10]
  let sig := "1101110"
  let y := "00010"
  let x := "01100" ++ y
  let g := "10001" ++ y
  check (sig ++ "010" ++ x ++ x) [7,10,15,20,25] [7,10,15]
  check (sig ++ "010" ++ g ++ "01101" ++ g) [7,10,15,20,25,30] [7,10,15,20]
  check (sig ++ "10110" ++ g ++ y) [7,12,17,22] [7,12,17]
  for bad in ["","0100000","1000000",sig ++ "00011",sig ++ "110",sig ++ "010" ++ x,
              sig ++ y ++ "0"] do
    let _ ← run SATDistinct.machine 0 (Machine.initialTape (bits bad)) 100000 false none
      (fun _ => .blank)
  IO.println "rejected=7"
