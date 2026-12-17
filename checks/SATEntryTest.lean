import ATL.Complexity.SATEntryTest

/-! Run the finite transition functions on a checked array. Compare the
entire pinned tape after every decision.
The collision counts are independent fixtures. -/
open ATL ATL.Encoding ATL.Complexity

private def bits (s : String) : Word := s.toList.map (· == '1')

private def run {n a : Nat} (m : Machine n a) (start : Int) (input : DecisionLink.Tape a)
    (limit : Nat) (ok : Bool) (finish : Nat) (expected : DecisionLink.Tape a) : IO Nat := do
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
  unless 0 ≤ i && i ≤ finish do throw (IO.userError "cursor outside input")
  for j in [:256] do
      unless cells[j]! == expected ((j : Int)-128) do
        throw (IO.userError s!"wrong cell {(j : Int)-128}")
  return t

open SATVirtual

private def check (text : String) (extra : Nat) : IO Unit := do
  let w := bits text
  let some x := SATInput.parse w | throw (IO.userError "bad fixture")
  let es := entries x
  unless (SATRetain.representatives x).map (key x) ==
      (TypeElimination.closure x.tree).map SATIntervals.payload do
    throw (IO.userError "closure order")
  let mut collisions := 0
  let mut slowest := 0
  for e in es do
    for f in es do
      let same := key x e == key x f
      if same && e != f then collisions := collisions+1
      let tape := SATEntryTest.pinned x (SATLocate.starts e.addr f.addr)
      let t ← run (SATEntryTest.machine e.kind f.kind)
        (if e.addr ≤ f.addr then 0 else w.length) tape
        (min 200000 (SATEntryTest.bound w.length)) same w.length tape
      slowest := max slowest t
  IO.println s!"pairs={es.length^2} collisions={collisions} max={slowest}"
  unless collisions == extra do throw (IO.userError "collision count")

def main : IO Unit := do
  let sig := "1101110"
  let y := "00010"
  let g := "10001" ++ y
  let xg := "01101" ++ g
  check ("1010" ++ "0010010000") 2
  check (sig ++ "010" ++ g ++ xg) 4
  check (sig ++ "001" ++ xg) 8
  check (sig ++ "01110" ++ g) 0
  check (sig ++ "10110" ++ g ++ y) 0
