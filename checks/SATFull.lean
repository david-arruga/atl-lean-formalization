import ATL.Complexity.SATFullDecision

/-! Exercise binary decision and compare final cells with the elimination reference. -/
open ATL ATL.Encoding ATL.Complexity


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

open TypeElimination Voting
private def baseOf (x : FormulaInput) : Array (Symbol SATStamp.size) :=
  (Array.range ((encodeFormula x).length+4)).map fun j : Nat =>
    SATReadRows.output x ((j : Int)-3)

private def check (name : String) (f : InputFormula 1 1) (ans : Bool) : IO Unit := do
  let x : FormulaInput := ⟨1,1,f⟩
  let w := encodeFormula x
  unless x.sat == ans do throw (IO.userError "reference answer")
  let rs := survivors f
  let flags := (SATLive.candidates x).map fun r => rs.contains r
  let cells := baseOf x
  let base : SATCanvas.Base := fun i => if i < -3 then .blank else cells[(i+3).toNat]?.getD .blank
  let out := SATCanvas.board base
    (SATTypeBits.bits (SATRootSlot.result x flags))
  let t ← run SATFullDecision.machine 0 (Machine.initialTape w) 20000000 ans (some (-3))
    (SATPairLayout.image SATFullInput.wire (SATLayerInterface.clean out))
  IO.println s!"{name} answer={ans} ticks={t}"

def main : IO Unit := do
  let a : InputFormula 1 1 := .atom 0
  let valid := encodeFormula ⟨1,1,a⟩
  let zero := encodeFormula ⟨0,1,.atom 0⟩
  for bad in [[],zero,valid.dropLast,valid ++ [false]] do
    let _ ← run SATFullDecision.machine 0 (Machine.initialTape bad) 100000 false none
      (fun _ => .blank)
  IO.println "malformed or zero players=4"
  check "atom" a true
  check "contradiction" (.neg (.disj a (.neg a))) false
  check "until" (.until #v[true] a a) true
  check "escape" (.neg (.always #v[false] a)) true
