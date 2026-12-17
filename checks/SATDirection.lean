import ATL.Complexity.SATDirectionLayer

/-! Run physical witness updates and check every cell after return. -/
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

private def exercise (label : String) (e : Eventuality 1 1) (o : Nat) : IO Unit := do
  let x : FormulaInput := ⟨1,1,e.claim⟩
  let rs := types e.claim
  let some parent := rs.find? (fun p => p.contains e.claim && e.pending p &&
      !p.contains e.goal && survivesNext e.claim p [p])
    | throw (IO.userError "missing cycle")
  let some leaf := rs.find? (fun p => p.contains e.claim && p.contains e.goal &&
      Eventuality.hasWitness e.claim e [parent,p] 0)
    | throw (IO.userError "missing goal")
  let cells := baseOf x
  let base : SATCanvas.Base := fun i => if i < -3 then .blank else cells[(i+3).toNat]?.getD .blank
  let masks := SATChoices.masks (closure e.claim).length
  let mask := fun p : List (InputFormula 1 1) => (closure e.claim).map (p.contains ·)
  let d := List.replicate (masks.idxOf (mask parent)) false
  for h in [0,1] do
    let bits := masks.map fun w => h == 1 && w == mask leaf
    let row := SATChildView.clean (SATCanvas.board base
      (SATCanvas.paint base (-2) ((encodeFormula x).length+2) (mask parent) (SATSnapshot.bank bits d)))
    let z := SATDirectionTape.tape SATDirectionMark.empty (SATDirectionAll.base row)
    let ans := Eventuality.layer e.claim e [parent,leaf] (h+1) 0
    unless ans == (h == 1) do throw (IO.userError "wrong height")
    let t ← run SATDirectionCell.machine o z 3000000 ans (some (-3)) z
    IO.println s!"{label} height={h+1} answer={ans} ticks={t}"

private def collision : IO Unit := do
  let a : InputFormula 1 1 := .atom 0
  let x : FormulaInput := ⟨1,1,.next #v[true] (.always #v[true] a)⟩
  let cells := baseOf x
  let base : SATCanvas.Base := fun i => if i < -3 then .blank else cells[(i+3).toNat]?.getD .blank
  let z := SATChildView.clean (SATCanvas.board base (fun _ => .blank))
  let t ← run SATDirectionSource.machine 8 z 100000 true (some 4) z
  IO.println s!"duplicate continuation ticks={t}"

def main : IO Unit := do
  let a : InputFormula 1 1 := .atom 0
  collision
  exercise "reach" (.reach #v[true] (.neg a) a) 4
  exercise "escape" (.escape #v[false] a) 7
