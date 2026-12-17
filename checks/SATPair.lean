import ATL.Complexity.SATPairFragment

/-! Check binary entry and nested pruning. Earlier deletions must
remain visible to later parents until the current round commits. -/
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

private def nested (x : FormulaInput) : IO Unit := do
  let visit := SATChildAny.machine (SATChildQueries.rootQuery (fun a b => a && !b))
  let cells := (Array.range 256).map fun j : Nat => SATReadRows.output x ((j : Int)-128)
  let base : SATCanvas.Base := fun i => cells[(i+128).toNat]?.getD .blank
  let ready := fun v => SATPairLayout.outer (SATCanvas.board base (SATTypeBits.bits v))
  let b := (encodeFormula x).length
  let c := SATBankRound.budget b 4 (2*(2*b+7))
  let mut total := 0
  for v in SATChoices.masks 4 do
    let hasEarly := (v.take 2).contains true
    let d := [false,false,v[2]! && hasEarly,v[3]! && hasEarly]
    let t ← run (SATPairRound.machine visit) (-3) (ready v) (SATBankRound.budget b 4 c)
      (v != d) (some (-3)) (ready d)
    let u ← run (SATPairLoop.machine visit) (-3) (ready v) (SATBankLoop.budget b 4 c)
      true (some (-3)) (ready (bits "0000"))
    total := total+t+u
  IO.println s!"nested=32 ticks={total}"

def main : IO Unit := do
  let m := SATPairDecision.machine SATPairFragment.check
  let h := "1010"
  let a := "0000"
  let some x := SATInput.parse (bits (h ++ a)) | throw (IO.userError "atom")
  nested x
  for bad in ["","0100000",h ++ a ++ "0",h ++ "110"] do
    let _ ← run m 0 (Machine.initialTape (bits bad)) 100000 false none (fun _ => .blank)
  IO.println "rejected=4"
  for (f,answer) in [(a,true),("001" ++ a,true),("001010" ++ a ++ "001" ++ a,false)] do
    let w := bits (h ++ f)
    let some y := SATInput.parse w | throw (IO.userError "parse")
    unless y.sat == answer && (TypeElimination.Voting.slots y.tree).isEmpty do
      throw (IO.userError "unexpected reference answer or slot")
    let survivors := TypeElimination.survivors y.tree
    let flags := (SATLive.candidates y).map fun row => survivors.contains row
    let out := SATPairLayout.outer (SATCanvas.board (SATReadRows.output y)
      (SATTypeBits.bits (SATRootSlot.result y flags)))
    let t ← run m 0 (Machine.initialTape w) 2000000 answer (some (-3))
      (SATPairLayout.image SATPairInput.wire out)
    IO.println s!"binary={w.length} answer={answer} ticks={t}"
