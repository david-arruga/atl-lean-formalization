import ATL.Complexity.SATBoundedDecision

/-! Exercise register lookup, slot and player traversal, coalition agreement, bounded dispatch and restoration. -/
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

open TypeElimination Voting
private def baseOf (x : FormulaInput) : Array (Symbol SATStamp.size) :=
  (Array.range ((encodeFormula x).length+4)).map fun j : Nat =>
    SATReadRows.output x ((j : Int)-3)

private def cache (s : DecisionLink.Tape SATChildView.width) : Array (Symbol SATChildView.width) :=
  (Array.range 256).map fun j : Nat => s ((j : Int)-128)

private def exercise (label s : String) (expected : Nat) : IO Unit := do
  let some x := SATInput.parse (bits s) | throw (IO.userError label)
  let b := s.length
  let cells := baseOf x
  let base : SATCanvas.Base := fun i => if i < -3 then .blank else cells[(i+3).toNat]?.getD .blank
  let es := (SATReadRows.recover base b).filter fun e => SATRankOrder.isNext (SATVirtual.key x e)
  let owners := (slots x.tree).map (fun q => q.1.toList)
  unless es.length == expected && owners.length == expected do throw (IO.userError "slot count")
  let ink := fun bit => SATCanvas.paint base (-2) (b+2)
    (List.replicate (closure x.tree).length bit) (SATSnapshot.bank [true,false,true] [bit,!bit])
  let parent := SATCanvas.board base (ink false)
  let pair := fun child => SATChildView.pairTape parent (SATCanvas.board child (ink true))
  let raw := cache (pair base)
  let clean := fun i : Int => raw[(i+128).toNat]?.getD .blank
  let mut total := 0
  for k in [:max es.length x.players + 1] do
    let mark := SATQueryTape.base x (SATRegisterPins.target (some k)) k
    let data := cache (pair fun i => if i == (k : Int) then mark else base i)
    let tape := fun i : Int => data[(i+128).toNat]?.getD .blank
    let dest := (es[k]?.map (fun e => (e.addr : Int))).getD (-3)
    total := total + (← run SATRegisterFind.locate (-3) tape
      (min 2000000 (SATRegisterFind.cost b)) (decide (k < es.length)) (some dest) tape)
    for (e,j) in es.zipIdx do
      let limit := min 2000000 (SATRegisterEqual.budget b)
      total := total + (← run SATRegisterEqual.machine.2 e.addr tape limit (k == j) (some e.addr) tape)
      if k == j then
        total := total + (← run SATRegisterWrite.storeRank e.addr clean limit true (some e.addr) tape)
        total := total + (← run SATRegisterWrite.release e.addr tape (4*b+17) true (some e.addr) clean)
      if k < x.players then
        total := total + (← run SATRegisterBit.machine.2 e.addr tape
          (SATRegisterBit.clock b) owners[j]![k]! (some e.addr) tape)
  let good := owners.all fun w => w.contains true && w.contains false
  total := total + (← run SATRegisterTeams.machine.2 (-3) clean
    (min 2000000 (SATRegisterTeams.cost b)) good (some (-3)) clean)
  let same := owners.all fun l => owners.all (· == l)
  let common := same && good && expected != 0
  total := total + (← run SATSameTeam.machine.2 (-3) clean
    (min 2000000 (SATSameTeam.clock b)) same (some (-3)) clean)
  total := total + (← run SATCommonCheck.machine.2 (-3) clean
    (min 2000000 (SATCommonCheck.clock b)) common (some (-3)) clean)
  for k in [:4] do
    total := total + (← run (SATSlotCount.machine k).2 (-3) clean
      (min 2000000 (SATSlotCount.clock b k)) (expected == k+1) (some (-3)) clean)
  IO.println s!"{label} slots={expected} proper={good} same={same} common={common} ticks={total}"

private def dispatch (s : String) : IO Unit := do
  let some x := SATInput.parse (bits s) | throw (IO.userError "dispatch")
  let f := x.tree
  let rs := types f
  let cells := baseOf x
  let base : SATCanvas.Base := fun i => if i < -3 then .blank else cells[(i+3).toNat]?.getD .blank
  let masks := SATChoices.masks (closure f).length
  for ans in [true,false] do
    let some p := rs.find? (fun p => survivesNext f p [p] == ans)
      | throw (IO.userError "missing singleton")
    let mask := (closure f).map (p.contains ·)
    let v := masks.map (· == mask)
    let d := List.replicate (masks.idxOf mask) false
    let data := cache (SATChildView.clean (SATCanvas.board base
      (SATCanvas.paint base (-2) (s.length+2) mask (SATSnapshot.bank v d))))
    let tape := fun i : Int => data[(i+128).toNat]?.getD .blank
    for limit in [1,2] do
      let m := (slots f).length
      let ok := decide (m ≤ limit) && ans
      let t ← run (SATBoundedPairs.machine limit).2 (-3) tape 5000000 ok (some (-3)) tape
      IO.println s!"slots={m} limit={limit} next={ans} guarded={ok} ticks={t}"

private def binary (s : String) : IO Unit := do
  let w := bits s
  let some x := SATInput.parse w | throw (IO.userError "binary")
  let rs := survivors x.tree
  let flags := (SATLive.candidates x).map fun r => rs.contains r
  let out := SATPairLayout.outer (SATCanvas.board (SATReadRows.output x)
    (SATTypeBits.bits (SATRootSlot.result x flags)))
  unless x.sat do throw (IO.userError "reference answer")
  let t ← run (SATBoundedDecision.machine 2) 0 (Machine.initialTape w) 5000000 true (some (-3))
    (SATPairLayout.image SATPairInput.wire out)
  IO.println s!"binary slots={(slots x.tree).length} ticks={t}"

def main : IO Unit := do
  let c := "11010"
  let a := "0000"
  exercise "none" (c ++ a) 0
  exercise "different" (c ++ "10010" ++ "01101" ++ a) 2
  exercise "collision" (c ++ "01110" ++ "10010" ++ a) 1
  exercise "grand" (c ++ "01110" ++ "01111" ++ a) 2
  exercise "empty" (c ++ "10100" ++ a ++ a) 1
  exercise "three" ("111010" ++ "011101" ++ "011001" ++ "011010" ++ a) 3
  exercise "last-bit" ("111010" ++ "011100" ++ "011101" ++ a) 2
  exercise "equal" (c ++ "01110" ++ "01110" ++ a) 2
  exercise "generated" (c ++ "10010" ++ "01110" ++ a) 2
  dispatch (c ++ "01110" ++ a)
  dispatch (c ++ "01110" ++ "01110" ++ a)
  binary (c ++ "01110" ++ a)
