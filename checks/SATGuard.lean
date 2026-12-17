import ATL.Complexity.SATGuardContract

/-! Check derived size tracks and physical vote tests independently. -/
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

private def sizes (label s : String) (m : Nat) : IO Unit := do
  let some x := SATInput.parse (bits s) | throw (IO.userError label)
  unless (slots x.tree).length == m do throw (IO.userError "unexpected slot count")
  let cells := baseOf x
  let base : SATCanvas.Base := fun i => if i < -3 then .blank else cells[(i+3).toNat]?.getD .blank
  let row := fun bit => SATCanvas.board base (SATCanvas.paint base (-2) (s.length+2)
    (List.replicate (closure x.tree).length bit) (SATSnapshot.bank [true,false,true] [bit,!bit]))
  let data := cache (SATChildView.pairTape (row false) (row true))
  let pair := fun i : Int => data[(i+128).toNat]?.getD .blank
  let clean := SATSizeLayout.board pair (fun _ => .blank)
  let ready := SATProfileWorkspace.start pair x.players (m+m)
  let t ← run SATSizePrepare.prepare (-3) clean (SATSizePrepare.cost s.length) true (some 0) ready
  let u ← run SATSizePrepare.cleanup 0 ready (SATSizePrepare.release s.length) true (some (-3)) clean
  let mut total := 0
  for ans in [true,false] do
    let z ← run (SATSizeNext.machine (DecisionSeq.stop SATSizeLayout.width ans))
      (-3) clean (SATSizeNext.clock x 0) ans (some (-3)) clean
    total := total+z
  IO.println s!"{label} players={x.players} slots={m} setup={t} clear={u} loops={total}"

private def guards (n m : Nat) (ids : List Nat) : IO Unit := do
  let mut count := 0
  let mut hits := 0
  let mut total := 0
  for mask in SATChoices.masks n do
    let c := Vector.ofFn fun a : Fin n => mask[a.val]!
    for i in ids do
      let ds := SATProfileStrip.code (m+m) n i
      let v := SATProfileGuard.votes n m ds
      for j in [:m] do
        let tape := SATGuardTape.state c ds m j 0
        for sign in [true,false] do
          let ans := if sign then decide (SATVoteGuard.positive c v j)
            else decide (SATVoteGuard.negative c v j)
          let z ← run (SATGuardMachine.test sign).2 0 tape 100000 ans (some 0) tape
          total := total+z
          hits := hits+ans.toNat
          count := count+1
  IO.println s!"players={n} slots={m} guards={count} true={hits} ticks={total}"

def main : IO Unit := do
  let c := "11010"
  let a := "0000"
  sizes "none" (c ++ a) 0
  sizes "collision" (c ++ "01110" ++ "10010" ++ a) 1
  sizes "mixed" (c ++ "10010" ++ "01101" ++ a) 2
  sizes "three" ("111010" ++ "011100" ++ a) 1
  guards 1 1 (List.range 3)
  guards 2 2 (List.range 25)
  guards 3 2 [0,14,54,93,124]
