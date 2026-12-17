import ATL.Complexity.SATAdapterDecision

/-! Compare physical guards and the closed next test with their semantic answers. -/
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

private def dispatch (s : String) (answers : List Bool) : IO Unit := do
  let some x := SATInput.parse (bits s) | throw (IO.userError "dispatch")
  let f := x.tree
  let rs := types f
  let cells := baseOf x
  let base : SATCanvas.Base := fun i => if i < -3 then .blank else cells[(i+3).toNat]?.getD .blank
  let masks := SATChoices.masks (closure f).length
  for ans in answers do
    let some p := rs.find? (fun p => survivesNext f p [p] == ans)
      | throw (IO.userError "missing singleton")
    let mask := (closure f).map (p.contains ·)
    let v := masks.map (· == mask)
    let d := List.replicate (masks.idxOf mask) false
    let data := cache (SATChildView.clean (SATCanvas.board base
      (SATCanvas.paint base (-2) (s.length+2) mask (SATSnapshot.bank v d))))
    let tape := fun i : Int => data[(i+128).toNat]?.getD .blank
    let m := (slots f).length
    let full := SATMatrixTape.clean tape
    let t ← run SATAdapterNext.machine (-3) full 5000000 ans (some (-3)) full
    IO.println s!"slots={m} next={ans} ticks={t}"

private def binary (s : String) : IO Unit := do
  let w := bits s
  let some x := SATInput.parse w | throw (IO.userError "binary")
  let rs := survivors x.tree
  let flags := (SATLive.candidates x).map fun r => rs.contains r
  let out := SATPairLayout.outer (SATCanvas.board (SATReadRows.output x)
    (SATTypeBits.bits (SATRootSlot.result x flags)))
  unless x.sat do throw (IO.userError "reference answer")
  let t ← run SATAdapterDecision.machine 0 (Machine.initialTape w) 5000000 true (some (-3))
    (SATPairLayout.image SATMatrixInput.wire (SATMatrixTape.board SATMatrixLayout.zero out))
  IO.println s!"binary slots={(slots x.tree).length} ticks={t}"

private def exercise (label s : String) (expected : Nat) : IO Unit := do
  let some x := SATInput.parse (bits s) | throw (IO.userError label)
  let b := s.length
  let cells := baseOf x
  let base : SATCanvas.Base := fun i => if i < -3 then .blank else cells[(i+3).toNat]?.getD .blank
  let es := (SATReadRows.recover base b).filter fun e => SATRankOrder.isNext (SATVirtual.key x e)
  let owners := (slots x.tree).map (fun q => q.1)
  unless es.length == expected && owners.length == expected do throw (IO.userError "slot count")
  let ink := fun bit => SATCanvas.paint base (-2) (b+2)
    (List.replicate (closure x.tree).length bit) (SATSnapshot.bank [true,false,true] [bit,!bit])
  let parent := SATCanvas.board base (ink false)
  let pair := fun child => SATChildView.pairTape parent (SATCanvas.board child (ink true))
  let raw := cache (pair base)
  let clean := fun i : Int => raw[(i+128).toNat]?.getD .blank
  let m := owners.length
  let mut total := 0
  for k in [0,1,3,7,9,16,24] do
    let tape := SATAdapterTape.board (SATAdapterGuard.profile x k) clean
    let votes := SATProfileGuard.votes x.players m (SATProfileStrip.code (m+m) x.players k)
    for (e,j) in es.zipIdx do
      let some team := owners[j]? | throw (IO.userError "owner")
      for sign in [true,false] do
        let ans := if sign then decide (SATVoteGuard.positive team votes j)
          else decide (SATVoteGuard.negative team votes j)
        total := total + (← run (SATAdapterGuard.machine sign).2 e.addr tape 500000 ans
          (some e.addr) tape)
  IO.println s!"{label} guards=28 ticks={total}"

def main : IO Unit := do
  let c := "11010"
  let a := "0000"
  let n := "01110"
  for bad in ["",c ++ n,c ++ n ++ a ++ "0"] do
    let _ ← run SATAdapterDecision.machine 0 (Machine.initialTape (bits bad))
      100000 false none (fun _ => .blank)
  IO.println "malformed=3"
  binary (c ++ a)
  exercise "generated and explicit" (c ++ "10010" ++ "01101" ++ a) 2
  exercise "empty and grand" (c ++ "01100" ++ "01111" ++ a) 2
  dispatch (c ++ n ++ a) [true,false]
  dispatch (c ++ n ++ "01101" ++ a) [false]
