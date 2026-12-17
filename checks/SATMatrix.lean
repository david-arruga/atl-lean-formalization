import ATL.Complexity.SATUniformCommon

/-! Exercise the same matrix on both sides of the old one-slot ceiling. -/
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
    let m := (slots f).length
    let full := SATMatrixTape.clean tape
    let t ← run SATMatrixNext.machine.2 (-3) full 5000000 ans (some (-3)) full
    IO.println s!"slots={m} next={ans} ticks={t}"

private def binary (s : String) : IO Unit := do
  let w := bits s
  let some x := SATInput.parse w | throw (IO.userError "binary")
  let rs := survivors x.tree
  let flags := (SATLive.candidates x).map fun r => rs.contains r
  let out := SATPairLayout.outer (SATCanvas.board (SATReadRows.output x)
    (SATTypeBits.bits (SATRootSlot.result x flags)))
  unless x.sat do throw (IO.userError "reference answer")
  let t ← run SATUniformCommon.machine 0 (Machine.initialTape w) 5000000 true (some (-3))
    (SATPairLayout.image SATMatrixInput.wire (SATMatrixTape.board SATMatrixLayout.zero out))
  IO.println s!"binary slots={(slots x.tree).length} ticks={t}"

private def asymmetric (s : String) : IO Unit := do
  let some x := SATInput.parse (bits s) | throw (IO.userError "parse")
  let f := x.tree
  let [i,j] := List.finRange (slots f).length | throw (IO.userError "two slots required")
  let eval := fun p => SATCommonPairs.tested x p [p]
  let some p := (types f).find? (fun p => eval p i j != eval p j i)
    | throw (IO.userError "missing asymmetric singleton")
  let cells := baseOf x
  let base : SATCanvas.Base := fun l => if l < -3 then .blank else cells[(l+3).toNat]?.getD .blank
  let masks := SATChoices.masks (closure f).length
  let mask := (closure f).map (p.contains ·)
  let v := masks.map (· == mask)
  let d := List.replicate (masks.idxOf mask) false
  let a := SATCanvas.paint base (-2) (s.length+2) mask (SATSnapshot.bank v d)
  let b := SATCanvas.paint base (-2) (s.length+2) (List.replicate mask.length false)
    (SATTypeBits.bits v)
  let parent := SATCanvas.board base a
  let make := fun k : Nat =>
    let mark := SATQueryTape.base x (SATRegisterPins.target (some k)) k
    let child := SATCanvas.board (fun l => if l == (k : Int) then mark else base l) b
    cache (SATChildView.pairTape parent child)
  let data := #[make i.val,make j.val]
  let pin := fun k : Nat => fun l : Int => data[k]![(l+128).toNat]?.getD .blank
  for (u,z) in [(i,j),(j,i)] do
    let saved := SATMatrixTape.save (pin u.val) (pin z.val)
    let tape := SATMatrixTape.board saved (SATChildView.clean parent)
    let ans := eval p u z
    let t ← run SATMatrixPair.machine.2 (-3) tape 5000000 ans (some (-3)) tape
    IO.println s!"pair={u.val},{z.val} answer={ans} ticks={t}"

def main : IO Unit := do
  let c := "11010"
  let a := "0000"

  let n := "01110"
  asymmetric (c ++ n ++ n ++ a)
  for bad in ["",c ++ n,c ++ n ++ a ++ "0"] do
    let _ ← run SATUniformCommon.machine 0 (Machine.initialTape (bits bad))
      100000 false none (fun _ => .blank)
  IO.println "malformed=3"
  dispatch (c ++ n ++ a)
  dispatch (c ++ n ++ n ++ a)
  binary (c ++ n ++ a)
