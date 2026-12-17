import ATL.Complexity.SATMatching

/-! Boundary cases for supplied signatures and repeated voting slots. -/
open ATL ATL.Encoding ATL.Complexity ATL.TypeElimination ATL.TypeElimination.Voting

private def checkWord (x : FormulaInput) (q m : Nat) (answer : Bool) : IO Unit := do
  let w := encodeFormula x
  let f := x.tree
  let rows := types f
  let calls := SATMatching.cost f rows.length rows
  unless (SATInput.parse w).isSome && suppliedSAT w == answer &&
      (SATInput.occurrences f).length == q && (slots f).length == m &&
      calls ≤ 2^(7*w.length) do throw (IO.userError "bad signature, answer or count")
  IO.println s!"bits={w.length} occurrences={q} slots={m} rows={rows.length} tests={calls}"

def main : IO Unit := do
  let a : InputFormula 1 1 := .atom 0
  let x := InputFormula.next #v[false] a
  unless x.namedPlayers.isEmpty do throw (IO.userError "expected empty support")
  checkWord ⟨3,8,.atom 7⟩ 0 0 true
  checkWord ⟨1,1,.neg (.disj a (.neg a))⟩ 0 0 false
  checkWord ⟨1,1,x⟩ 1 1 true
  checkWord ⟨1,1,.disj x x⟩ 2 1 true
  checkWord ⟨1,1,.neg (.always #v[true] a)⟩ 1 1 true
  checkWord ⟨1,1,.until #v[false] a a⟩ 1 1 true
  let atom := encodeFormula ⟨1,1,a⟩
  let zero := encodeFormula ⟨0,1,.atom 0⟩
  unless (decodeFormula zero).isSome do throw (IO.userError "unexpected syntax failure")
  let badIndex := putHeader 1 (putHeader 3 [false,false,false,true,true])
  for w in [[], [true], putHeader 1 (putHeader 0 []), atom.dropLast,
            atom ++ [false], badIndex, zero] do
    unless (SATInput.parse w).isNone && !suppliedSAT w do
      throw (IO.userError "invalid instance admitted")
  IO.println "rejected=7"
