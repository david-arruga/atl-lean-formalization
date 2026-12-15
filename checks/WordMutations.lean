import ATL.Encoding.SweepSchedule

/-! A non-power-of-two state space and different menus at each state.
Compute expected field addresses from the manually specified row layout. -/
open ATL.Encoding

private def bits (s : String) : Word := s.toList.map (· == '1')

-- Header length 13. Rows have 2 label bits followed by unary menus.
-- The triples are (2,1,3), (1,1,1), (3,2,2). Player 2 varies fastest.
private def head := bits "1110110111010"
private def directory := [bits "10110101110",bits "01101010",bits "111110110110"]
private def field (v : Nat) := [v.testBit 1,v.testBit 0]
private def destinations := [[2,0,1,1,2,0],[1],[2,1,0,1,0,0,1,2,0,2,1,2]]
private def table := head ++ (List.range 3).flatMap fun i =>
  directory[i]! ++ destinations[i]!.flatMap field

-- (not atom 1) U_{0,2} (G_empty atom 0 or X_all atom 1)
private def formula := bits "101101" ++ bits "0010001" ++ bits "010" ++
  bits "1000000000" ++ bits "0111110001"
private def word := table ++ formula

private def agree (w : Word) : IO Bool := do
  let (fields,res) := FlatEval.compute w
  let expected := (decodeGame w).map WordEval.summary
  unless res == expected && fields ≤ w.length+1 && FlatEval.check w == modelCheck w do
    throw (IO.userError s!"different report on {w.length} bits")
  return res.isSome

def main : IO Unit := do
  let some x := decodeGame word | throw (IO.userError "bad fixture")
  let mut fields := 0
  let mut pos := head.length
  for s in List.finRange x.states.val do
    pos := pos + directory[s.val]!.length
    let row := x.rows s
    let mut m := 0
    for j in fullProfiles row.menus do
      let code := ProfileRank.accumulate row.menus j 0
      let offset := WordAddress.address x s j
      unless code == m && offset == pos && (row.next j).val == destinations[s.val]![m]! &&
          (readIndex x.states.val (word.drop offset)).map Prod.fst == some (row.next j) do
        throw (IO.userError s!"wrong address {pos}")
      let corrupt := word.take pos ++ [true,true] ++ word.drop (pos+2)
      if ← agree corrupt then throw (IO.userError "accepted unused index 3")
      fields := fields+1
      pos := pos+2
      m := m+1
  unless fields == 19 && pos == table.length do throw (IO.userError "wrong row boundary")
  let mut valid := 0
  for i in [:word.length] do
    if ← agree (word.take i) then throw (IO.userError "accepted strict prefix")
    if ← agree (word.set i (!word[i]!)) then valid := valid+1
  for b in [false,true] do
    if ← agree (word ++ [b]) then throw (IO.userError "accepted trailing bit")
  unless ← agree word do throw (IO.userError "rejected original")
  IO.println s!"bits={word.length}, fields={fields}, valid single-bit changes={valid}"
