import ATL.Complexity.SATVoteBound

/-! Compare every individual profile on singleton child lists, then
read the compiled bank with deliberately changed earlier results. -/
open ATL ATL.Encoding ATL.Complexity ATL.TypeElimination ATL.TypeElimination.Voting
open SATIntervals SATVoteSlots SATVoteDigits SATVoteSearch

private def bits (s : String) : Word := s.toList.map (· == '1')

private def fixture (s : String) (m : Nat) : IO Unit := do
  let some x := SATInput.parse (bits s) | throw (IO.userError s)
  let f := x.tree
  let xs := closure f
  let ss := extract (xs.map payload)
  unless ss.length == m do throw (IO.userError "slot count")
  let k := (slots f).length+(slots f).length+1
  let q := k^x.players
  let ids := ((SATChoices.masks (indexWidth q)).map IndexOrder.value).filter (· < q)
  unless ids == List.range q do throw (IO.userError "counter order")
  let ws := SATChoices.masks xs.length
  let rs := ws.map (SATChoices.pick xs)
  let sample := rs.take 16 ++ rs.reverse.take 16
  let mut yes := 0
  let mut no := 0
  for i in List.finRange (k^x.players) do
    let j := MoveTable.profileOfIndex (k := k) (by unfold k; omega) i
    let ds := digits k x.players i.val
    unless ds == values j do throw (IO.userError "digit order")
    for p in sample do
      unless !child x.players ss (p.map payload) [] ds do throw (IO.userError "empty")
      for r in sample do
        let actual := child x.players ss (p.map payload) [r.map payload] ds
        unless actual == (selectChild f p [r] j).isSome do throw (IO.userError "child")
        if actual then yes := yes+1 else no := no+1
  let cells := (Array.range (s.length+6)).map fun j : Nat => SATReadRows.output x ((j : Int)-3)
  let base : SATCanvas.Base := fun i => cells[(i+3).toNat]?.getD .blank
  let v := (List.range ws.length).map fun i => i % 3 != 1
  let live := SATChoices.pick rs v
  let mut count := 0
  for j in [:ws.length] do
    if v[j]! then
      let u := (v.take j).map (!·)
      let t := SATCanvas.board base (SATCanvas.paint base (-2) (s.length+2) ws[j]! (SATSnapshot.bank v u))
      let a := SATVoteBound.counted t s.length
      let expected := survivesNext f rs[j]! live
      unless a.1 == expected && SATVoteTape.evaluate t s.length == expected &&
          a.2 == v.length+q*(1+3*x.players+live.length*(1+m)) do
        throw (IO.userError s!"bank {s} at {j}")
      count := count+1
  IO.println s!"players={x.players} slots={m} profiles={q} yes={yes} no={no} parents={count}"

def main : IO Unit := do
  let a := "0000"
  fixture ("1010" ++ a) 0
  for c in ["00","01","10","11"] do
    fixture ("11010" ++ "011" ++ c ++ a) 1
  fixture ("11010" ++ "01110" ++ "01101" ++ a) 2
  fixture ("1010" ++ "1001" ++ a) 1
  fixture ("1010" ++ "1010" ++ a ++ a) 1
