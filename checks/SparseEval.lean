import ATL.Complexity.SparseWork

/-! Compare all state bits, not just the designated start. Test all
coalitions on mixed and forced menus, including shared successors. -/
open ATL.Complexity ATL.Encoding

private def unary (n : Nat) := List.replicate n true ++ [false]
private def word (n k : Nat) := (List.range n).reverse.map k.testBit
private def atom : Word := [false,false,false,false]
private def neg (w : Word) := word 3 1 ++ w
private def either (w v : Word) := word 3 2 ++ w ++ v

def main : IO Unit := do
  let mut count := 0
  let mut slots := 0
  let mut masks := 0
  let mut yes := 0
  for (q,menus) in [(1,[1]),(2,[2,2]),(3,[1,2,1,3]),(4,[1,1,1]),(5,[2,1,2])] do
    let d := indexWidth q
    let rows := (List.range q).flatMap fun s =>
      let sizes := if q == 3 && s == 1 then [2,1,2,1] else menus
      let targets := (List.range sizes.prod).map fun i =>
        if q == 2 then i%2 ^^^ (i/2) else (s+1+i/2)%q
      [s+1 == q] ++ sizes.flatMap unary ++ targets.flatMap (word d)
    let game := unary menus.length ++ unary 1 ++ unary q ++ word d 0 ++ rows
    for v in [:2^menus.length] do
      let m := (List.range menus.length).map v.testBit
      let op := fun (k : Nat) (w : Word) => word 3 k ++ m ++ w
      let reach := op 5 (neg atom ++ atom)
      let safe := op 4 (neg atom)
      let step := op 3 atom
      let empty := neg (either atom (neg atom))
      for f in [step,reach,safe,op 5 (empty ++ atom),op 4 empty,
          op 3 safe,op 4 reach,op 5 (step ++ safe),either (neg step) reach] do
        let some x := decodeGame (game ++ f) | throw (IO.userError "bad fixture")
        let got := SparseEval.eval x x.formula
        let ref := (RegionEval.eval x x.formula).bits
        unless got == ref && got[x.start.val] == x.check do
          throw (IO.userError s!"mismatch {q} {m} {f}")
        unless SparseWork.events x x.formula ≤
            14*x.game.transitionCount*x.formula.decode.nodeCount do throw (IO.userError "budget")
        count := count+1
        slots := slots+q
        yes := yes+(got.toList.filter id).length
      let some x := decodeGame (game ++ step) | throw (IO.userError "bad layout")
      let a := fun i : Fin x.players.val => v.testBit i.val
      let z := SparseArena.run a x.game
      let es := z.first ++ z.second
      unless es == (DenseEdges.edges x.game a).map (SparseEdges.forget x.game a) &&
          es.length == 2*x.game.transitionCount && z.limit ≤ es.length &&
          z.visits+q ≤ es.length && z.digits+q ≤ x.game.transitionCount do
        throw (IO.userError "arena mismatch")
      for s in List.finRange x.states.val do
        let ds := (x.rows s).menus
        let ranks := ProposalStream.run a (ActiveMenus.directory ds 0)
        let expected := (fullProfiles ds).map fun j =>
          ((List.finRange x.players.val).filter a).foldl
            (fun r i => r*(ds i).val+(j i).val) 0
        unless ranks.rows == expected && ranks.peak < entries ds do throw (IO.userError "rank")
      masks := masks+1
  IO.println s!"masks={masks} vectors={count} bits={slots} yes={yes}"
