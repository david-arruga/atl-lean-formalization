import ATL.Complexity.RegionCharge

/-! Exercise direct execution with dirty memory and check every
endpoint against the ordered reference, including both boundaries. -/
open ATL.Complexity ATL.Encoding

private def unary (n : Nat) := List.replicate n true ++ [false]
private def word (n k : Nat) := (List.range n).reverse.map k.testBit
private def atom : Word := [false,false,false,false]
private def neg (w : Word) := word 3 1 ++ w
private def either (w v : Word) := word 3 2 ++ w ++ v

private def dirty : IndexKernel.Input := ⟨fun i => 7+i,fun i => 3+i⟩

private def banks {q k p : Nat} (d : SharedTable.Table q p)
    (a : Fin k → Bool) (g : Fin q → Bool) (m : Nat) : IO Nat := do
  let z := SharedArena.emit d a g
  let t := EndpointWriter.run (EndpointDirectory.pack d) a g m dirty
  let edges := (z.first ++ z.second).toArray
  unless edges.size == 2*m && t.limit == z.limit do throw (IO.userError "limit")
  for i in [:edges.size] do
    unless EndpointSlice.atSlot t.mem (2*m-i) == edges[i]! do
      throw (IO.userError s!"slot {2*m-i}")
  for j in [0,2*m+1] do
    unless EndpointSlice.atSlot t.mem j == EndpointSlice.atSlot dirty j do
      throw (IO.userError "outside")
  return edges.size

def main : IO Unit := do
  -- Direct word-table input, without reconstructing a function-valued CGS.
  let forced : SharedTable.Dense 64 1 1 :=
    ⟨Vector.replicate 1 (Vector.replicate 64 ⟨1,by decide⟩),
     Vector.replicate 1 (Vector.replicate 1 true),Vector.replicate 1 #[0]⟩
  let only := DirectoryScan.compile forced
  unless only.active[0].isEmpty && DirectoryScan.decisions forced == 64 do
    throw (IO.userError "forced preparation")
  let mut cells := 0
  for full in [false,true] do
    let m := Vector.replicate 64 full
    let a : ATL.InputFormula 64 1 := .atom 0
    for b in [false,true] do
      cells := cells + (← banks only (SparseEval.read m) (fun _ => b) 1)
    for f in [ATL.InputFormula.next m a,.always m a,.until m (.neg a) a] do
      unless RegionRoot.exec dirty dirty.keys dirty.values forced (RegionRoot.code f) == some (Vector.replicate 1 true) do
        throw (IO.userError "forced row")
  let mut count := 0
  let mut slots := 0
  let mut masks := 0
  let mut yes := 0
  for (q,menus) in [(1,[1]),(2,[2,2]),(3,[1,2,1,3]),(4,[1,1,1]),(5,[2,1,2]),(32,[1])] do
    let d := indexWidth q
    let rows := (List.range q).flatMap fun s =>
      let sizes := if q == 3 && s == 1 then [2,1,2,1] else menus
      let targets := (List.range sizes.prod).map fun i =>
        if q == 32 then min (s+1) (q-1) else if q == 2 then i%2 ^^^ (i/2) else (s+1+i/2)%q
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
        let u := SharedTable.dense x
        let d := DirectoryScan.compile u
        let os := SharedSchedule.emit x.formula []
        let some got := RegionRoot.exec dirty dirty.keys dirty.values u os.toArray | throw (IO.userError "bad stack")
        let ref := (RegionEval.eval x x.formula).bits
        unless got == ref && got == SparseEval.eval x x.formula && got[x.start.val] == x.check do
          throw (IO.userError s!"mismatch {q} {m} {f}")
        unless os.length == x.formula.decode.nodeCount && DirectoryScan.decisions u == q*menus.length &&
            SharedCosts.blocks d os [] ≤ (66*x.game.transitionCount+6)*os.length do
          throw (IO.userError "budget")
        if q == 32 && f == reach && !(got.toList.all id) then throw (IO.userError "chain")
        count := count+1
        slots := slots+q
        yes := yes+(got.toList.filter id).length
      let some x := decodeGame (game ++ reach) | throw (IO.userError "bad arena")
      let a := fun i : Fin x.players.val => m[i.val]?.getD false
      let d := DirectoryScan.compile (SharedTable.dense x)
      for phase in [:4] do
        let guard := fun i : Fin x.states.val => phase == 0 || (phase > 1 && i.val%2 == phase-2)
        cells := cells + (← banks d a guard x.game.transitionCount)
        let z := SharedArena.emit d a guard
        let ref := SparseArena.run a (x.game.stopOutside guard)
        unless z.first == ref.first && z.second == ref.second && z.limit == ref.limit &&
            z.digits == ref.digits && z.visits == ref.visits do throw (IO.userError "guard")
      masks := masks+1
  IO.println s!"edgeChecks={cells} forced=6 masks={masks} vectors={count} bits={slots} yes={yes}"
