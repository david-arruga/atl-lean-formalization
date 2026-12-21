import ATL.Encoding.RelationChoicePins

namespace ATL.Checks.RelationChoicePins
open Complexity ClaimGame Encoding Encoding.Listed.Relation.ChoiceGraph Pins RootSuccessors

def sample : Machine 2 0 where
  start := 0
  answer q := if q = 0 then some true else none
  transition q s := ⟨q,s,.stay⟩

def checkRoot (h : Nat) (i : Circular.Index h) (s : Fin 3) (q : Fin 2) :=
  let board := sample.circle h []
  let choice := rootChoice (a := 0) i s q
  let z := (moveId (a := 0) i s q).val
  let label := false :: (List.range (entryCount 2 0 h)).map (fun r => r == z)
  [false,true].all fun b =>
    let v := source .root choice b
    let d := nextId sample board .root choice b
    let X := sideGraph sample board false
    (X.labels v).toList == label && X.next v == [d] &&
      d.val == (rootAddress sample s q b).eval 2 0 h i.val &&
      d.val == 3*(destination sample i s q).val + b.toNat

#guard hot 1 0 == [false,true]
#guard hot 5 0 == [false,true,false,false,false,false]
#guard hot 5 4 == [false,false,false,false,false,true]
#guard checkRoot 0 ⟨0,by decide⟩ 0 0
#guard checkRoot 0 ⟨3,by decide⟩ 2 1
#guard checkRoot 1 ⟨5,by decide⟩ 1 0
#guard checkRoot 1 ⟨7,by decide⟩ 2 1

end ATL.Checks.RelationChoicePins
