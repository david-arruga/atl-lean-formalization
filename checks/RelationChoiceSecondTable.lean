import ATL.Encoding.RelationChoiceSecondTable

namespace ATL.Checks.RelationChoiceSecondTable
open Complexity ClaimGame Encoding Encoding.Listed.Relation.ChoiceGraph

def sample : Machine 1 0 where
  start := 0
  answer _ := some true
  transition q s := ⟨q,s,.stay⟩

def trial (h : Nat) (w : Word) (xs : List (Fin (vertexCount 1 0 h))) : Bool :=
  let B := sample.circle h w
  let X := sideGraph sample B false
  let Y := sideGraph sample B true
  let V := vertexCount 1 0 h
  X.start.val == 0 && Y.start.val == 1 &&
    putIndex X.start [] != putIndex Y.start [] &&
    SecondTable.frame sample B == (List.replicate (V+1) true ++ [false] ++ putIndex Y.start []) &&
    xs.all fun i => Rows.row X i == Rows.row Y i

#guard trial 0 [] [0,1,2,6,7,9,81,123,15674]
#guard trial 1 [true] [0,1,2,7,5559,36663,67767,83318]

end ATL.Checks.RelationChoiceSecondTable
