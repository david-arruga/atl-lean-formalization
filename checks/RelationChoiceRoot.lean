import ATL.Encoding.RelationChoiceBoot

namespace ATL.Checks.RelationChoiceRoot
open Complexity ClaimGame Encoding Encoding.Listed.Relation.ChoiceGraph

def sample : Machine 1 0 where
  start := 0
  answer _ := some false
  transition q s := ⟨q,s,.stay⟩

def expected (p q d e : Nat) : Word :=
  let zeros := List.replicate p false
  let unary := fun m => List.replicate m true ++ [false]
  let field := fun (x : Nat) => [true,false] ++ (List.range d).reverse.map x.testBit
  let group := fun v => (List.range e).flatMap fun i => field (q+3*i+v)
  zeros ++ unary (e+1) ++ field 2 ++ group 2 ++
    zeros ++ unary e ++ group 2 ++ zeros ++ unary e ++ group 0

def trial (h p q d e : Nat) : Bool :=
  let X := sideGraph sample (sample.circle h []) false
  let rows := (List.finRange 3).flatMap fun j =>
    Rows.row X ((numberedVertices 1 0 h).encode (Root.point 1 0 h j))
  rows == expected p q d e && rows == Root.block 1 0 h

#guard trial 0 5199 81 14 12
#guard trial 1 25947 5481 17 24
#guard (Root.block 1 0 0).length == 16229
#guard (Root.block 1 0 1).length == 79304

end ATL.Checks.RelationChoiceRoot
