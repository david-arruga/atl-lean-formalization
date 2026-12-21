import ATL.Encoding.RelationChoiceCut

namespace ATL.Checks.RelationChoiceCut
open Complexity ClaimGame Encoding Encoding.Listed.Relation.ChoiceGraph

def sample : Machine 1 0 where
  start := 0
  answer _ := some false
  transition q s := ⟨q,s,.stay⟩

/-- Hand assembly for a rejecting control. Every pin goes
to the corresponding Lose base. Only one reply per menu goes right. -/
def expected (p start width arity : Nat) : Word :=
  let zeros := List.replicate p false
  let unary := fun m => List.replicate m true ++ [false]
  let field := fun (x : Nat) => [true,false] ++ (List.range width).reverse.map x.testBit
  (List.range 3).flatMap fun i =>
    let tag := (List.range p).map (fun r => r == i+1)
    let answers := (List.range arity).flatMap fun j =>
      field (start+3*j+(if i == j then 1 else 0))
    tag ++ unary 1 ++ field 6 ++ tag ++ unary 1 ++ field 7 ++
      zeros ++ unary arity ++ answers

def trial (h p start width arity : Nat) : Bool :=
  let X := sideGraph sample (sample.circle h []) false
  let ids := Questions.indices 1 0 h
  ids.map Fin.val == List.range' start 9 &&
    Questions.cut 1 0 h == start + 9 &&
    ids.flatMap (Rows.row X) == expected p start width arity

#guard trial 0 5199 81 14 12
#guard trial 1 25947 5481 17 24
#guard Questions.cut 0 0 0 == StateRows.tagStart 0 0 0
#guard Questions.cut 2 1 1 == StateRows.tagStart 2 1 1 + 24

end ATL.Checks.RelationChoiceCut
