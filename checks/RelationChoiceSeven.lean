import ATL.Encoding.RelationChoiceSeven

namespace ATL.Checks.RelationChoiceSeven
open Complexity ClaimGame Encoding Encoding.Listed.Relation.ChoiceGraph

def sample : Machine 1 0 where
  start := 0
  answer _ := some true
  transition q s := ⟨q,s,.stay⟩

/-- Independent bit fields for a control accepting all three symbols.
The tag number is three times the address plus the symbol number. -/
def expected (h p start width arity r x : Nat) : Word :=
  let u := 3*r + x
  let baseId := 3*(3 + 4*(h+1)*6*h + 6*r + (2*x+1))
  let unary := fun m => List.replicate m true ++ [false]
  let field := fun (y : Nat) => [true,false] ++ (List.range width).reverse.map y.testBit
  let tag := (List.range p).map (fun j => j == u+1)
  let answers := (List.range arity).flatMap fun j =>
    field (start+3*j+(if u == j then 1 else 0))
  tag ++ unary 1 ++ field baseId ++ tag ++ unary 1 ++ field (baseId+1) ++
    List.replicate p false ++ unary arity ++ answers

def trial (h p start width arity : Nat) (r : Circular.Index h) (x : Fin 3) : Bool :=
  let X := sideGraph sample (sample.circle h []) false
  let ids := Questions.triple (n := 1) (a := 0) (H := h) (RootSuccessors.moveId r x 0)
  let chunk := ids.flatMap (Rows.row X)
  chunk == expected h p start width arity r.val x.val &&
    (RootTags.ids 1 0 h).map Fin.val == List.range' start (arity*3) &&
    RootTags.stop 1 0 h == start + arity*3 &&
    (Pins.source (Terminal.state 1 0 h false) (Terminal.sole 1 0 h false) false).val ==
      RootTags.stop 1 0 h

#guard trial 0 5199 81 14 12 ⟨0,by decide⟩ 0
#guard trial 0 5199 81 14 12 ⟨3,by decide⟩ 2
#guard trial 1 25947 5481 17 24 ⟨4,by decide⟩ 1
#guard trial 1 25947 5481 17 24 ⟨7,by decide⟩ 2

end ATL.Checks.RelationChoiceSeven
