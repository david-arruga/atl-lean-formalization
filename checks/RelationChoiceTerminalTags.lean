import ATL.Encoding.RelationChoiceTerminalTags

namespace ATL.Checks.RelationChoiceTerminalTags
open Complexity ClaimGame Encoding Encoding.Listed.Relation.ChoiceGraph

def sample : Machine 1 0 where
  start := 0
  answer _ := none
  transition q s := ⟨q,s,.stay⟩

/-- Encode the expected three rows independently of the vertex numbering. -/
def expected (p width tag baseId rightId : Nat) : Word :=
  let field := fun (x : Nat) => [true,false] ++ (List.range width).reverse.map x.testBit
  let pin := (List.range p).map (fun i => i == tag+1) ++ [true,false]
  pin ++ field baseId ++ pin ++ field (baseId+1) ++
    List.replicate p false ++ [true,false] ++ field rightId

def trial (h p width first arity : Nat) : Bool :=
  let board := sample.circle h []
  let ids := TerminalTags.ids 1 0 h false ++ TerminalTags.ids 1 0 h true
  ids.map Fin.val == List.range' first 6 &&
    TerminalTags.block sample board false == expected p width arity 3 (first+1) &&
    TerminalTags.block sample board true == expected p width (arity+1) 6 (first+4) &&
    TerminalTags.stop 1 0 h == first+6

#guard trial 0 5199 14 117 12
#guard trial 1 25947 17 5553 24

end ATL.Checks.RelationChoiceTerminalTags
