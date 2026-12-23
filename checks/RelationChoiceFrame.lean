import ATL.Encoding.RelationChoiceFrame

namespace ATL.Checks.RelationChoiceFrame
open Complexity ClaimGame Encoding Encoding.Listed.Relation.ChoiceGraph

def sample : Machine 1 0 where
  start := 0
  answer _ := none
  transition q s := ⟨q,s,.stay⟩

def trial (h : Nat) (tail : Word) : Bool := Id.run do
  let true :: data := SecondTable.frame sample (sample.circle h []) ++ tail | return false
  let some (count,rest) := readHeader data | return false
  let some (start,last) := readIndex count rest | return false
  return count == vertexCount 1 0 h && start.val == 1 && last == tail

#guard trial 0 []
#guard trial 0 [true,false,true]
#guard trial 1 [false,true]

end ATL.Checks.RelationChoiceFrame
