import ATL.Encoding.RelationChoiceIndex

namespace ATL.Checks.RelationChoiceIndex
open Complexity ClaimGame Encoding.Listed.Relation.ChoiceGraph

def checkIds (n a H : Nat) : Bool :=
  let ids := numberedVertices n a H
  (List.finRange (stateCount n a H * 3 + entryCount n a H * 3)).all fun i =>
    ids.encode (ids.decode i) == i

-- Empty challenge block at zero, then a nonempty challenge block.
#guard stateCount 1 0 0 * 3 + entryCount 1 0 0 * 3 == 15675
#guard stateCount 1 0 1 * 3 + entryCount 1 0 1 * 3 == 83319
#guard checkIds 1 0 0
#guard checkIds 1 0 1

-- The zero-control root has no tags. Numbering still makes sense
-- without a machine, even though no start control exists.
#guard checkIds 0 0 0

end ATL.Checks.RelationChoiceIndex
