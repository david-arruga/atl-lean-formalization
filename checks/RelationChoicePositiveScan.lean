import ATL.Encoding.RelationChoicePositiveScan

namespace ATL.Checks.RelationChoicePositiveScan
open Complexity ClaimGame Encoding Encoding.Listed.Relation.ChoiceGraph

def trial (h : Nat) : Bool :=
  let ids := (PositiveTags.ids 1 0 h).map Fin.val
  let stop := PositiveTags.stop 1 0 h
  let remaining := (List.finRange (vertexCount 1 0 h)).drop stop
  let W := 4*(h+1)
  ids == List.range' (SeedScan.stop 1 0 h) (3888*h*W) &&
    remaining.map Fin.val == List.range' stop (9*216*h*W) &&
    (ids ++ remaining.map Fin.val) ==
      ((List.finRange (vertexCount 1 0 h)).drop (SeedScan.stop 1 0 h)).map Fin.val

#guard trial 0
#guard trial 1
#guard trial 2
#guard PositiveTags.stop 1 0 0 == vertexCount 1 0 0
#guard PositiveTags.stop 1 0 1 == 67767

end ATL.Checks.RelationChoicePositiveScan
