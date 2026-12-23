import ATL.Encoding.RelationChoiceChallengeTags

namespace ATL.Checks.RelationChoiceChallengeTags
open Complexity ClaimGame Encoding Encoding.Listed.Relation.ChoiceGraph

def trial (h : Nat) : Bool :=
  let ids := (ChallengeTags.allIds 1 0 h).map Fin.val
  let stop := vertexCount 1 0 h
  let count := 9*216*h*(4*(h+1))
  ids == List.range' (stop-count) count &&
    ids == ((List.finRange stop).drop (PositiveTags.stop 1 0 h)).map Fin.val

#guard trial 0
#guard trial 1
#guard trial 2
#guard (ChallengeTags.group (H := 1) (n := 1) (a := 0) ⟨0,by decide⟩ 0).map Fin.val ==
  List.range' 67767 9
#guard (ChallengeTags.group (H := 1) (n := 1) (a := 0) ⟨7,by decide⟩ 215).map Fin.val ==
  List.range' (vertexCount 1 0 1 - 9) 9

end ATL.Checks.RelationChoiceChallengeTags
