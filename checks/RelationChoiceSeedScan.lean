import ATL.Encoding.RelationChoiceSeedScan

namespace ATL.Checks.RelationChoiceSeedScan
open Complexity ClaimGame Encoding Encoding.Listed.Relation.ChoiceGraph

/-- Six cells, 216 choices per cell, three rows per choice. -/
def trial (h start width : Nat) : Bool :=
  let ids := (SeedScan.ids 1 0 h).map Fin.val
  let stop := start + width*3888
  ids == List.range' start (width*3888) &&
    SeedScan.stop 1 0 h == stop &&
    (List.finRange (Circular.width h)).all fun i =>
      let q := SeedScan.pair (H := h) i
      ClaimRows.time q == 0 && ClaimRows.address q == i &&
        ids[3888*i.val]? == some (start+3888*i.val) &&
        ids[3888*i.val+3887]? == some (start+3888*i.val+3887)

#guard trial 0 123 4
#guard trial 1 5559 8
#guard SeedScan.stop 1 0 0 == vertexCount 1 0 0
#guard ((SeedTags.indices 1 0 (H := 1) ⟨8,by decide⟩).head?.map Fin.val) ==
  some (SeedScan.stop 1 0 1)

end ATL.Checks.RelationChoiceSeedScan
