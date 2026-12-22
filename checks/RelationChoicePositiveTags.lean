import ATL.Encoding.RelationChoicePositiveTags

namespace ATL.Checks.RelationChoicePositiveTags
open Complexity ClaimGame Encoding Encoding.Listed.Relation.ChoiceGraph

def sample : Machine 1 0 where
  start := 0
  answer _ := none
  transition q s := ⟨q,s,.stay⟩

/-- The stationary machine leaves the center cell unchanged. -/
def trial (h : Nat) (j : Fin (ChallengeRows.count h)) : Bool :=
  let q := PositiveTags.pair j
  let X := sideGraph sample (sample.circle h []) false
  let width := 4*(h+1)
  q.val == width+j.val && (ClaimRows.time q).val == j.val/width+1 &&
    (ClaimRows.address q).val == j.val%width &&
    ([0,17,215] : List (Fin 216)).all fun u =>
      let v := (triples 1 0).decode u
      (List.finRange 6).all fun x =>
        let s := StateRows.claim (n := 1) (a := 0) q x
        let hit := (cells 1 0).decode x == v.2.1
        let baseId := if hit then 3*(3+(h+1)*width*6+216*j.val+u.val) else 6
        [false,true].all fun b =>
          (X.next (Pins.source s v b)).map Fin.val == [baseId + b.toNat] &&
          (PositiveTags.destination sample x u b).eval 1 0 h j.val == baseId+b.toNat

#guard PositiveTags.ids 1 0 0 == []
#guard (PositiveTags.ids 1 0 1).map Fin.val == List.range' 36663 31104
#guard trial 1 ⟨0,by decide⟩
#guard trial 1 ⟨7,by decide⟩
#guard trial 2 ⟨12,by decide⟩
#guard trial 2 ⟨23,by decide⟩

end ATL.Checks.RelationChoicePositiveTags
