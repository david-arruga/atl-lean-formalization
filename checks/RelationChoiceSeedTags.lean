import ATL.Encoding.RelationChoiceSeedTags

namespace ATL.Checks.RelationChoiceSeedTags
open Complexity ClaimGame Encoding Encoding.Listed.Relation.ChoiceGraph

def sample : Machine 1 0 where
  start := 0
  answer _ := none
  transition q s := ⟨q,s,.stay⟩

def trial (h : Nat) (q : Fin (PairTraversal.count h)) (w : Word) : Bool :=
  let board := sample.circle h w
  let seed := (cells 1 0).encode (board.seed (ClaimRows.address q))
  let X := sideGraph sample board false
  ClaimRows.time q == 0 &&
    (List.finRange 6).all fun x =>
      let s := StateRows.claim (n := 1) (a := 0) q x
      let baseId := if x == seed then 3 else 6
      SeedTags.loss board q x == (x != seed) &&
        ([0,215] : List (Fin 216)).all fun u =>
          let i := (choices s).decode u
          [false,true].all fun b =>
            (X.next (Pins.source s i b)).map Fin.val == [baseId + b.toNat]

#guard trial 0 ⟨0,by decide⟩ []
#guard trial 0 ⟨3,by decide⟩ []
#guard trial 1 ⟨1,by decide⟩ [true,false]
#guard trial 1 ⟨7,by decide⟩ [false]

end ATL.Checks.RelationChoiceSeedTags
