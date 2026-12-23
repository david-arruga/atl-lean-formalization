import ATL.Encoding.RelationChoiceChallengeScan

namespace ATL.Checks.RelationChoiceChallengeScan
open Complexity ClaimGame Encoding Encoding.Listed.Relation.ChoiceGraph

def sample : Machine 1 0 where
  start := 0
  answer _ := none
  transition q s := ⟨q,s,.stay⟩

def trial (h : Nat) (j : Fin (ChallengeRows.count h)) (x : Fin 216) : Bool :=
  let X := sideGraph sample (sample.circle h []) false
  let s := StateRows.challenge (n := 1) (a := 0) j x
  let base := PositiveTags.stop 1 0 h + 9*(216*j.val+x.val)
  let plan := StateRows.challengePlan (n := 1) (a := 0) x
  (List.finRange 3).all fun u =>
    let q := Questions.source s u
    let expected := (List.finRange 3).map fun v => base + 3*v.val + (u == v).toNat
    q.val == base + 3*u.val + 2 && (X.next q).map Fin.val == expected &&
      (List.finRange 3).map (fun v =>
        (Questions.address plan u.val v.val).eval 1 0 h j.val) == expected

#guard trial 1 ⟨0,by decide⟩ 0
#guard trial 1 ⟨7,by decide⟩ 215
#guard trial 2 ⟨11,by decide⟩ 1
#guard trial 2 ⟨12,by decide⟩ 214
#guard trial 2 ⟨23,by decide⟩ 215

end ATL.Checks.RelationChoiceChallengeScan
