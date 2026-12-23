import ATL.Encoding.RelationChoicePositiveWriter

namespace ATL.Checks.RelationChoicePositiveWriter
open Complexity ClaimGame Encoding Encoding.Listed.Relation.ChoiceGraph

def sample : Machine 1 0 where
  start := 0
  answer _ := none
  transition q s := ⟨q,s,.stay⟩

/-- Independent offsets for a six-cell alphabet. In particular the valid
destination uses j while the pin source and reply use W+j. -/
def trial (h : Nat) (j : Fin (ChallengeRows.count h)) (u : Fin 216) : Bool :=
  let X := sideGraph sample (sample.circle h []) false
  let W := 4*(h+1)
  let C := (h+1)*W*6
  let S := 3+C+h*W*216
  let T := 3*W+2+C*216+h*W*216*3
  let v := (triples 1 0).decode u
  let xs := List.finRange 6
  let hit := fun x => (cells 1 0).decode x == v.2.1
  (xs.filter hit).length == 1 && (xs.all fun x =>
    let s := StateRows.claim (n := 1) (a := 0) (PositiveTags.pair j) x
    let p := PositiveTags.band (n := 1) (a := 0) x u
    let plan := PositiveTags.plan (n := 1) (a := 0) x
    let first := 3*W+2+216*(6*(W+j.val)+x.val)
    let target := if hit x then 3*(3+C+216*j.val+u.val) else 6
    PositiveTags.valid sample x u == hit x &&
    p.groups.eval h == h*W &&
    p.left.eval h + p.size * p.groups.eval h + p.right.eval h == T &&
    p.left.eval h + p.size*j.val + p.inside == first+u.val &&
    plan.question.eval 1 0 h j.val == 11+3*(6*(W+j.val)+x.val) &&
    ([false,true].all fun b =>
      (Pins.source s v b).val == 3*(S+first+u.val)+b.toNat &&
      (X.next (Pins.source s v b)).map Fin.val == [target+b.toNat] &&
      (PositiveTags.destination sample x u b).eval 1 0 h j.val == target+b.toNat) &&
    ([0,u,215].all fun r =>
      let id := 3*(S+first+r.val)+(u == r).toNat
      (Questions.reply s u r).val == id &&
      (Questions.address plan u.val r.val).eval 1 0 h j.val == id))

#guard PositiveTags.ids 1 0 0 == []
#guard (PositiveTags.band (n := 1) (a := 0) 0 0).groups.eval 0 == 0
#guard trial 1 ⟨0,by decide⟩ 0
#guard trial 1 ⟨7,by decide⟩ 215
#guard trial 2 ⟨11,by decide⟩ 17
#guard trial 2 ⟨12,by decide⟩ 18
#guard trial 2 ⟨23,by decide⟩ 215

end ATL.Checks.RelationChoicePositiveWriter
