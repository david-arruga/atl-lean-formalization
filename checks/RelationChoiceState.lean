import ATL.Encoding.RelationChoiceOrder

namespace ATL.Checks.RelationChoiceState
open Complexity ClaimGame Encoding Encoding.Listed.Relation.ChoiceGraph StateRows

def checkPlan {n a H : Nat} (p : Plan) (s : Node n a H) (j : Nat) :=
  (idAt s 2).val == p.question.eval n a H j &&
  (List.finRange 3).all fun i =>
    (List.finRange (menu s)).all fun u =>
      (sendTo s (owner s == 1) i u).val == (pick p (owner s == 1) i u.val).eval n a H j

def test (n a h : Nat) :=
  ((indices n a h).map Fin.val ==
    List.range' 9 (tagStart n a h-9)) &&
  ((List.finRange (PairTraversal.count h)).all fun q =>
    (List.finRange (cellCount n a)).all fun x =>
      checkPlan (claimPlan (n := n) (a := a) x) (claim q x) q.val) &&
  ((List.finRange (ChallengeRows.count h)).all fun q =>
    (List.finRange (tripleCount n a)).all fun x =>
      checkPlan (challengePlan (n := n) (a := a) x) (challenge q x) q.val)

#guard test 1 0 0
#guard test 1 0 1
#guard test 0 1 1

end ATL.Checks.RelationChoiceState
