import ATL.Encoding.RelationChoiceChallengePins

namespace ATL.Checks.RelationChoiceChallengePins
open Complexity ClaimGame Encoding Encoding.Listed.Relation.ChoiceGraph

def sample : Machine 1 0 where
  start := 0
  answer _ := none
  transition q s := ⟨q,s,.stay⟩

/-- Left, center and right carry distinct values. Compute the wrap using
natural remainders, independently of Circular.left and Circular.right. -/
def trial (h : Nat) (j : Fin (ChallengeRows.count h)) : Bool :=
  let X := sideGraph sample (sample.circle h []) false
  let W := 4*(h+1)
  let t := ChallengeRows.time j
  let i := ChallengeRows.address j
  let y := (cells 1 0).decode
  let v : Triple 1 0 := (y 1,y 3,y 5)
  let s := StateRows.challenge (n := 1) (a := 0) j ((triples 1 0).encode v)
  (List.finRange 3).all fun u =>
    let z := [Circular.left i,i,Circular.right i][u.val]!
    let a := W*(j.val/W) + ((j.val%W + W + u.val - 1)%W)
    let x := ([1,3,5] : List (Fin 6))[u.val]!
    let cell := (cells 1 0).decode x
    PairRotate.pair t z == a && [false,true].all fun b =>
      let id := 3*(3+6*a+x.val)+b.toNat
      (X.next (Pins.source s (branches.decode u) b)).map Fin.val == [id] &&
        (ChallengeTags.destination cell b).eval 1 0 h a == id &&
        (ChallengeTags.baseId t z cell b).val == id

#guard (List.finRange (ChallengeRows.count 1)).all (trial 1)
#guard (List.finRange (ChallengeRows.count 2)).all (trial 2)
#guard (List.finRange (ChallengeRows.count 3)).all (trial 3)

end ATL.Checks.RelationChoiceChallengePins
