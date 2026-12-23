import checks.RelationStackModelRoute
import ATL.Encoding.RelationStackModels

namespace ATL.Checks.RelationStackModels
open Encoding Listed Listed.Relation Listed.Relation.StackSweep
open RelationStackModel RelationStackBoth

def refuses {Q : Type} (a : Stage Q Unit PairLane) (s : Data PairLane) (limit : Nat) :
    Bool := Id.run do
  let mut pc := a.start
  let mut data := snapshot s
  for _ in [:limit+1] do
    if let some bit := a.answer pc then return !bit
    let x := readBank data
    let (p,b) := a.rule pc (column x 0)
    data := snapshot (StackSweep.apply b x)
    match p with
    | .inl q => pc := q
    | .inr _ => return false
  return false

def trial (left right : Bool) :=
  let z := broken left right
  let a := checkModels ()
  let d := modelSteps z
  d ≤ modelBudget 1 (pair.bits z).length &&
    if left || right then refuses a (modelData z) d
    else execute a (modelData z) (unpackData z) d

#guard trial false false
#guard trial false true
#guard trial true false
#guard trial true true

end ATL.Checks.RelationStackModels
