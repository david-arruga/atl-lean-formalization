import ATL.Encoding.RelationStackPoint

namespace ATL.Checks.RelationStackPoint
open Encoding Listed.Relation Listed.Relation.StackSweep
open Listed.Forward

/-- Step the stage until its first exit. Compare all fifteen lanes,
including those that must have been cleared. -/
def trial (r i j : Nat) (o : Word) : Bool := Id.run do
  let mut pc := pointStage.start
  let mut s := pointData r i j o
  let last := VM.Framed.time r i j + 2
  for n in [:last] do
    if (pointStage.answer pc).isSome then return false
    let (p,a) := pointStage.rule pc (column s 0)
    s := StackSweep.apply a s
    match p with
    | .inl q => pc := q
    | .inr q =>
      let v := (false :: putHeader (i*r+j) []).reverse ++ o
      return n+1 == last && q == loaded.start &&
        (List.finRange 15).all fun k => s k == initialData loaded v k
  return false

#guard trial 0 0 0 []
#guard trial 1 0 0 [true]
#guard trial 3 2 2 [true,false,true,false]
#guard trial 2 4 0 [false,false,true]

end ATL.Checks.RelationStackPoint
