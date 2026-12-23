import ATL.Encoding.RelationStackVM

namespace ATL.Checks.RelationStackVM
open Complexity Encoding Listed.Relation.StackSweep

/-- Raw postfix examples. Check observations on the actual one-tape
machine through the first halt, including empty and failed fetches. -/
def trial (w : Word) (steps : Nat) (b : Bool) : Bool :=
  let t := DoubleSweep.cost w.length (steps+1)
  (List.range t).all (fun n => (evaluator.observe w n).isNone) &&
    evaluator.observe w t == some b && (evaluator.run w t).head == 0

#guard trial [] 1 false
#guard trial [false] 2 false
#guard trial [true,false,true] 4 true
#guard trial [true,false,false] 4 false

end ATL.Checks.RelationStackVM
