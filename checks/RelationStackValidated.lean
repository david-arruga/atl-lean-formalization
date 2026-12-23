import checks.RelationStackBoth
import ATL.Encoding.RelationStackValidated

namespace ATL.Checks.RelationStackValidated
open Complexity Encoding Listed Listed.Relation Listed.Relation.StackSweep
open Forward VM

def trial (member back : Bool) :=
  let z := RelationStackMenus.fork member
  let T := validatedSuffix 1 back
  let t := validatedSteps z back
  t ≤ T.budget (pair.bits z).length &&
    RelationStackBoth.answerAt T.device (unpackData z) t (member && !back)

#guard trial false false
#guard trial true false
#guard trial false true
#guard trial true true

end ATL.Checks.RelationStackValidated
