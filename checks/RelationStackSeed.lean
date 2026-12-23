import checks.RelationStackBoth
import ATL.Encoding.RelationStackSeed

namespace ATL.Checks.RelationStackSeed
open Complexity Encoding Listed Listed.Relation Listed.Relation.StackSweep
open Forward VM

def trial (member back : Bool) :=
  let z := RelationStackMenus.fork member
  let T := seedSuffix 1 back
  let t := seedSteps z + (binarySteps z+(groupingSteps z+indexSteps z back))
  t ≤ T.budget (pair.bits z).length &&
    RelationStackBoth.answerAt T.device (seedData z) t (member && !back)

#guard (List.finRange 110).all fun i => labelCode.encode (labelCode.decode i) == i
#guard (List.finRange 127).all fun i => seedCode.encode (seedCode.decode i) == i
#guard trial false false
#guard trial true false
#guard trial false true
#guard trial true true

end ATL.Checks.RelationStackSeed
