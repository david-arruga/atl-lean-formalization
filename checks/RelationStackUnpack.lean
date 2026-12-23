import checks.RelationStackBoth
import ATL.Encoding.RelationStackUnpack

namespace ATL.Checks.RelationStackUnpack
open Encoding Listed Listed.Relation Listed.Relation.StackSweep

def trial (member : Bool) :=
  let z := RelationStackMenus.fork member
  RelationStackBoth.execute (unpackStage ()) (unpackData z) (seedData z) (unpackSteps z)

#guard trial false
#guard trial true
#guard (List.finRange 108).all fun i => unpackCode.encode (unpackCode.decode i) == i
#guard (List.finRange unpackStageCode.1).all fun i =>
  unpackStageCode.2.encode (unpackStageCode.2.decode i) == i

end ATL.Checks.RelationStackUnpack
