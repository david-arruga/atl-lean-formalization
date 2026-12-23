import checks.RelationStackModels
import ATL.Encoding.RelationStackSplit

namespace ATL.Checks.RelationStackSplit
open Encoding Listed Listed.Relation Listed.Relation.StackSweep
open Validation

def trial (left right : Bool) :=
  let z := RelationStackModel.broken left right
  RelationStackBoth.execute (splitStage ()) (splitData (Reader.stackImage z))
    (modelData z) (Split.cost z + 2)

#guard trial false false
#guard trial false true
#guard trial true false
#guard trial true true

end ATL.Checks.RelationStackSplit
