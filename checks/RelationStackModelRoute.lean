import checks.RelationStackModel
import checks.RelationStackBoth
import ATL.Encoding.RelationStackModelRoute

namespace ATL.Checks.RelationStackModelRoute
open Encoding Listed Listed.Relation Listed.Relation.StackSweep
open Wire.Pull.Project

#guard (List.finRange 327).all fun i => modelCode.encode (modelCode.decode i) == i

def trial (member : Bool) :=
  let z := RelationStackMenus.fork member
  let x := Relation.source (lhs z)
  let y := Relation.source (rhs z)
  let m := z.mask.toList.reverse
  let v := modelInput (Model.source y) (Model.result x).reverse m
  RelationStackBoth.execute (routeModel () secondModel)
    (modelInput (Model.source x) (Model.source y) m) v (modelTicks x) &&
  RelationStackBoth.execute (routeModel () toUnpack) v (unpackData z) (modelTicks y)

#guard trial false
#guard trial true

end ATL.Checks.RelationStackModelRoute
