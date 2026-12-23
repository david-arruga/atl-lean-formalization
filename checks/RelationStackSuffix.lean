import ATL.Encoding.RelationStackSuffix

namespace ATL.Checks.RelationStackSuffix
open Complexity Encoding.Listed.Relation.StackSweep

def roundTrip {Q : Type} (pc : FiniteCode Q) : Bool :=
  (List.finRange pc.1).all fun i => pc.2.encode (pc.2.decode i) == i

#guard (indexCode false).1 == 207
#guard (indexCode true).1 == 281
#guard roundTrip (indexCode false)
#guard roundTrip (indexCode true)
#guard roundTrip ⟨23,iterCode⟩

end ATL.Checks.RelationStackSuffix
