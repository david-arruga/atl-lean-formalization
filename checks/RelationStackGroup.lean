import checks.RelationStackRound
import ATL.Encoding.RelationStackGroup
import ATL.Encoding.RelationGroupWitness

namespace ATL.Checks.RelationStackGroup
open Encoding Listed Listed.Relation Listed.Relation.StackSweep
open Forward VM Group MenuControl

/-- Distinct live suffixes catch lost or exchanged tapes. The
expected groups are supplied independently of the stage trace. -/
def trial (m : Word) (expected : List (List Nat)) :=
  let r := Witness.row
  let l := [false,true,true,false]
  let d := [true,false,true]
  let o := [false,true]
  let s := rowBank m (input r.menus ++ l) (destinations (lines r) ++ d) o
  let t := rowBank m l d ((Gather.encoded expected).reverse ++ o)
  RelationStackRound.execute (rowStage ()) s t (rowSteps m r)

#guard trial [true,false,true] [[0,2],[1,3],[4,6],[5,7]]
#guard trial [false,false,false] [List.range 8]
#guard trial [true,true,true] ((List.range 8).map (fun i => [i]))

end ATL.Checks.RelationStackGroup
