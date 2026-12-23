import checks.RelationStackRound
import checks.RelationStreams
import ATL.Encoding.RelationStackBatch

namespace ATL.Checks.RelationStackBatch
open Encoding Listed Listed.Relation Listed.Relation.StackSweep
open Forward VM Group RelationCheck

/-- Compare every output bit with the mathematical proposals in
canonical order. Include multiplicities and a nonempty destination tail. -/
def trial (x : Bare.Game) (v : Nat) :=
  let mask := fun i : Fin x.players.val => v.testBit i.val
  let m := Group.mask mask
  let d := [true,false,true,false]
  let o := [true,true,false]
  let g := (Bare.attach x).game
  let payload := (List.finRange x.states.val).flatMap fun i => Rows.record (proposals g mask i)
  let s := rowBank m (Streams.menus x) (Numeral.unary (Numeral.tape x) ++ d) o
  let t := rowBank m [] d (payload.reverse ++ o)
  RelationStackRound.execute (batchStage ()) s t (gameSteps m x)

#guard (List.range 4).all (trial (RelationStreams.exampleGame 0 0))

end ATL.Checks.RelationStackBatch
