import checks.RelationPhysical
import checks.RelationGrouping
import ATL.Encoding.RelationGatherTime

namespace ATL.Checks.RelationGather
open Encoding Encoding.Listed Forward Relation VM Group Gather RelationCheck
open RelationPhysical (matchesTape)

def check (m : Word) (rs : List Line) (expected : List (List Nat)) :=
  let d := [true,false,true,false,false]
  let o := [false,true,true]
  let n := Gather.time m rs
  let a := Gather.start m rs d o
  let v := push (encoded expected) o
  let t := Local.after Gather.prog (2*n-1) (Local.install a)
  let u := Local.pulse Gather.prog t
  n ≤ Gather.budget (weight rs) &&
    Local.execute Gather.prog n a == finish m d v &&
    !Local.stopped Gather.prog t.phase && Local.stopped Gather.prog u.phase &&
    matchesTape d u.tapes.dst && matchesTape m u.tapes.menu && matchesTape v u.tapes.out

def trial (x : Bare.Game) (v : Nat) :=
  let m := fun i : Fin x.players.val => v.testBit i.val
  (List.finRange x.states.val).all fun s =>
    check (Group.mask m) (lines (x.rows s))
      ((proposals (Bare.attach x).game m s).map (List.map Fin.val))

/-- info: true -/
#guard_msgs in
#eval (List.range 8).all (trial Witness.game) &&
  (List.range 4).all (trial (RelationStreams.exampleGame 2 3))

/-- info: true -/
#guard_msgs in
#eval check [] [] [] && check [] [([],1)] [[1]] &&
      check [true,false] [([0,0],4),([1,0],2),([0,5],4),([1,2],0)] [[4,4],[2,0]] &&
      check [false,true] [([0,0],0),([0,1],3),([2,0],5),([3,1],3)] [[0,5],[3,3]]

end ATL.Checks.RelationGather
