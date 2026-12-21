import checks.RelationGrouping
import ATL.Encoding.RelationGroupClock

namespace ATL.Checks.RelationRows
open Encoding Encoding.Listed Forward Relation VM Group RelationCheck
open RelationPhysical (matchesTape)

def check (x : Bare.Game) (v : Nat) :=
  let a := fun i : Fin x.players.val => v.testBit i.val
  let m := Group.mask a
  let d := [true,false,true,false]
  let o := [true,true,false]
  let n := Rows.ticks m x
  let init := Rows.start m (Streams.menus x) (Numeral.unary (Numeral.tape x) ++ d) o
  let t := Rows.machine.run (n-1) init
  let expected := (List.finRange x.states.val).flatMap fun s =>
    Rows.record (proposals (Bare.attach x).game a s)
  n ≤ Rows.budget (Bare.bits x).length && !Rows.stopped t &&
    match Rows.tick t with
    | .done mask dst out => matchesTape m mask && matchesTape d dst &&
        matchesTape (expected.reverse ++ o) out
    | _ => false

/-- info: true -/
#guard_msgs in
#eval (List.range 4).all (check (RelationStreams.exampleGame 0 1)) &&
  check Witness.game 5

end ATL.Checks.RelationRows
