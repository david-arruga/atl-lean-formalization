import ATL.Encoding.ArrivalCommonRestrictedCost
namespace ATL.Checks.ArrivalCommonRestricted
open Encoding Encoding.Listed Encoding.Listed.Forward Common Restricted
open Wire.Pull.Project.Expand

def trial (g : Bare.Game) : Bool :=
  let w := Common.encode (compact g)
  let suffix := [true,false,true]
  let x := Bare.attach g
  Restricted.write (Bare.bits g ++ suffix) == some (w,suffix) &&
    total g == memberships (compact g) &&
    (List.finRange x.states.val).all fun s =>
      (List.finRange x.players.val).all fun a =>
        (List.finRange (x.game.moveCount s a)).all fun i =>
          cell x s a i == Forward.proposal x s a i

set_option maxHeartbeats 0 in
#guard (List.range 10).all fun n => trial (Pipeline.single n) && trial (Full.exampleGame n)
set_option maxHeartbeats 0 in
#guard (List.range 6).all fun n => trial (Common.family n)

#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.order
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.write_eq
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.exact_total
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.gap
end ATL.Checks.ArrivalCommonRestricted
