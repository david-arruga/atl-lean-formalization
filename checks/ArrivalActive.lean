import ATL.Encoding.ArrivalActiveCube

namespace ATL.Checks.ArrivalActive
open Encoding Encoding.Listed Encoding.Listed.Forward Active

def trial (n : Nat) :=
  let x := rotating n
  let k := n+2
  total x == k && x.game.transitionCount == 2*k &&
    (List.finRange x.states.val).all fun s => count (x.rows s).menus == 1

/-- info: true -/
#guard_msgs in
#eval (List.range 32).all trial

/-- info: true -/
#guard_msgs in
#eval (List.range 64).all fun n =>
  let x := Diagonal.game n
  total x == (if n == 0 then 0 else 1) && x.game.transitionCount == n+1

end ATL.Checks.ArrivalActive
