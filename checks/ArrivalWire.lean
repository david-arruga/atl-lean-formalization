import ATL.Encoding.ArrivalEvents
import ATL.Encoding.ArrivalSeparation
import ATL.Encoding.ArrivalSharedSize

namespace ATL.Checks.ArrivalWire
open Encoding Encoding.Listed Encoding.Listed.Forward

/-- Two states with an arbitrary two-by-two transition table at each.
State one alone satisfies the atom. -/
def game (w mask : Nat) : GameInput where
  players := ⟨2,by decide⟩
  states := ⟨2,by decide⟩
  atoms := ⟨1,by decide⟩
  start := 0
  rows s := {
    labels := #v[decide (s.val = 1)]
    menus := fun _ => ⟨2,by decide⟩
    next := fun j => if w.testBit (4*s.val+2*(j 0).val+(j 1).val) then 1 else 0 }
  formula := .next #v[mask.testBit 0,mask.testBit 1] (.atom 0)

/-- Direct row, column, universal and existential truth tests. -/
def expected (w m : Nat) :=
  let b := w.testBit
  match m with
  | 0 => b 0 && b 1 && b 2 && b 3
  | 1 => (b 0 && b 1) || (b 2 && b 3)
  | 2 => (b 0 && b 2) || (b 1 && b 3)
  | _ => b 0 || b 1 || b 2 || b 3

def trial (w m : Nat) : Bool := Id.run do
  let g := game w m
  let some v := translate (encodeGame g) | return false
  let some z := Shared.write (encodeGame g) | return false
  let some d := Shared.decode z | return false
  let y := Shared.expand d
  return Wire.encode y == v && y.memberships == 80 && Sets.size y == 90 &&
    Wire.decideWord v == some (expected w m) && (Shared.decode (z ++ [false])).isNone &&
    (Shared.decode z.dropLast).isNone

/-- info: true -/
#guard_msgs in
#eval (List.range 256).all fun w => (List.range 4).all (trial w)

def boundary (n : Nat) :=
  let g := Diagonal.game n
  let y := output g
  let z := Shared.encode (Shared.pack g)
  (encodeGame g).length == 5*n+15 && y.memberships == (n+2)*((n+1)*(n+1)) &&
    (Shared.decode z).map (fun d => Wire.encode (Shared.expand d)) == some (Wire.encode y)

/-- info: true -/
#guard_msgs in
#eval (List.range 9).all boundary

/-- info: true -/
#guard_msgs in
#eval (List.range 9).all fun n =>
  let x := Wire.Pull.Path.single n
  x.target.game.transitionCount == 1 && x.target.game.membershipCount == 2*(n+1) &&
    x.target.game.sharedCount == n+1 && Sets.size x == n+2

/-- info: true -/
#guard_msgs in
#eval (List.range 256).all fun w =>
  let g := game w (w%4)
  Direct.write (encodeGame g) == Shared.write (encodeGame g) && Direct.tests g == 32

/-- info: true -/
#guard_msgs in
#eval [9,11,13,15,16].all fun n =>
  let g := Diagonal.game n
  let z := Shared.encode (Direct.table g)
  Direct.tests g == (2*n+1)*(n+1) &&
    (Shared.decode z).map Shared.encode == some z

theorem bad : translate [] = none ∧ Shared.write [] = none := by decide

end ATL.Checks.ArrivalWire
