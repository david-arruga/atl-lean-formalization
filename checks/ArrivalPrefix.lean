import ATL.Encoding.ArrivalPreambleJoin
import ATL.Encoding.ArrivalActiveCube

namespace ATL.Checks.ArrivalPrefix
open Encoding Encoding.Listed Encoding.Listed.Forward

def game (k q a : Nat) : GameInput where
  players := ⟨k+1,by omega⟩
  states := ⟨q+1,by omega⟩
  atoms := ⟨2,by decide⟩
  start := ⟨q,Nat.lt_succ_self _⟩
  rows s := {
    labels := #v[s.val == 0,s.val == q]
    menus := fun j => if j.val == 0 then ⟨1+(a+s.val)%3,by omega⟩ else ⟨1,by decide⟩
    next := fun _ => s }
  formula := .atom 1

def binary (w b : Nat) := (List.range w).reverse.map (Nat.testBit b)

def expected (x : GameInput) :=
  let q := x.states.val
  let u := q+x.game.transitionCount
  [x.players.val,x.atoms.val,u,q].flatMap (fun n => putHeader n []) ++
    binary (indexWidth u) x.start.val ++ (List.range q).flatMap (binary (indexWidth q))

def trial (x : GameInput) :=
  let i := encodeGame x
  let a := Local.run Pilot.prog (Pilot.time x-1) (Pilot.boot i)
  let b := Local.run Preamble.prog (Preamble.time x-1) (Preamble.start x)
  let y := Local.step Preamble.prog b
  a.pc != .done && Local.step Pilot.prog a == Pilot.ready x &&
    b.pc != .done && y == Preamble.ready x && y.data.out.reverse == expected x &&
    Preamble.time x ≤ 2*i.length^2+10*i.length+10 &&
    some (Preamble.assembled x) == Shared.write i

/-- info: true -/
#guard_msgs in
#eval (List.range 3).all fun k => (List.range 17).all fun q => (List.range 3).all fun a =>
  trial (game k q a)

/-- info: true -/
#guard_msgs in
#eval (List.range 10).all fun n => trial (Active.rotating n) && trial (Diagonal.game n)

end ATL.Checks.ArrivalPrefix
