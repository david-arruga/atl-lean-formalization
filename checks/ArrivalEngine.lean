import ATL.Encoding.ArrivalEngineTranslation
import ATL.Encoding.ArrivalActiveCube

namespace ATL.Checks.ArrivalEngine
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

def trial (x : GameInput) :=
  let w := encodeGame x
  let t := Engine.time x
  let a := Engine.run (t-1) (Engine.boot w)
  let b := Engine.step a
  let v := Shared.write w
  a.pc != .done && b.pc == .done && some b.store.aux.input == v &&
    Engine.write w == v && t ≤ Engine.budget w.length &&
    (Engine.write w.dropLast).isNone && (Engine.write (w ++ [true])).isNone

def tape (x : GameInput) :=
  let w := encodeGame x
  let v := (Shared.write w).getD []
  let t := 2*Engine.time x
  let y := Engine.after (t-1) (Engine.install (Engine.boot w))
  let z := Engine.pulse y
  let r := z.work.input
  !Engine.halted y.phase && Engine.halted z.phase && r.head == v.length &&
    r.cells 0 == none && r.cells (r.head+1) == none &&
    (List.range v.length).all (fun j => r.cells (r.head-j) == v[j]?)

/-- info: true -/
#guard_msgs in
#eval (List.range 3).all fun k => (List.range 6).all fun q => (List.range 3).all fun a =>
  trial (game k q a)

/-- info: true -/
#guard_msgs in
#eval (List.range 7).all fun n => trial (Active.rotating n) && trial (Diagonal.game n)

/-- info: true -/
#guard_msgs in
#eval [game 0 0 0,game 1 1 2,Diagonal.game 1,Active.rotating 0].all tape

end ATL.Checks.ArrivalEngine
