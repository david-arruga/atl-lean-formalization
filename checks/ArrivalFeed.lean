import ATL.Encoding.ArrivalFeedTranslation
import ATL.Encoding.ArrivalActiveCube

namespace ATL.Checks.ArrivalFeed
open Encoding Encoding.Listed Encoding.Listed.Forward Feed

def trial (x : GameInput) :=
  let w := encodeGame x
  let t := time x
  let z := Feed.start x
  let y := run (t-1) z
  let v := step y
  let out := write w
  y.pc != .done && v == Feed.target x && v.aux.input == putTree x.formula [] &&
    Complexity.IndexOrder.value v.data.address == x.states.val+x.game.transitionCount &&
    t ≤ budget w.length && out.isSome && out == Shared.write w &&
    (write w.dropLast).isNone && (write (w++[false])).isNone

/-- info: true -/
#guard_msgs in
#eval (List.range 8).all fun n => trial (Active.rotating n) && trial (Diagonal.game n)

def physicalCheck (x : GameInput) :=
  let a := after (2*time x - 1) (install (Feed.start x))
  let b := pulse a
  let v := install (Feed.target x)
  let sample := fun (t : System) => (List.range ((encodeGame x).length+3)).map fun (i : Nat) =>
    let cell := fun (z : Physical.Tape) => z.cells ((i : Int)-1)
    (Feed.map cell t.work,RowMachine.map cell t.tapes)
  !halted a.phase && b.phase == v.phase &&
    Feed.map Physical.Tape.head b.work == Feed.map Physical.Tape.head v.work &&
    RowMachine.map Physical.Tape.head b.tapes == RowMachine.map Physical.Tape.head v.tapes &&
    sample b == sample v

/-- info: true -/
#guard_msgs in
#eval (List.range 3).all fun n => physicalCheck (Active.rotating n) && physicalCheck (Diagonal.game n)

def productCheck (j d : Nat) :=
  let f : Menus 3 := fun i => ⟨(j / 4^i.val)%4+1,by omega⟩
  let v := (j%4+1)*((j/4)%4+1)*((j/16)%4+1)*d
  let s := MenuControl.input f
  let suffix := [true,false,true]
  let z := st .player (s++suffix) [] [] [] [] [] 0 0 3 d 0 d 0 0
  run (menuTime f d+4) z == st .dest suffix [] s.reverse [] [] [] 0 0 3 d 0 v 0 0

/-- info: true -/
#guard_msgs in
#eval (List.range 64).all fun j => [1,2,3,7].all (productCheck j)

end ATL.Checks.ArrivalFeed
