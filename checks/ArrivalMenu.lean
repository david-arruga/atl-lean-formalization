import ATL.Encoding.ArrivalMenuTranslation
import ATL.Encoding.ArrivalActiveCube

namespace ATL.Checks.ArrivalMenu
open Encoding Encoding.Listed Encoding.Listed.Forward MenuControl
open Wire.Pull.Header

def rowTrial (n b : Nat) : Bool :=
  let d : Menus 3 := fun j => ⟨(n / 3^j.val)%3+1,by omega⟩
  let r : Slices.Part 3 2 := ⟨#v[false,true],d,[]⟩
  let u := b+entries d
  let s := initial u b r [true,true,false]
  let t := duration u b r
  let c := Tape.stream (items u b r)
  let z := Tape.render u (build b) r
  let out := push z.block.out.bits [true,true,false]
  let f := fuel (input d) c
  !stopped (run (t-1) s) && run t s == State.done c (indexWidth u) 3 out &&
    execute f s == State.done c (indexWidth u) 3 out &&
    z.visits ≤ t && t ≤ 17*z.visits+1 && t ≤ f && f ≤ 34*z.visits+1

/-- info: true -/
#guard_msgs in
#eval (List.range 27).all fun n => [0,1,7,15,31].all (rowTrial n)

def trial (x : GameInput) :=
  let w := encodeGame x
  let z := report w
  z.1.isSome && z.1 == Generate.write w && z.2 ≤ 204*w.length^3+w.length &&
    ticks w ≤ 102*w.length^3+w.length && report w.dropLast == (none,0) &&
    report (w ++ [true]) == (none,0)

/-- info: true -/
#guard_msgs in
#eval (List.range 16).all fun n =>
  let w := encodeGame (Diagonal.game n)
  trial (Active.rotating n) && trial (Diagonal.game n) && w.length^3 ≤ 15^3*ticks w

/-- A hand-computed menu with zero and multiple hits. Query zero has
two matches and query one has none. The encoded sizes are unary. -/
def manual :=
  let xs := [([false],[true,false]),([false],[false,true])]
  let s := putHeader 2 []
  let c := Tape.stream xs
  let o := putHeader 2 (putHeader 2 [true,false,false,true,false])
  execute (fuel s c) (.readMenu s c 2 0 0 []) == State.done c 2 1 o.reverse

/-- info: true -/
#guard_msgs in
#eval manual

end ATL.Checks.ArrivalMenu
