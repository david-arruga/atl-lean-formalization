import ATL.Encoding.ArrivalTranslation
import ATL.Encoding.ArrivalSeparation

namespace ATL.Checks.ArrivalTape
open Encoding Encoding.Listed Encoding.Listed.Forward

/-- Six successors, in table order, with unequal menu shapes. -/
def game (f : Fin 6 → Fin 3) : GameInput where
  players := ⟨2,by decide⟩
  states := ⟨3,by decide⟩
  atoms := ⟨2,by decide⟩
  start := 2
  rows s :=
    if s = 0 then {
      labels := #v[true,false]
      menus := fun a => if a = 0 then ⟨2,by decide⟩ else ⟨1,by decide⟩
      next := fun j => f ⟨(j 0).val,by have h : (j 0).val < 2 := (j 0).isLt; omega⟩ }
    else if s = 1 then {
      labels := #v[false,true]
      menus := fun a => if a = 1 then ⟨3,by decide⟩ else ⟨1,by decide⟩
      next := fun j => f ⟨2+(j 1).val,by have h : (j 1).val < 3 := (j 1).isLt; omega⟩ }
    else {
      labels := #v[true,true]
      menus := fun _ => ⟨1,by decide⟩
      next := fun _ => f 5 }
  formula := .until #v[true,false] (.atom 0) (.always #v[false,true] (.atom 1))

/- The three payloads contain 5, 9 and 2 bits with 2, 3 and 1 tags
of width 4. We write 20+33+9 bits and pass 3*33+4*54+2*15. -/
def trial (n : Nat) : Bool := Id.run do
  let f := fun i : Fin 6 => (⟨(n / 3^i.val)%3,by omega⟩ : Fin 3)
  let w := encodeGame (game f)
  let t := Tape.report w
  let ready := Generate.report w
  let rejected : (Option Word × Tags.Work) × Nat × Nat := ((none,⟨0,0,0,0⟩),0,0)
  return ready.1 == t && ready.2 == ⟨24,14,36⟩ && t.1 == Tags.report w && t.1.1 == Shared.write w && t.1.1.isSome &&
    t.1.2.generatedBits == 16 && t.1.2.inspectedBits == 39 && t.1.2.tagBits == 24 &&
    t.2 == (62,345) && Tape.report w.dropLast == rejected &&
    Tape.report (w ++ [true]) == rejected && Tape.events w ≤ 25*(w.length+1)^3

/-- info: true -/
#guard_msgs in
#eval (List.range 729).all trial

/-- info: true -/
#guard_msgs in
#eval (List.range 32).all fun n =>
  let w := encodeGame (Diagonal.game n)
  let t := Tape.report w
  let ready := Generate.report w
  ready.1 == t && w.length^3 ≤ 15^3*t.2.2 && t.1 == Tags.report w && t.1.1.isSome && t.2.1 ≤ 4*w.length^2 && t.2.2 ≤ 6*w.length^3

/-- info: true -/
#guard_msgs in
#eval (List.range 16).all fun a => (List.range 16).all fun i =>
  let xs := [(ActionBits.pack [a,0],[false,true]),(ActionBits.pack [0,a],[true,false])]
  let tail := [true,false,true]
  Tape.scan 2 0 i 2 (Tape.stream xs ++ tail) ==
    some ⟨(Tags.select 0 i xs).1,tail,(Tags.select 0 i xs).2,Tape.passed xs⟩

end ATL.Checks.ArrivalTape
