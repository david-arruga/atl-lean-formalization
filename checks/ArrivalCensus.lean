import ATL.Encoding.ArrivalCensusTranslation
import ATL.Encoding.ArrivalActiveCube

namespace ATL.Checks.ArrivalCensus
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

def trial (x : GameInput) (expected : Nat) :=
  let w := encodeGame x
  let t := Census.time x
  let z := Census.start x
  let a := Local.run Census.prog (t-1) z
  let y := Local.step Census.prog a
  !Census.prog.final a.pc && y == Census.target x && y.data.right == z.data.right &&
    y.data.bits == Stack.unary expected && t ≤ Census.budget w.length &&
    Census.write w == Shared.write w && (Census.write w.dropLast).isNone &&
    (Census.write (w ++ [true])).isNone

/-- info: true -/
#guard_msgs in
#eval (List.range 3).all fun k => (List.range 7).all fun q => (List.range 3).all fun a =>
  trial (game k q a) (q+1+((List.range (q+1)).map fun s => 1+(a+s)%3).sum)

/-- info: true -/
#guard_msgs in
#eval (List.range 10).all fun n =>
  trial (Diagonal.game n) (n+2) && trial (Active.rotating n) (3*(n+2))

def raw (n : Nat) :=
  let f : Menus 2 := fun _ => ⟨1,by decide⟩
  let y : Slices.Part 2 1 := ⟨#v[false],f,List.replicate n false⟩
  let rs := [y,y]
  let w := rs.flatMap Feed.raw ++ [true,true,false,true]
  let t := Census.price n rs
  let a := Census.boot w 1 2 2 n
  let v := Local.after Census.prog (2*t-1) (Local.install a)
  let z := Local.pulse Census.prog v
  let endAt := Local.install (Census.done w 1 2 2 n 4)
  !Local.stopped Census.prog v.phase && Local.stopped Census.prog z.phase &&
    Physical.mapBank Physical.Tape.head z.tapes == Physical.mapBank Physical.Tape.head endAt.tapes &&
    (List.range (w.length+3)).all fun i =>
      let cell := fun (t : Physical.Tape) => t.cells ((i : Int)-1)
      Physical.mapBank cell z.tapes == Physical.mapBank cell endAt.tapes

/-- info: true -/
#guard_msgs in
#eval (List.range 9).all raw

end ATL.Checks.ArrivalCensus
