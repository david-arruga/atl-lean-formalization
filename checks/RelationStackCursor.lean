import ATL.Encoding.RelationStackCursor

namespace ATL.Checks.RelationStackCursor
open Encoding Listed.Relation Listed.Relation.StackSweep
open Listed.Relation.VM

def trial (right : Bool) (c : Script.Cmd) (x z : Position) (d : Nat) : Bool := Id.run do
  let y : Position := ⟨[false,true],[true],3⟩
  let a := cursorStage right c ()
  let mut pc := a.start
  let mut s := oriented right x y 2 [false,true,true]
  for n in [:d] do
    if (a.answer pc).isSome then return false
    let (p,b) := a.rule pc (column s 0)
    s := StackSweep.apply b s
    match p with
    | .inl q => pc := q
    | .inr _ =>
      let e := oriented right z y 2 [false,true,true]
      return n+1 == d &&
        ((List.finRange 5).all fun k => s (.inr k) == e (.inr k)) &&
        (List.finRange 15).all fun k => s (.inl k) == e (.inl k)
  return false

def both (right : Bool) (xs : List (List (Fin 3))) :=
  let v := Rows.record xs
  let x : Position := ⟨v ++ [true,false],[],0⟩
  let y : Position := ⟨[true,false],v.reverse,1⟩
  trial right Cursor.move x y (2*v.length+3) &&
    trial right Cursor.rewind y x (2*v.length+7)

#guard both false []
#guard both true []
#guard both false [[0,2],[],[1]]
#guard both true [[0,2],[],[1]]

end ATL.Checks.RelationStackCursor
