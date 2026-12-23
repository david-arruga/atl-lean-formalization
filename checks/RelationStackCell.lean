import ATL.Encoding.RelationStackCell

namespace ATL.Checks.RelationStackCell
open Encoding Listed.Relation Listed.Relation.StackSweep
open RelationCheck

def X : Table 2 0 := ⟨#v[#v[],#v[]],#v[[],[[0],[1,0]]]⟩
def Y : Table 1 0 := ⟨#v[#v[]],#v[[[0]]]⟩

def trial (back : Bool) (i : Fin 2) : Bool := Id.run do
  let a := cellStage back ()
  let mut pc := a.start
  let l := [true,false]
  let h := [false,true,true]
  let o := [true,false,true]
  let mut s := cellData X Y (i,0) l h o
  let last := cellSweeps back X Y (i,0)
  for n in [:last] do
    if (a.answer pc).isSome then return false
    let (p,b) := a.rule pc (column s 0)
    s := StackSweep.apply b s
    match p with
    | .inl q => pc := q
    | .inr _ =>
      let v := (VM.Cell.instruction back X Y (i,0)).reverse ++ o
      let e := cellData X Y (i,0) l h v
      return n+1 == last && s (.inr false) == e (.inr false) &&
        s (.inr true) == e (.inr true) &&
        (List.finRange 15).all fun k => s (.inl k) == e (.inl k)
  return false

#guard trial false 0
#guard trial true 0
#guard trial false 1
#guard trial true 1

end ATL.Checks.RelationStackCell
