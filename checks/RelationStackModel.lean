import checks.RelationStackRound
import ATL.Encoding.RelationStackModel

namespace ATL.Checks.RelationStackModel
open Encoding Listed Listed.Relation Listed.Relation.StackSweep
open Wire.Pull.Project

def broken (left right : Bool) : Instance :=
  let one : Block.Positive := ⟨1,by decide⟩
  let two : Block.Positive := ⟨2,by decide⟩
  let x : Fin 1 → Row 1 1 1 := fun _ =>
    ⟨#v[false],fun _ => if left then [[]] else [[0]],by cases left <;> simp⟩
  let y : Fin 2 → Row 1 1 2 := fun i =>
    ⟨#v[i == 0],fun _ => if right then [[1,0]] else [[1],[0]],by cases right <;> simp⟩
  ⟨⟨one,one,one,⟨0,by decide⟩,x⟩,#v[true],two,⟨1,by decide⟩,y⟩

def trial (x : Source) (ok : Bool) : Bool := Id.run do
  let a := modelStage ()
  let mut pc := a.start
  let mut data := RelationStackRound.snapshot (deck (Model.boot (Model.source x)).2)
  for n in [:Model.time x + 1] do
    if let some bit := a.answer pc then return !bit && !ok
    let s := RelationStackRound.readBank data
    let (p,b) := a.rule pc (column s 0)
    data := RelationStackRound.snapshot (StackSweep.apply b s)
    match p with
    | .inl q => pc := q
    | .inr _ => return ok && n == Model.time x &&
        data == RelationStackRound.snapshot (deck (Model.final x [] .done).2)
  return false

#guard trial (Relation.source (lhs (broken false false))) true
#guard trial (Relation.source (rhs (broken false false))) true
#guard trial (Relation.source (lhs (broken true false))) false
#guard trial (Relation.source (rhs (broken false true))) false

end ATL.Checks.RelationStackModel
