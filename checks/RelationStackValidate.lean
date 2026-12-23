import checks.RelationStackRaw
import ATL.Encoding.RelationStackValidate

namespace ATL.Checks.RelationStackValidate
open Encoding Listed Listed.Relation Listed.Relation.StackSweep
open RelationStackBoth

def trial (K : Nat) (w : Word) (expected : Option Instance) : Bool := Id.run do
  let a := validationStage K ()
  let mut pc := a.start
  let mut data := snapshot (rawData w)
  let limit := validationBudget K w.length
  for n in [:limit+1] do
    if let some bit := a.answer pc then return !bit && expected.isNone
    let x := readBank data
    let (p,b) := a.rule pc (column x 0)
    data := snapshot (StackSweep.apply b x)
    match p with
    | .inl q => pc := q
    | .inr _ =>
      match expected with
      | none => return false
      | some z => return n < limit && data == snapshot (unpackData z)
  return false

def sample (left right : Bool) :=
  let z := RelationStackModel.broken left right
  let w := pair.bits z
  trial 1 w (if left || right then none else some z) &&
    trial 0 w none && trial 1 (w ++ [true]) none

#guard trial 0 [] none
#guard sample false false
#guard sample false true
#guard sample true false
#guard sample true true

end ATL.Checks.RelationStackValidate
