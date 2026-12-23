import checks.RelationStackValidate
import ATL.Encoding.RelationStackComplete

namespace ATL.Checks.RelationStackComplete
open Encoding Listed Listed.Relation Listed.Relation.StackSweep
open RelationStackBoth

/-- Cap the interpreter separately to catch a regression without
waiting for the coarse polynomial bound to expire. -/
def verdict {Q : Type} (a : Controller Q PairLane) (w : Word) (limit : Nat) :
    Option Bool := Id.run do
  let mut pc := a.start
  let mut data := snapshot (initialData a w)
  for _ in [:min limit 200000 + 1] do
    if let some bit := a.answer pc then return some bit
    let x := readBank data
    let (p,b) := a.rule pc (column x 0)
    data := snapshot (StackSweep.apply b x)
    pc := p
  return none

def trial (K : Nat) (back : Bool) (w : Word) :=
  verdict (comparison K back) w (comparisonBudget K back w.length) ==
    some ((limited K w back).1 == some true)

def modes (back : Bool) :=
  let w := pair.bits (RelationStackMenus.fork true)
  trial 1 back w && trial 1 back (pair.bits (RelationStackMenus.fork false)) &&
    trial 0 back w && trial 1 back [] && trial 1 back (w ++ [false]) &&
    trial 1 back (pair.bits (RelationStackModel.broken true false)) &&
    trial 1 back (pair.bits (RelationStackModel.broken false true)) &&
    trial 1 back (pair.bits (RelationStackModel.broken true true))

#guard modes false
#guard modes true

end ATL.Checks.RelationStackComplete
