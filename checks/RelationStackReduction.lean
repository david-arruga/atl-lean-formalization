import checks.RelationStackComplete
import ATL.Encoding.RelationStackReduction

namespace ATL.Checks.RelationStackReduction
open Encoding Listed Listed.Relation Listed.Relation.StackSweep
open RelationStackComplete

example (b : Bool) : ¬ Complexity.PHard (ChoiceGraph.language 0 b) :=
  fun h => Nat.lt_irrefl 0 ((ChoiceGraph.hard_iff 0 b).mp h)

example : ∀ b : Bool, Complexity.InP (ChoiceGraph.language 1 b) ∧
    Complexity.PHard (ChoiceGraph.language 1 b) :=
  fun b => comparison_complete 1 b (by decide)

example (w : Word) (back : Bool) :
    (comparisonMachine 0 back).observe w (deadline 0 w.length) = some false := by
  have h : Reader.read 0 w = none :=
    (Reader.read_none ..).mpr (fun z _ => z.left.players.property)
  rw [tape_observe,Reader.malformed 0 w h back]
  rfl

def boundary (a b back : Bool) :=
  let w := pair.bits (stress 1 #v[a,b])
  w.length == 83 && verdict (comparison 1 back) w (comparisonBudget 1 back w.length) == some false &&
    verdict (comparison 2 back) w (comparisonBudget 2 back w.length) == some true

#guard [false,true].all fun a => [false,true].all fun b =>
  [false,true].all fun back => boundary a b back

end ATL.Checks.RelationStackReduction
