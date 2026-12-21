import ATL.Encoding.RelationChoiceWitness

namespace ATL.Checks.RelationChoice
open Encoding Encoding.Listed Relation

def four : Block.Positive := ⟨4,by decide⟩

/-- Two bases followed by the two pins for each base. The step ignores
the old base, and the second successor always goes to the bad base. -/
def graph (right tags : Bool) : Serial.Graph four 6 where
  start := 0
  labels s :=
    if s.val < 2 then #v[right && s == 1,false,false,false]
    else #v[false,tags,tags && decide (4 ≤ s.val),tags && s.val % 2 == 1]
  next s := if s == 0 then [2,3] else if s == 1 then [4,5]
    else [if s.val % 2 == 1 then 1 else 0]
  serial s := by split <;> first | decide | split <;> simp

def trial (tags back : Bool) :=
  let w := pair.bits (Serial.instanceOf (graph false tags) (graph true tags))
  (limited 1 w back).1

/-- info: (some false, some false, some true, some false) -/
#guard_msgs in
#eval (trial true false,trial true true,trial false false,trial false true)

example (back : Bool) :
    ChoiceGraph.related (ChoiceGraph.Witness.exampleArena false) back false ∧
    ¬ ChoiceGraph.related (ChoiceGraph.Witness.exampleArena true) back false :=
  ⟨ChoiceGraph.Witness.existential back,ChoiceGraph.Witness.universal back⟩

end ATL.Checks.RelationChoice
