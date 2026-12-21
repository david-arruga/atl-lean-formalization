import ATL.Encoding.RelationChoiceTerminalRun

namespace ATL.Checks.RelationChoiceTerminal
open Complexity ClaimGame Encoding Encoding.Listed.Relation.ChoiceGraph

def sample : Machine 1 0 where
  start := 0
  answer _ := some false
  transition q s := ⟨q,s,.stay⟩

def expected (p d q r : Nat) (loss : Bool) :=
  let field := fun (x : Nat) => [true,false] ++ (List.range d).reverse.map x.testBit
  let zeros := List.replicate (p-1) false
  (false::zeros) ++ [true,true,false] ++ field q ++ field (r+2) ++
    (loss::zeros) ++ [true,false] ++ field (r+2) ++
    (false::zeros) ++ [true,false] ++ field r

def trial (h p d u : Nat) (loss : Bool) :=
  let X := sideGraph sample (sample.circle h []) false
  let rows := (List.finRange 3).flatMap fun j =>
    Rows.row X (Terminal.sourceId 1 0 h loss j)
  rows == expected p d (if loss then 8 else 5) (if loss then u+3 else u) loss &&
    rows == Terminal.triple 1 0 h loss

#guard [false,true].all (trial 0 5199 14 117)
#guard [false,true].all (trial 1 25947 17 5553)

end ATL.Checks.RelationChoiceTerminal
