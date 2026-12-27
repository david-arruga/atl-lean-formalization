import ATL.Complexity.ATSPromiseValidation

namespace ATL.Complexity.ATSPromise.Tests
open Encoding Listed

private def single (us : List (Fin 3)) : Listed.Row 1 1 3 :=
  ⟨#v[false],fun _ => [us],by intro i; simp⟩

private def sampleRow (us : List (Fin 3)) :=
  (List.finRange 3).filter fun t =>
    (Certificate.possibleNext (single us) (fun _ => true) (Guess.positions 1 [false]) t).out

#guard sampleRow [] == []
#guard sampleRow [0,2] == [0,2]
#guard sampleRow [1,1] == [1]
#guard sampleRow [0,2,2,1] == [0,1,2]
#guard sampleRow [2] == [2]
#guard !(Certificate.good (single [0,1]) (Guess.positions 1 [true,false])).out

example : ∃ K : Language, InNP K ∧ ∀ s : Source, K (Wire.encode s) ↔ ¬ s.Valid :=
  Invalid.invalidExtension

end ATL.Complexity.ATSPromise.Tests
