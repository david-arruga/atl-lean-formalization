import ATL.Complexity.SerialMaps

namespace ATL.Complexity.SerialMaps.Tests
open Encoding SerialHardness

def a : CTL.Formula (Fin 1) := .atom 0

/-- Satisfiable CTL with an existential quantifier is outside the source. -/
theorem wrongMask : translate (wide 1) (code (.next .somePath a)) = [] := by
  decide +kernel

theorem wrongWidth :
    translate padded (encodeFormula ⟨2,1,.atom 0⟩) = [] := by decide +kernel

theorem wrongOperator :
    translate (wide 3) (code (.until .all a a)) = [] := by decide +kernel

theorem trailingBit :
    translate (wide 2) (code a ++ [false]) = [] := by decide +kernel

theorem twoPlayers :
    translate (wide 2) (code (.always .all (.next .all a))) =
      encodeFormula ⟨2,1,.always #v[false,false] (.next #v[false,false] (.atom 0))⟩ := by
  decide +kernel

theorem singleton : (translate padded (code a)).length = (code a).length + 28 := by
  decide +kernel

#print axioms wrongMask
#print axioms wrongWidth
#print axioms wrongOperator
#print axioms trailingBit
#print axioms twoPlayers
#print axioms singleton
end ATL.Complexity.SerialMaps.Tests
