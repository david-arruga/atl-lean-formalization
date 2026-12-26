import ATL.Encoding.GuardedIncidences

namespace ATL.Encoding.Guarded.FromATS.IncidenceChecks
open Listed.Sets

/- The factor 52 is attained and repeating a destination costs three
units even when all other parts of the source stay fixed. -/
#guard (build (Repetition.exampleGame 0 0).rows).cost == 52
#guard (build (Repetition.exampleGame 0 3).rows).cost == 61
#guard (build (Repetition.exampleGame 2 0).rows).cost == 78
#guard (build (Repetition.exampleGame 2 3).rows).cost == 105
#guard (build (normalize (Repetition.exampleGame 2 3)).rows).cost == 52
#guard outputSize (Repetition.exampleGame 0 3).rows == 12
#guard outputSize (Repetition.exampleGame 2 0).rows == 18

private def mixed (s : Fin 2) : Listed.Row 1 1 2 where
  labels := #v[true]
  moves _ := if s.val = 0 then [[0]] else [[0],[1]]
  positive _ := by split <;> decide

private def malformed (s : Fin 2) : Listed.Row 1 1 2 where
  labels := #v[true]
  moves _ := if s.val = 0 then [[]] else [[0,1]]
  positive _ := by split <;> decide

#guard (build mixed).cost == 176
#guard (build malformed).cost == 152
#guard outputSize mixed == 37
#guard outputSize malformed == 34

#print axioms rules_exact
#print axioms package_exact
#print axioms build_exact
#print axioms occurrence_product
#print axioms cardinality_product
#print axioms normalized_product
#print axioms repeated_cost
#print axioms unbounded_build

end ATL.Encoding.Guarded.FromATS.IncidenceChecks
