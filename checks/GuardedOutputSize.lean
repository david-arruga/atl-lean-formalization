import ATL.Encoding.GuardedOutputSize

namespace ATL.Encoding.Guarded.FromATS.OutputChecks
open Listed.Sets

/- One repeated menu position, two duplicated destination occurrences
per row. A successful guard can fire for any of the three destinations. -/
private def tri : Listed.Source where
  players := ⟨2,by decide⟩
  atoms := ⟨1,by decide⟩
  states := ⟨3,by decide⟩
  start := 0
  rows _ := {
    labels := #v[true]
    moves := fun a => if a.val = 0 then [[0,0],[1],[2],[0]] else [[0,1,2,2]]
    positive := by intro a; split <;> decide }
  formula := .atom 0

#guard tri.menuEntries == 15
#guard tri.memberships == 27
#guard totalHits tri == 21
#guard cardinalities tri == 18
#guard (compile (tri.rows tri.start) tri.start).out.size == 40
#guard outputSize tri.rows == 144
#guard (build tri.rows).cost == 911
#guard (normalize tri).menuEntries == 12
#guard totalHits (normalize tri) == 18
#guard outputSize (normalize tri).rows == 135
#guard (build (normalize tri).rows).cost == 752
#guard outputSize (Repetition.exampleGame 0 8).rows == 12
#guard outputSize (Repetition.exampleGame 8 0).rows == 36


end ATL.Encoding.Guarded.FromATS.OutputChecks
