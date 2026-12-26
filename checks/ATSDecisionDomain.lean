import ATL.Complexity.ATSDecisionDomain
import ATL.Encoding.ListedRaw

namespace ATL.Complexity.ATSDecision.DomainTests
open Encoding Listed
private def w := Wire.encode Raw.x
private def duplicate : Listed.Row 2 1 2 :=
  ⟨#v[true],fun _ => [[0,1]],by intro; decide⟩
private def bad := Wire.encode { Raw.x with rows := fun _ => duplicate }
private def reject : ATSService.Oracle := fun _ => false
private def win : ATSService.Oracle := fun u => u.length == 852
private theorem correct : OnInstances ATSSAT.solve := on_instances ATSSAT.solve ATSSAT.solve_iff

#guard result reject [] == .malformed
#guard result win w.dropLast == .malformed
#guard result win bad == .invalid
#guard result reject w == .value false
#guard result win w == .value true
#guard original bad == .invalid
#guard original w == .value true
#guard original w.dropLast == .malformed
#guard (result win w).bit == Wire.decideWord w
#guard (result reject bad).bit == none

example : result ATSSAT.solve w = .value true := by
  rw [(full _ correct w).1]
  decide

example : result ATSSAT.solve bad = .invalid := by
  rw [(full _ correct bad).1]
  decide

example : (queries ATSSAT.solve w).length = 4 :=
  count_valid _ correct Raw.x Raw.valid

end ATL.Complexity.ATSDecision.DomainTests
