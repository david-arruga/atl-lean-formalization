import ATL.Complexity.ATSPreEquivalence
import ATL.Encoding.ListedRaw

namespace ATL.Complexity.ATSDecision.Tests
open Encoding Listed ATSOnWords
private def w := Wire.encode Raw.x
private def trace := ATSService.request Raw.x #v[true,false] #v[true,false] Raw.x.start
private def simulated : ATSService.Oracle := fun a => a == trace.out
private def void : ATSService.Oracle := fun _ => true
private def reject : ATSService.Oracle := fun _ => false
private def pair : Listed.Source := { Raw.x with
  rows := fun _ => (⟨#v[true],fun _ => [[0,1]],by intro; decide⟩ : Listed.Row 2 1 2) }
private def p := Wire.encode pair

#guard (ATSDecode.parse w).out.isSome
#guard (ATSDecode.parse w.dropLast).out.isNone
#guard (ATSDecode.parse (w ++ [true])).out.isNone
#guard (ATSDecode.parse w).cost ≤ (5*indexWidth w.length+63)*w.length+46
#guard (ATSPreWord.translate w).out == trace.out
#guard (ATSPreWord.translate w).cost ≤ 420*(w.length+1)^2
#guard (ATSPreWord.translate []).out == []
#guard (ATSPreWord.certificate w [false,false]).out
#guard !(ATSPreWord.certificate w [true,false,false]).out
#guard !(ATSPreWord.certificate w [false]).out
#guard !(ATSPreWord.certificate w [false,false,true]).out
#guard !(ATSPreWord.certificate w.dropLast [false,false]).out
#guard (ATSPreWord.certificate w [false,false]).cost ≤ 116*(w.length+1)^2
#guard accept simulated w
#guard !(accept void w)
#guard !(accept reject w)
#guard !(accept simulated (w ++ [false]))
#guard !(accept reject p)
#guard !(exhaustive [])
#guard !(exhaustive w.dropLast)
#guard (queries simulated w).length == 4
#guard (queries void w).length == 2
#guard (queries reject p).length == 2
#guard (queries simulated w.dropLast).isEmpty
#guard (queries simulated w).getLast? == some trace.out
#guard (work simulated w) ≤ 896*(w.length+1)^5
private theorem promise : Promised w :=
  ⟨Raw.x,Wire.roundTrip _,Raw.valid,#v[true,false],(0 : Fin 1),rfl⟩
example : Pre w :=
  (ATSPreWord.certificate_iff promise).mpr ⟨[false,false],by decide,by decide⟩
example : exhaustive w = true := by
  rw [exhaustive_iff,← agrees promise]
  exact (ATSPreWord.certificate_iff promise).mpr ⟨[false,false],by decide,by decide⟩
end ATL.Complexity.ATSDecision.Tests
