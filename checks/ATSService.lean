import ATL.Complexity.ATSServiceReplay
import ATL.Encoding.ListedRaw

namespace ATL.Complexity.ATSService.Tests
open Encoding Encoding.Listed ATSOracle ATSClauses

private def nested : Listed.Source where
  players := ⟨2,by decide⟩
  atoms := ⟨1,by decide⟩
  states := ⟨2,by decide⟩
  start := 1
  rows := Raw.row
  formula := .next #v[true,false] (.next #v[true,false] (.atom 0))

private def req := request nested #v[true,false] #v[true,false] nested.start
private def allYes : Oracle := fun _ => true
private def allNo : Oracle := fun _ => false
private def threshold : Oracle := fun w => w.length ≤ 852

#guard req.out.length == 852
#guard req.cost == 7364
#guard (Binary.parse req.out).out.isSome
#guard (queries allYes nested).length == 4
#guard (queries allYes nested).map List.length == [852,852,704,704]
#guard (queries allNo nested).map List.length == [852,852,1000,1000]
#guard queries allYes nested == queries threshold nested
#guard (history allYes nested).map (fun e => e.state.val) == [0,1,0,1]
#guard (history allYes nested).map (fun e => e.target.toList) ==
  [[true,false],[true,false],[true,true],[true,true]]
#guard bits allYes nested == 3112
#guard bits allNo nested == 3704
#guard (queries allYes nested).all fun w => w.length ≤ bitCap (size nested)
#guard invoice nested (service allYes nested) ==
  ((history allYes nested).map fun e => (image nested e).cost).sum
#guard ATSOracle.total nested (service allNo nested) ≤ 384*(size nested+1)^5
#guard (run nested (view nested (service allYes nested))).out == #v[true,true]
#guard (run nested (view nested (service allNo nested))).out == #v[false,false]

example : Binary.Yes req.out := by
  apply (request_iff nested #v[true,false] #v[true,false] nested.start).mpr
  apply (ATSQuery.vector nested (nested.valid_iff.mp (by decide)) _ _ _).mpr
  exact ⟨fun _ _ => (0 : Fin 1),fun j _ => by
    change InputFormula.members #v[true,false] (Raw.P.resolve 1 j)
    rw [Raw.mask]
    exact Raw.real 1 j
    ⟩

example (oracle : Oracle) (h : ATSService.Exact oracle) :
    (run nested (view nested (service oracle nested))).out[nested.start.val] = true ↔
      ATSOnWords.Holds (Wire.encode nested) :=
  ATSService.answer oracle nested h (nested.valid_iff.mp (by decide))

end ATL.Complexity.ATSService.Tests
