import ATL.Complexity.ATSClauseExact
namespace ATL.Complexity.ATSClauses.Binary.ExactTests
private def sample : Instance 1000000000 2 :=
  ⟨fun j i => (if i == 1 then 0 else 999999999,j == 0),by decide⟩
#guard (write sample).out.length == 375
#guard (translate (write sample).out).out == reductionWord sample
#guard (ATSRecount.translate (write sample).out).out == reductionWord sample
#guard (slot sample 999999999).val == 0
#guard (slot sample 0).val == 1
example : (ATSRecount.translate (write sample).out).out = reductionWord sample :=
  (canonical_clock sample).2.1
end ATL.Complexity.ATSClauses.Binary.ExactTests
