import ATL.Complexity.SerialGuard
namespace ATL.Complexity.SerialMaps.Tests
open Encoding Instructions
def leaf : InputFormula 1 1 := .atom 0

theorem nested : (code (.neg (.disj leaf (.always #v[false] (.next #v[true] leaf))))).all
    allowed = false := by decide +kernel

theorem until_rejected :
    (code (.until #v[false] leaf leaf)).all allowed = false := by decide +kernel

theorem accepted :
    (load 1 1 (putTree (.disj leaf (.next #v[false] (.always #v[false] leaf))) [])).map
      (fun os => os.all allowed) = some true := by decide +kernel

#print axioms nested
#print axioms until_rejected
#print axioms accepted
end ATL.Complexity.SerialMaps.Tests
