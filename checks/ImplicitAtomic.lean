import ATL.Complexity.ImplicitAtomic

namespace ATL.Complexity.Implicit.Upper.Tests
open Encoding Guarded

private def c := #v[true,false]
private def word := putTree (.next c (.atom (2 : Fin 3))) []
#guard maskBits 2 word == [true,false]
#guard maskBits 2 [false,true,true,false] == [false]
#guard ((readTree 2 3 word).map Prod.snd) == some []
#guard !(readTree 2 3 word.dropLast).isSome
#guard !(readTree 2 3 [false,true,true,true,false,false,false,false,true,true]).isSome

example : atomic 2 3 word := ⟨c,2,rfl⟩
example : ¬atomic 2 3 [false,true,true,true] := by
  rw [match_iff]
  exact fun h => (by decide : (maskBits 2 [false,true,true,true]).length ≠ 2) h.1

private def tests : Rules 2 2 := [(.top,1),(.top,0)]
#guard (tests.flatMap (hit (fun _ => 0) (fun i => i == 1))) == [true,false]
#guard (choose (fun _ => 0) 0 tests) == 1
example (h : ATSPromise.Test ctx valid) (t : ATSRetained.Family.Bit bank answer) :
    InSigma2P Wire.Pre := sufficient (Upper.split h t)

end ATL.Complexity.Implicit.Upper.Tests
