import ATL.Complexity.ImplicitPorts

namespace ATL.Complexity.Implicit.Upper.Tests
open Encoding
private def a : Packet := ⟨[],[true,false],[false,true],rfl,rfl⟩
#guard inputWord a == [false,true,false,false,true]
private def b : Packet := ⟨[false],[false,true,true],[true,false,true],rfl,rfl⟩
#guard inputWord b == [true,false,false,false,true,true,true,false,true]

example : ¬decision [] := by
  rw [iff_pre]
  rintro ⟨x,h,_⟩
  contradiction

example (g : Physical) : InSigma2P Wire.Pre := sufficient g
end ATL.Complexity.Implicit.Upper.Tests
