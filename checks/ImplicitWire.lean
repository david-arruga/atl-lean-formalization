import ATL.Complexity.ImplicitLength

namespace ATL.Complexity.Implicit.Wire.Tests
open Encoding Guarded Boolean
private def programTree : Guard 3 := .neg (.conj (.atom 2 9) (.disj .top (.atom 1 0)))
private def testBits := put programTree []
#guard (scan 3 testBits.length testBits).isSome
#guard !(scan 3 2 testBits).isSome
#guard !(scan 3 testBits.length testBits.dropLast).isSome
#guard !(scan 3 10 [false,false,true,true,true,false]).isSome
#guard !(scan 3 10 [true,true,false]).isSome
#guard !(scan 3 10 [false,false,true,false,false,true]).isSome
#guard ((scan 3 testBits.length (testBits ++ [false,true])).map Prod.snd) == some [false,true]
private def c : Assignment 2 := fun i => i == 0
private def f : Boolean.Formula 2 := .gate false (.read (0,true)) (.read (1,false))
private def bits := printQuery c f (by decide)
#guard bits.length == 68
#guard (decode bits).isSome
#guard !(decode (bits ++ [false])).isSome
#guard !(decode bits.dropLast).isSome
#guard !(decode []).isSome
example : Pre bits ∧ Holds bits := by
  have t : truth c f := ⟨fun _ => true,fun _ => rfl⟩
  have e := reduction c f (by decide)
  exact ⟨e.1.mpr t,e.2.mpr t⟩
end ATL.Complexity.Implicit.Wire.Tests
