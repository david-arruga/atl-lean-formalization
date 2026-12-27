import ATL.Complexity.ImplicitValid

namespace ATL.Complexity.Implicit.Reader.Tests
open Encoding Guarded

private def large : Guard 3 := .atom 2 117
private def tree : Guard 3 := .disj (.conj large (.neg large)) (.neg (.disj large .top))
private def tailBits : Word := [true,false,true,true]

#guard ((Wire.field 3).run (Wire.put large [])).1.isSome
#guard !large.eval (fun _ => 1)
#guard after 3 (Wire.put tree tailBits) == tailBits
#guard after 3 (Wire.put (.top : Guard 3) [true,true,true]) == [true,true,true]
#guard !((Wire.field 3).run [true,true,true]).1.isSome
#guard !((Wire.field 3).run [false,true]).1.isSome
#guard !((Wire.field 3).run [false,false,true]).1.isSome
#guard !((Wire.field 3).run (false::false::true::putIndex (2 : Fin 3) [true,true])).1.isSome
#guard !((Wire.field 3).run [false,true,true,false,false,false]).1.isSome
#guard !((Wire.field 3).run [false,true,false]).1.isSome
#guard !((Wire.field 3).run [false,false,true,true,true,false]).1.isSome

private def empty : Guarded.Program 3 2 := ⟨[],1⟩
private def both : Guarded.Program 3 2 := ⟨[(tree,1),(.top,0)],1⟩
private def rest (x : Guarded.Program 3 2) :=
  Validate.fallback 3 2 ((Wire.program 3 2).bits x ++ tailBits)

#guard rest empty == putIndex (1 : Fin 2) tailBits
#guard rest both == putIndex (1 : Fin 2) tailBits
#guard !((Wire.program 3 2).run [false]).1.isSome

example (g : Guard 3) (r : Word) : after 3 (Wire.put g r) = r := suffix_put g r
example : ATSPromise.Test Upper.ctx Upper.valid := Validate.syntaxTest

end ATL.Complexity.Implicit.Reader.Tests
